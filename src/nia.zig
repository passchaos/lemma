const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const lia_mod = @import("lia.zig");
const nlsat_mod = @import("nlsat.zig");

pub const VarId = u32;
pub const Error = Allocator.Error || lia_mod.Error || error{
    UnboundedVariable,
    NodeLimitReached,
};

pub const LinearIneq = struct {
    terms: []lia_mod.Term,
    rhs: i128, // sum(a_i * x_i) <= rhs
};

pub const BilinearEq = struct {
    prod: VarId, // prod == lhs * rhs
    lhs: VarId,
    rhs: VarId,
};

pub const VarDecl = struct {
    lo: i128,
    hi: i128,
    div: i128 = 1, // positive integer divisibility constraint `div | x`
};

pub const NiaModel = struct {
    allocator: Allocator,
    values: []i128,

    pub fn deinit(self: *NiaModel) void {
        self.allocator.free(self.values);
    }

    pub fn get(self: *const NiaModel, v: VarId) i128 {
        return self.values[v];
    }
};

pub const NiaResult = union(enum) {
    sat: NiaModel,
    unsat,
    unknown,

    pub fn deinit(self: *NiaResult) void {
        if (self.* == .sat) self.sat.deinit();
    }
};

pub const NiaOptDirection = enum(u8) {
    minimize,
    maximize,
};

pub const NiaOptResult = union(enum) {
    optimal: struct {
        value: i128,
        model: NiaModel,
        nodes_explored: u32,
    },
    unsat,
    unknown,

    pub fn deinit(self: *NiaOptResult) void {
        if (self.* == .optimal) self.optimal.model.deinit();
    }
};

fn floorDiv(a: i128, b: i128) i128 {
    std.debug.assert(b > 0);
    return @divFloor(a, b);
}

fn ceilDiv(a: i128, b: i128) i128 {
    std.debug.assert(b > 0);
    return -@divFloor(-a, b);
}

fn intervalMul(x_lo: i128, x_hi: i128, y_lo: i128, y_hi: i128) ?struct { lo: i128, hi: i128 } {
    const p1 = expr.checkedMul(x_lo, y_lo) orelse return null;
    const p2 = expr.checkedMul(x_lo, y_hi) orelse return null;
    const p3 = expr.checkedMul(x_hi, y_lo) orelse return null;
    const p4 = expr.checkedMul(x_hi, y_hi) orelse return null;
    return .{
        .lo = @min(@min(p1, p2), @min(p3, p4)),
        .hi = @max(@max(p1, p2), @max(p3, p4)),
    };
}

fn isqrtFloor(n: i128) i128 {
    if (n <= 0) return 0;
    const u: u128 = @intCast(n);
    var r: u128 = std.math.sqrt(u);
    while ((r + 1) * (r + 1) <= u) r += 1;
    while (r * r > u) r -= 1;
    return @intCast(r);
}

/// Exact Nonlinear Integer Arithmetic (`QF_NIA`) Feasibility & Global Optimization Solver
/// combining:
/// 1. Iterative HC4 forward-backward interval narrowing (linear + bilinear + divisibility),
/// 2. Exact McCormick convex-hull envelope linearization + quadratic tangent-plane cuts over `LiaSolver`,
/// 3. Spatial Branch-and-Bound with incumbent pruning.
///
/// Directly solves nonlinear GPU schedule & memory constraints such as:
/// `tile_m * tile_n * elem_bytes <= 232448`, `M * N <= smem_cap`, and symbolic stride products!
pub const NiaSolver = struct {
    allocator: Allocator,
    vars: std.ArrayList(VarDecl) = .empty,
    ineqs: std.ArrayList(LinearIneq) = .empty,
    prods: std.ArrayList(BilinearEq) = .empty,
    max_bb_nodes: u32 = 4096,

    pub fn init(allocator: Allocator) NiaSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *NiaSolver) void {
        for (self.ineqs.items) |iq| self.allocator.free(iq.terms);
        self.ineqs.deinit(self.allocator);
        self.prods.deinit(self.allocator);
        self.vars.deinit(self.allocator);
    }

    /// Declares a bounded integer variable `lo <= x <= hi` with optional divisibility `div | x`.
    pub fn addVar(self: *NiaSolver, lo: i128, hi: i128) Allocator.Error!VarId {
        return self.addVarDiv(lo, hi, 1);
    }

    pub fn addVarDiv(self: *NiaSolver, lo: i128, hi: i128, div: i128) Allocator.Error!VarId {
        const id: VarId = @intCast(self.vars.items.len);
        const d = if (div <= 0) @as(i128, 1) else div;
        try self.vars.append(self.allocator, .{ .lo = lo, .hi = hi, .div = d });
        return id;
    }

    pub fn addLe(self: *NiaSolver, terms: []const lia_mod.Term, rhs: i128) Allocator.Error!void {
        const copy = try self.allocator.dupe(lia_mod.Term, terms);
        errdefer self.allocator.free(copy);
        try self.ineqs.append(self.allocator, .{ .terms = copy, .rhs = rhs });
    }

    pub fn addGe(self: *NiaSolver, terms: []const lia_mod.Term, rhs: i128) Error!void {
        const neg_terms = try self.allocator.alloc(lia_mod.Term, terms.len);
        errdefer self.allocator.free(neg_terms);
        for (terms, 0..) |t, i| {
            neg_terms[i] = .{
                .var_id = t.var_id,
                .coeff = expr.checkedSub(0, t.coeff) orelse return error.Overflow,
            };
        }
        const neg_rhs = expr.checkedSub(0, rhs) orelse return error.Overflow;
        try self.ineqs.append(self.allocator, .{ .terms = neg_terms, .rhs = neg_rhs });
    }

    pub fn addEq(self: *NiaSolver, terms: []const lia_mod.Term, rhs: i128) Error!void {
        try self.addLe(terms, rhs);
        try self.addGe(terms, rhs);
    }

    /// Introduces an auxiliary variable `w = x * y` with automatic interval bounds and McCormick coupling.
    pub fn addProduct(self: *NiaSolver, x: VarId, y: VarId) Error!VarId {
        const vx = self.vars.items[x];
        const vy = self.vars.items[y];
        const iv = intervalMul(vx.lo, vx.hi, vy.lo, vy.hi) orelse return error.Overflow;
        const w_lo = if (x == y and iv.lo < 0) @as(i128, 0) else iv.lo;
        const prod_div = expr.checkedMul(vx.div, vy.div) orelse 1;
        const w = try self.addVarDiv(w_lo, iv.hi, prod_div);
        try self.prods.append(self.allocator, .{ .prod = w, .lhs = x, .rhs = y });
        return w;
    }

    pub fn addSquare(self: *NiaSolver, x: VarId) Error!VarId {
        return self.addProduct(x, x);
    }

    /// Convenience helper for multilinear products like `tile_m * tile_n * elem_bytes`.
    pub fn addTripleProduct(self: *NiaSolver, a: VarId, b: VarId, c: VarId) Error!VarId {
        const ab = try self.addProduct(a, b);
        return self.addProduct(ab, c);
    }

    /// Sound real-relaxation Gröbner + CAD refutation check (`QF_NIA` -> `NlsatSolver`):
    /// if the continuous real relaxation over exact integer-coefficient polynomials (`|c| <= 2^50`)
    /// is algebraically inconsistent (`unsat`), the integer system is guaranteed `unsat`!
    fn tryRealGroebnerRefutation(self: *const NiaSolver, lo: []const i128, hi: []const i128) Allocator.Error!bool {
        if (self.prods.items.len == 0 or self.vars.items.len == 0) return false;
        const n = self.vars.items.len;
        const max_exact_int: i128 = 1 << 50;

        var is_prod = try self.allocator.alloc(bool, n);
        defer self.allocator.free(is_prod);
        @memset(is_prod, false);
        for (self.prods.items) |pr| {
            if (pr.prod >= n or pr.lhs >= n or pr.rhs >= n or pr.prod == pr.lhs or pr.prod == pr.rhs) return false;
            is_prod[pr.prod] = true;
        }

        var nia_to_cad = try self.allocator.alloc(?nlsat_mod.VarId, n);
        defer self.allocator.free(nia_to_cad);
        @memset(nia_to_cad, null);

        var cad = nlsat_mod.NlsatSolver.init(self.allocator);
        defer cad.deinit();

        for (0..n) |i| {
            if (!is_prod[i]) {
                if (cad.num_vars >= nlsat_mod.max_vars) return false;
                nia_to_cad[i] = cad.newVar() catch return false;
            }
        }

        var var_polys = try self.allocator.alloc(?nlsat_mod.MultiPoly, n);
        defer {
            for (var_polys) |*vp| {
                if (vp.*) |*p| p.deinit(self.allocator);
            }
            self.allocator.free(var_polys);
        }
        @memset(var_polys, null);

        for (0..n) |i| {
            if (nia_to_cad[i]) |cv| {
                var_polys[i] = try nlsat_mod.MultiPoly.variable(self.allocator, cv);
            }
        }

        var rounds: usize = 0;
        var pending = true;
        while (pending and rounds < 8) : (rounds += 1) {
            pending = false;
            for (self.prods.items) |pr| {
                if (var_polys[pr.prod] != null) continue;
                const lp = var_polys[pr.lhs] orelse {
                    pending = true;
                    continue;
                };
                const rp = var_polys[pr.rhs] orelse {
                    pending = true;
                    continue;
                };
                const mp = try nlsat_mod.MultiPoly.mul(self.allocator, lp, rp);
                if (mp.maxTotalDegree() > 4 or mp.terms.len > 16) {
                    var tmp = mp;
                    tmp.deinit(self.allocator);
                    return false;
                }
                var_polys[pr.prod] = mp;
            }
        }
        if (pending) return false;

        // Encode inequalities (automatically pairing `sum <= rhs` and `-sum <= -rhs` into `.eq`!):
        var used_ineq = try self.allocator.alloc(bool, self.ineqs.items.len);
        defer self.allocator.free(used_ineq);
        @memset(used_ineq, false);

        for (self.ineqs.items, 0..) |iq, idx| {
            if (used_ineq[idx]) continue;
            if (@abs(iq.rhs) > max_exact_int) return false;
            for (iq.terms) |t| {
                if (t.var_id >= n or @abs(t.coeff) > max_exact_int) return false;
            }

            // Check if a complementary `-sum <= -rhs` inequality exists:
            var is_eq = false;
            for (idx + 1..self.ineqs.items.len) |j| {
                if (used_ineq[j]) continue;
                const jq = self.ineqs.items[j];
                if (jq.rhs != -iq.rhs or jq.terms.len != iq.terms.len) continue;
                var neg_match = true;
                for (iq.terms) |ta| {
                    var found_t = false;
                    for (jq.terms) |tb| {
                        if (tb.var_id == ta.var_id and tb.coeff == -ta.coeff) {
                            found_t = true;
                            break;
                        }
                    }
                    if (!found_t) {
                        neg_match = false;
                        break;
                    }
                }
                if (neg_match) {
                    used_ineq[j] = true;
                    is_eq = true;
                    break;
                }
            }

            var acc = try nlsat_mod.MultiPoly.constant(self.allocator, -@as(f64, @floatFromInt(iq.rhs)));
            defer acc.deinit(self.allocator);
            for (iq.terms) |t| {
                const vp = var_polys[t.var_id] orelse return false;
                var scaled = try vp.scale(self.allocator, @floatFromInt(t.coeff));
                defer scaled.deinit(self.allocator);
                const next_acc = try nlsat_mod.MultiPoly.add(self.allocator, acc, scaled);
                acc.deinit(self.allocator);
                acc = next_acc;
            }
            try cad.assertPoly(acc, if (is_eq) .eq else .le);
        }

        // Encode finite primary bounds `[lo, hi]`:
        for (0..n) |i| {
            if (nia_to_cad[i]) |cv| {
                if (@abs(lo[i]) <= max_exact_int) {
                    var vp = try nlsat_mod.MultiPoly.variable(self.allocator, cv);
                    defer vp.deinit(self.allocator);
                    var cp = try nlsat_mod.MultiPoly.constant(self.allocator, -@as(f64, @floatFromInt(lo[i])));
                    defer cp.deinit(self.allocator);
                    var diff = try nlsat_mod.MultiPoly.add(self.allocator, vp, cp);
                    defer diff.deinit(self.allocator);
                    try cad.assertPoly(diff, .ge);
                }
                if (@abs(hi[i]) <= max_exact_int) {
                    var vp = try nlsat_mod.MultiPoly.variable(self.allocator, cv);
                    defer vp.deinit(self.allocator);
                    var cp = try nlsat_mod.MultiPoly.constant(self.allocator, -@as(f64, @floatFromInt(hi[i])));
                    defer cp.deinit(self.allocator);
                    var diff = try nlsat_mod.MultiPoly.add(self.allocator, vp, cp);
                    defer diff.deinit(self.allocator);
                    try cad.assertPoly(diff, .le);
                }
            }
        }

        // Only run fast bounded Gröbner + preprocessing + shallow CAD (`max_conflicts = 16`):
        var cres = try cad.solveWithBudget(16);
        defer cres.deinit(self.allocator);
        return cres == .unsat;
    }

    /// Checks feasibility (`sat` with verified exact integer witness, or `unsat`).
    pub fn solve(self: *const NiaSolver) Error!NiaResult {
        const n = self.vars.items.len;
        const lo = try self.allocator.alloc(i128, n);
        defer self.allocator.free(lo);
        const hi = try self.allocator.alloc(i128, n);
        defer self.allocator.free(hi);
        for (self.vars.items, 0..) |v, i| {
            lo[i] = v.lo;
            hi[i] = v.hi;
        }
        if (!self.tightenBox(lo, hi)) return .unsat;
        if (try self.tryRealGroebnerRefutation(lo, hi)) return .unsat;

        var nodes: u32 = 0;
        var out_model: ?NiaModel = null;
        errdefer if (out_model) |*m| m.deinit();

        const status = try self.bbSearch(lo, hi, &nodes, null, null, null, &out_model);
        return switch (status) {
            .found => .{ .sat = out_model.? },
            .pruned => .unsat,
            .limit => .unknown,
        };
    }

    /// Globally optimizes `obj_var` (`.minimize` or `.maximize`) over nonlinear integer constraints!
    pub fn optimize(self: *const NiaSolver, obj_var: VarId, dir: NiaOptDirection) Error!NiaOptResult {
        const n = self.vars.items.len;
        const lo = try self.allocator.alloc(i128, n);
        defer self.allocator.free(lo);
        const hi = try self.allocator.alloc(i128, n);
        defer self.allocator.free(hi);
        for (self.vars.items, 0..) |v, i| {
            lo[i] = v.lo;
            hi[i] = v.hi;
        }
        if (!self.tightenBox(lo, hi)) return .unsat;
        if (try self.tryRealGroebnerRefutation(lo, hi)) return .unsat;
        var nodes: u32 = 0;
        var best_val: ?i128 = null;
        var best_model: ?NiaModel = null;
        errdefer if (best_model) |*m| m.deinit();

        const status = try self.bbSearch(lo, hi, &nodes, obj_var, dir, &best_val, &best_model);
        if (best_model) |bm| {
            if (status == .limit) {
                var tmp = bm;
                tmp.deinit();
                return .unknown;
            }
            return .{ .optimal = .{
                .value = best_val.?,
                .model = bm,
                .nodes_explored = nodes,
            } };
        }
        return if (status == .limit) .unknown else .unsat;
    }

    const BbStatus = enum { found, pruned, limit };

    /// Iterative HC4 forward-backward interval tightening. Returns `false` iff the box is proven empty!
    fn tightenBox(self: *const NiaSolver, lo: []i128, hi: []i128) bool {
        var iter: u32 = 0;
        while (iter < 32) : (iter += 1) {
            var changed = false;

            // 1. Align to divisibility constraints.
            for (self.vars.items, 0..) |vd, i| {
                if (vd.div > 1) {
                    const nlo = ceilDiv(lo[i], vd.div) * vd.div;
                    const nhi = floorDiv(hi[i], vd.div) * vd.div;
                    if (nlo > lo[i]) {
                        lo[i] = nlo;
                        changed = true;
                    }
                    if (nhi < hi[i]) {
                        hi[i] = nhi;
                        changed = true;
                    }
                }
                if (lo[i] > hi[i]) return false;
            }

            // 2. Linear inequality bound propagation (`sum(a_i * x_i) <= rhs`).
            for (self.ineqs.items) |iq| {
                var min_sum: i128 = 0;
                var overflowed = false;
                for (iq.terms) |t| {
                    const term_min = if (t.coeff >= 0)
                        expr.checkedMul(t.coeff, lo[t.var_id])
                    else
                        expr.checkedMul(t.coeff, hi[t.var_id]);
                    const tm = term_min orelse {
                        overflowed = true;
                        break;
                    };
                    min_sum = expr.checkedAdd(min_sum, tm) orelse {
                        overflowed = true;
                        break;
                    };
                }
                if (overflowed) continue;
                if (min_sum > iq.rhs) return false;
                const slack = expr.checkedSub(iq.rhs, min_sum) orelse continue;

                for (iq.terms) |t| {
                    if (t.coeff > 0) {
                        const max_inc = floorDiv(slack, t.coeff);
                        const cand_hi = expr.checkedAdd(lo[t.var_id], max_inc) orelse continue;
                        if (cand_hi < hi[t.var_id]) {
                            hi[t.var_id] = cand_hi;
                            changed = true;
                            if (lo[t.var_id] > hi[t.var_id]) return false;
                        }
                    } else if (t.coeff < 0) {
                        const abs_c = expr.checkedSub(0, t.coeff) orelse continue;
                        const max_dec = floorDiv(slack, abs_c);
                        const cand_lo = expr.checkedSub(hi[t.var_id], max_dec) orelse continue;
                        if (cand_lo > lo[t.var_id]) {
                            lo[t.var_id] = cand_lo;
                            changed = true;
                            if (lo[t.var_id] > hi[t.var_id]) return false;
                        }
                    }
                }
            }

            // 3. Bilinear forward & backward narrowing (`w == x * y`).
            for (self.prods.items) |pr| {
                const xl = lo[pr.lhs];
                const xu = hi[pr.lhs];
                const yl = lo[pr.rhs];
                const yu = hi[pr.rhs];
                if (intervalMul(xl, xu, yl, yu)) |iv| {
                    const fwd_lo = if (pr.lhs == pr.rhs and xl <= 0 and xu >= 0) @as(i128, 0) else iv.lo;
                    if (fwd_lo > lo[pr.prod]) {
                        lo[pr.prod] = fwd_lo;
                        changed = true;
                    }
                    if (iv.hi < hi[pr.prod]) {
                        hi[pr.prod] = iv.hi;
                        changed = true;
                    }
                    if (lo[pr.prod] > hi[pr.prod]) return false;
                }

                // Backward tightening for squares `w == x^2`.
                if (pr.lhs == pr.rhs) {
                    if (hi[pr.prod] < 0) return false;
                    const max_abs = isqrtFloor(hi[pr.prod]);
                    if (-max_abs > lo[pr.lhs]) {
                        lo[pr.lhs] = -max_abs;
                        changed = true;
                    }
                    if (max_abs < hi[pr.lhs]) {
                        hi[pr.lhs] = max_abs;
                        changed = true;
                    }
                    if (lo[pr.lhs] > hi[pr.lhs]) return false;
                } else {
                    // Backward `x = w / y` when `0 not in [yl, yu]`.
                    if (yl > 0) {
                        const nlo = if (lo[pr.prod] >= 0) ceilDiv(lo[pr.prod], yu) else ceilDiv(lo[pr.prod], yl);
                        const nhi = if (hi[pr.prod] >= 0) floorDiv(hi[pr.prod], yl) else floorDiv(hi[pr.prod], yu);
                        if (nlo > lo[pr.lhs]) {
                            lo[pr.lhs] = nlo;
                            changed = true;
                        }
                        if (nhi < hi[pr.lhs]) {
                            hi[pr.lhs] = nhi;
                            changed = true;
                        }
                        if (lo[pr.lhs] > hi[pr.lhs]) return false;
                    }
                    // Backward `y = w / x` when `0 not in [xl, xu]`.
                    if (xl > 0) {
                        const nlo = if (lo[pr.prod] >= 0) ceilDiv(lo[pr.prod], xu) else ceilDiv(lo[pr.prod], xl);
                        const nhi = if (hi[pr.prod] >= 0) floorDiv(hi[pr.prod], xl) else floorDiv(hi[pr.prod], xu);
                        if (nlo > lo[pr.rhs]) {
                            lo[pr.rhs] = nlo;
                            changed = true;
                        }
                        if (nhi < hi[pr.rhs]) {
                            hi[pr.rhs] = nhi;
                            changed = true;
                        }
                        if (lo[pr.rhs] > hi[pr.rhs]) return false;
                    }
                }
            }

            if (!changed) break;
        }
        return true;
    }

    fn verifyExact(self: *const NiaSolver, vals: []const i128) bool {
        for (self.vars.items, 0..) |vd, i| {
            if (vals[i] < vd.lo or vals[i] > vd.hi) return false;
            if (vd.div > 1 and @mod(vals[i], vd.div) != 0) return false;
        }
        for (self.ineqs.items) |iq| {
            var s: i128 = 0;
            for (iq.terms) |t| {
                const p = expr.checkedMul(t.coeff, vals[t.var_id]) orelse return false;
                s = expr.checkedAdd(s, p) orelse return false;
            }
            if (s > iq.rhs) return false;
        }
        for (self.prods.items) |pr| {
            const p = expr.checkedMul(vals[pr.lhs], vals[pr.rhs]) orelse return false;
            if (vals[pr.prod] != p) return false;
        }
        return true;
    }

    fn bbSearch(
        self: *const NiaSolver,
        lo_in: []const i128,
        hi_in: []const i128,
        nodes: *u32,
        obj_var_opt: ?VarId,
        dir_opt: ?NiaOptDirection,
        best_val_opt: ?*?i128,
        best_model_out: *?NiaModel,
    ) Error!BbStatus {
        if (nodes.* >= self.max_bb_nodes) return .limit;
        nodes.* += 1;

        const n = self.vars.items.len;
        const lo = try self.allocator.dupe(i128, lo_in);
        defer self.allocator.free(lo);
        const hi = try self.allocator.dupe(i128, hi_in);
        defer self.allocator.free(hi);

        // Apply incumbent pruning bound when optimizing!
        if (obj_var_opt) |ov| {
            if (best_val_opt.?.*) |bv_inc| {
                if (dir_opt.? == .maximize) {
                    if (bv_inc + 1 > lo[ov]) lo[ov] = bv_inc + 1;
                } else {
                    if (bv_inc - 1 < hi[ov]) hi[ov] = bv_inc - 1;
                }
            }
        }

        // 1. HC4 interval tightening.
        if (!self.tightenBox(lo, hi)) return .pruned;

        // 2. Build McCormick Envelope + Quadratic Tangent-Plane LIA Relaxation!
        var lia = lia_mod.LiaSolver.init(self.allocator);
        defer lia.deinit();

        for (self.vars.items, 0..) |vd, i| {
            const vid: u32 = @intCast(i);
            try lia.addGe(&.{.{ .var_id = vid, .coeff = 1 }}, lo[i]);
            try lia.addLe(&.{.{ .var_id = vid, .coeff = 1 }}, hi[i]);
            if (vd.div > 1) {
                try lia.addDivisible(&.{.{ .var_id = vid, .coeff = 1 }}, 0, vd.div);
            }
        }

        for (self.ineqs.items) |iq| {
            try lia.addLe(iq.terms, iq.rhs);
        }

        for (self.prods.items) |pr| {
            const xl = lo[pr.lhs];
            const xu = hi[pr.lhs];
            const yl = lo[pr.rhs];
            const yu = hi[pr.rhs];

            if (xl == xu) {
                try lia.addEq(&.{ .{ .var_id = pr.prod, .coeff = 1 }, .{ .var_id = pr.rhs, .coeff = -xl } }, 0);
            } else if (yl == yu) {
                try lia.addEq(&.{ .{ .var_id = pr.prod, .coeff = 1 }, .{ .var_id = pr.lhs, .coeff = -yl } }, 0);
            } else {
                // Exact 4-facet McCormick convex hull of `w = x * y` on `[xl, xu] x [yl, yu]`:
                const xlyl = expr.checkedMul(xl, yl) orelse return error.Overflow;
                const xuyu = expr.checkedMul(xu, yu) orelse return error.Overflow;
                const xuyl = expr.checkedMul(xu, yl) orelse return error.Overflow;
                const xlyu = expr.checkedMul(xl, yu) orelse return error.Overflow;

                if (pr.lhs == pr.rhs) {
                    // Tighter quadratic envelope for `w = x^2` on `[xl, xu]`:
                    // Secant upper bound: `w - (xl + xu) * x <= -xl * xu`
                    const sum_x = expr.checkedAdd(xl, xu) orelse return error.Overflow;
                    const neg_sum = expr.checkedSub(0, sum_x) orelse return error.Overflow;
                    const neg_prod = expr.checkedSub(0, xlyu) orelse return error.Overflow;
                    try lia.addLe(&.{ .{ .var_id = pr.prod, .coeff = 1 }, .{ .var_id = pr.lhs, .coeff = neg_sum } }, neg_prod);

                    // Tangent-plane lower cuts at `xl`, `xu`, and midpoint `xm`: `2*x0*x - w <= x0^2`.
                    const xm = floorDiv(sum_x, 2);
                    for ([_]i128{ xl, xm, xu }) |x0| {
                        const two_x0 = expr.checkedMul(2, x0) orelse return error.Overflow;
                        const x0_sq = expr.checkedMul(x0, x0) orelse return error.Overflow;
                        try lia.addLe(&.{ .{ .var_id = pr.lhs, .coeff = two_x0 }, .{ .var_id = pr.prod, .coeff = -1 } }, x0_sq);
                    }
                } else {
                    // Lower McCormick 1: `yl*x + xl*y - w <= xl*yl`
                    try lia.addLe(&.{
                        .{ .var_id = pr.lhs, .coeff = yl },
                        .{ .var_id = pr.rhs, .coeff = xl },
                        .{ .var_id = pr.prod, .coeff = -1 },
                    }, xlyl);
                    // Lower McCormick 2: `yu*x + xu*y - w <= xu*yu`
                    try lia.addLe(&.{
                        .{ .var_id = pr.lhs, .coeff = yu },
                        .{ .var_id = pr.rhs, .coeff = xu },
                        .{ .var_id = pr.prod, .coeff = -1 },
                    }, xuyu);
                    // Upper McCormick 3: `w - yl*x - xu*y <= -xu*yl`
                    try lia.addLe(&.{
                        .{ .var_id = pr.prod, .coeff = 1 },
                        .{ .var_id = pr.lhs, .coeff = -yl },
                        .{ .var_id = pr.rhs, .coeff = -xu },
                    }, -xuyl);
                    // Upper McCormick 4: `w - yu*x - xl*y <= -xl*yu`
                    try lia.addLe(&.{
                        .{ .var_id = pr.prod, .coeff = 1 },
                        .{ .var_id = pr.lhs, .coeff = -yu },
                        .{ .var_id = pr.rhs, .coeff = -xl },
                    }, -xlyu);
                }
            }
        }

        // Solve the McCormick LIA relaxation!
        var lia_res = try lia.solve();
        defer lia_res.deinit(self.allocator);
        if (lia_res == .unsat) return .pruned;

        var cand_owned: ?[]i128 = try self.allocator.alloc(i128, n);
        errdefer if (cand_owned) |c| self.allocator.free(c);
        const cand = cand_owned.?;
        for (0..n) |i| cand[i] = lia_res.sat.get(@intCast(i));

        // 3. Check nonlinear violation across all bilinear constraints.
        var worst_viol: u128 = 0;
        var worst_prod_idx: ?usize = null;
        for (self.prods.items, 0..) |pr, idx| {
            const exact_p = expr.checkedMul(cand[pr.lhs], cand[pr.rhs]) orelse return error.Overflow;
            const diff = cand[pr.prod] - exact_p;
            const v_abs = expr.absU128(diff);
            if (v_abs > worst_viol) {
                worst_viol = v_abs;
                worst_prod_idx = idx;
            }
        }

        // Exact nonlinear feasibility achieved!
        if (worst_prod_idx == null and self.verifyExact(cand)) {
            if (obj_var_opt) |ov| {
                const cur_obj = cand[ov];
                const is_better = if (best_val_opt.?.*) |inc|
                    (if (dir_opt.? == .maximize) cur_obj > inc else cur_obj < inc)
                else
                    true;
                cand_owned = null;
                if (is_better) {
                    if (best_model_out.*) |*old| old.deinit();
                    best_val_opt.?.* = cur_obj;
                    best_model_out.* = .{ .allocator = self.allocator, .values = cand };
                } else {
                    self.allocator.free(cand);
                }
                // Continue searching this box with binary-search splitting on `ov` so optimization
                // converges in O(log(span)) instead of stepping linearly from the minimum corner!
                if (dir_opt.? == .maximize) {
                    if (cur_obj + 1 > lo[ov]) lo[ov] = cur_obj + 1;
                } else {
                    if (cur_obj - 1 < hi[ov]) hi[ov] = cur_obj - 1;
                }
                if (lo[ov] > hi[ov]) return .pruned;
                if (lo[ov] < hi[ov]) {
                    const omid = floorDiv(lo[ov] + hi[ov], 2);
                    const saved_lo = lo[ov];
                    const saved_hi = hi[ov];
                    if (dir_opt.? == .maximize) {
                        lo[ov] = omid + 1;
                        const r_hi = try self.bbSearch(lo, hi, nodes, obj_var_opt, dir_opt, best_val_opt, best_model_out);
                        lo[ov] = saved_lo;
                        if (r_hi == .limit) return .limit;
                        hi[ov] = omid;
                        const r_lo = try self.bbSearch(lo, hi, nodes, obj_var_opt, dir_opt, best_val_opt, best_model_out);
                        hi[ov] = saved_hi;
                        return r_lo;
                    } else {
                        hi[ov] = omid;
                        const r_lo = try self.bbSearch(lo, hi, nodes, obj_var_opt, dir_opt, best_val_opt, best_model_out);
                        hi[ov] = saved_hi;
                        if (r_lo == .limit) return .limit;
                        lo[ov] = omid + 1;
                        const r_hi = try self.bbSearch(lo, hi, nodes, obj_var_opt, dir_opt, best_val_opt, best_model_out);
                        lo[ov] = saved_lo;
                        return r_hi;
                    }
                }
                return self.bbSearch(lo, hi, nodes, obj_var_opt, dir_opt, best_val_opt, best_model_out);
            } else {
                cand_owned = null;
                best_model_out.* = .{ .allocator = self.allocator, .values = cand };
                return .found;
            }
        }

        // 4. Spatial Branching: split the wider variable participating in the most-violated product!
        const w_idx = worst_prod_idx orelse {
            cand_owned = null;
            self.allocator.free(cand);
            return .pruned;
        };
        const pr = self.prods.items[w_idx];
        const span_l = hi[pr.lhs] - lo[pr.lhs];
        const span_r = hi[pr.rhs] - lo[pr.rhs];
        const branch_v: VarId = if (span_l >= span_r) pr.lhs else pr.rhs;
        const cand_v = cand[branch_v];
        cand_owned = null;
        self.allocator.free(cand);

        if (lo[branch_v] >= hi[branch_v]) return .pruned;

        const d = self.vars.items[branch_v].div;
        const mid_raw = floorDiv(lo[branch_v] + hi[branch_v], 2);
        // Use balanced midpoint splitting during optimization (and near relaxation point during feasibility).
        const raw_split = if (obj_var_opt == null and cand_v >= lo[branch_v] and cand_v < hi[branch_v]) cand_v else mid_raw;
        var split_lo = floorDiv(raw_split, d) * d;
        if (split_lo < lo[branch_v]) split_lo = lo[branch_v];
        if (split_lo >= hi[branch_v]) split_lo = hi[branch_v] - d;
        const split_hi = split_lo + d;

        // Explore high branch first when maximizing (finds strong incumbent earlier!), low first when minimizing.
        const high_first = (dir_opt != null and dir_opt.? == .maximize);

        for (0..2) |step| {
            const do_high = (step == 0) == high_first;
            const saved_lo = lo[branch_v];
            const saved_hi = hi[branch_v];
            if (do_high) {
                lo[branch_v] = split_hi;
            } else {
                hi[branch_v] = split_lo;
            }
            const sub = try self.bbSearch(lo, hi, nodes, obj_var_opt, dir_opt, best_val_opt, best_model_out);
            lo[branch_v] = saved_lo;
            hi[branch_v] = saved_hi;
            if (sub == .limit) return .limit;
            if (sub == .found and obj_var_opt == null) return .found;
        }
        return .pruned;
    }
};

/// Phase 7: Exact Univariate Sturm Sequence + 1D Cylindrical Algebraic Decomposition (`SturmCad`)!
/// Isolates real roots and constructs exact sample points (roots + open-interval midpoints) for
/// arbitrary-degree univariate polynomials `sum_{k=0}^d coeffs[k] * x^k`.
pub const SturmCad = struct {
    pub fn trimDegree(coeffs: []const f64) usize {
        var d = coeffs.len;
        while (d > 1 and @abs(coeffs[d - 1]) < 1e-13) d -= 1;
        return d;
    }

    pub fn eval(coeffs: []const f64, x: f64) f64 {
        if (coeffs.len == 0) return 0.0;
        var acc: f64 = 0.0;
        var i = coeffs.len;
        while (i > 0) {
            i -= 1;
            acc = @mulAdd(f64, acc, x, coeffs[i]);
        }
        return acc;
    }

    pub fn evalDeriv(coeffs: []const f64, x: f64) f64 {
        if (coeffs.len <= 1) return 0.0;
        var acc: f64 = 0.0;
        var i = coeffs.len;
        while (i > 1) {
            i -= 1;
            acc = @mulAdd(f64, acc, x, coeffs[i] * @as(f64, @floatFromInt(i)));
        }
        return acc;
    }

    /// Computes negative Euclidean polynomial remainder `-rem(a, b)` for Sturm sequence construction.
    fn negPolyRem(allocator: Allocator, a_in: []const f64, b_in: []const f64) Allocator.Error![]f64 {
        const da = trimDegree(a_in);
        const db = trimDegree(b_in);
        if (db == 0 or @abs(b_in[db - 1]) < 1e-13 or da < db) {
            const out = try allocator.dupe(f64, a_in[0..da]);
            for (out) |*v| v.* = -v.*;
            return out;
        }
        var rem = try allocator.dupe(f64, a_in[0..da]);
        errdefer allocator.free(rem);
        const lead_b = b_in[db - 1];
        var k: usize = da;
        while (k >= db) {
            k -= 1;
            const c = rem[k] / lead_b;
            if (@abs(c) > 0.0) {
                const shift = k - (db - 1);
                for (0..db) |j| {
                    rem[shift + j] -= c * b_in[j];
                }
            }
            rem[k] = 0.0;
            if (k == 0) break;
        }
        for (rem) |*v| v.* = -v.*;
        const d_out = trimDegree(rem);
        if (d_out < rem.len) {
            const shrunk = try allocator.dupe(f64, rem[0..d_out]);
            allocator.free(rem);
            return shrunk;
        }
        return rem;
    }

    fn signChangesAt(chain: []const []f64, x: f64) u32 {
        var changes: u32 = 0;
        var prev_sign: i8 = 0;
        for (chain) |p| {
            const v = eval(p, x);
            const s: i8 = if (v > 1e-12) 1 else if (v < -1e-12) -1 else 0;
            if (s != 0) {
                if (prev_sign != 0 and s != prev_sign) changes += 1;
                prev_sign = s;
            }
        }
        return changes;
    }

    fn buildSturmChain(allocator: Allocator, coeffs: []const f64) Allocator.Error!std.ArrayList([]f64) {
        var chain: std.ArrayList([]f64) = .empty;
        errdefer {
            for (chain.items) |p| allocator.free(p);
            chain.deinit(allocator);
        }
        const d = trimDegree(coeffs);
        if (d == 0) return chain;
        {
            const p0 = try allocator.dupe(f64, coeffs[0..d]);
            errdefer allocator.free(p0);
            try chain.append(allocator, p0);
        }
        if (d == 1) return chain;

        {
            const p1 = try allocator.alloc(f64, d - 1);
            errdefer allocator.free(p1);
            for (1..d) |i| p1[i - 1] = coeffs[i] * @as(f64, @floatFromInt(i));
            try chain.append(allocator, p1);
        }

        while (true) {
            const prev2 = chain.items[chain.items.len - 2];
            const prev1 = chain.items[chain.items.len - 1];
            const dp1 = trimDegree(prev1);
            if (dp1 <= 1 and @abs(prev1[0]) < 1e-12) break;
            if (dp1 <= 1) break;
            const nrem = try negPolyRem(allocator, prev2, prev1);
            const dn = trimDegree(nrem);
            if (dn == 1 and @abs(nrem[0]) < 1e-12) {
                allocator.free(nrem);
                break;
            }
            errdefer allocator.free(nrem);
            try chain.append(allocator, nrem);
        }
        return chain;
    }

    /// Isolates all distinct real roots of `coeffs` in `[lo, hi]` sorted ascending, refined to `< 1e-13`!
    pub fn isolateRoots(allocator: Allocator, coeffs: []const f64, lo: f64, hi: f64) Allocator.Error![]f64 {
        var roots: std.ArrayList(f64) = .empty;
        errdefer roots.deinit(allocator);
        const d = trimDegree(coeffs);
        if (d <= 1 or lo > hi) return roots.toOwnedSlice(allocator);

        if (d == 2) {
            // Exact linear root `c0 + c1 * x = 0`
            if (@abs(coeffs[1]) > 1e-13) {
                const r = -coeffs[0] / coeffs[1];
                if (r >= lo - 1e-11 and r <= hi + 1e-11) {
                    try roots.append(allocator, std.math.clamp(r, lo, hi));
                }
            }
            return roots.toOwnedSlice(allocator);
        }
        if (d == 3) {
            // Numerically stable Citardauq / quadratic roots `c0 + c1 * x + c2 * x^2 = 0`
            const c0 = coeffs[0];
            const c1 = coeffs[1];
            const c2 = coeffs[2];
            const disc = c1 * c1 - 4.0 * c2 * c0;
            if (disc >= -1e-12) {
                const s = @sqrt(@max(0.0, disc));
                var r1 = (-c1 - s) / (2.0 * c2);
                var r2 = (-c1 + s) / (2.0 * c2);
                if (r1 > r2) std.mem.swap(f64, &r1, &r2);
                if (r1 >= lo - 1e-11 and r1 <= hi + 1e-11) try roots.append(allocator, std.math.clamp(r1, lo, hi));
                if (@abs(r2 - r1) > 1e-10 and r2 >= lo - 1e-11 and r2 <= hi + 1e-11) {
                    try roots.append(allocator, std.math.clamp(r2, lo, hi));
                }
            }
            return roots.toOwnedSlice(allocator);
        }

        // General degree >= 3: Sturm sequence root isolation + Newton/bisection hybrid!
        var chain = try buildSturmChain(allocator, coeffs);
        defer {
            for (chain.items) |p| allocator.free(p);
            chain.deinit(allocator);
        }

        const WorkItem = struct { a: f64, b: f64, va: u32, vb: u32, depth: u32 };
        var stack: std.ArrayList(WorkItem) = .empty;
        defer stack.deinit(allocator);

        // Nudge endpoints slightly if exact root sits on boundary
        const eps_nudge = 1e-11;
        if (@abs(eval(coeffs, lo)) <= 1e-10) try roots.append(allocator, lo);
        const a0 = if (@abs(eval(coeffs, lo)) <= 1e-10) lo + eps_nudge else lo;
        const b0 = if (@abs(eval(coeffs, hi)) <= 1e-10) hi - eps_nudge else hi;
        if (a0 < b0) {
            const va = signChangesAt(chain.items, a0);
            const vb = signChangesAt(chain.items, b0);
            if (va > vb) try stack.append(allocator, .{ .a = a0, .b = b0, .va = va, .vb = vb, .depth = 0 });
        }

        while (stack.items.len > 0) {
            const it = stack.pop().?;
            const count = if (it.va > it.vb) it.va - it.vb else 0;
            if (count == 0) continue;
            if ((count == 1 and (it.b - it.a) < 1e-4) or it.depth >= 48) {
                var x = 0.5 * (it.a + it.b);
                var left = it.a;
                var right = it.b;
                const fl = eval(coeffs, left);
                for (0..20) |_| {
                    const fx = eval(coeffs, x);
                    if (@abs(fx) < 1e-13) break;
                    const dfx = evalDeriv(coeffs, x);
                    const nx = if (@abs(dfx) > 1e-12) x - fx / dfx else 0.5 * (left + right);
                    x = if (nx > left and nx < right) nx else 0.5 * (left + right);
                    if (fl * eval(coeffs, x) <= 0.0) right = x else left = x;
                }
                try roots.append(allocator, x);
                continue;
            }
            const mid = 0.5 * (it.a + it.b);
            if (@abs(eval(coeffs, mid)) < 1e-12) {
                try roots.append(allocator, mid);
                const ml = mid - eps_nudge;
                const mr = mid + eps_nudge;
                if (mr < it.b) {
                    const vmr = signChangesAt(chain.items, mr);
                    if (vmr > it.vb) try stack.append(allocator, .{ .a = mr, .b = it.b, .va = vmr, .vb = it.vb, .depth = it.depth + 1 });
                }
                if (it.a < ml) {
                    const vml = signChangesAt(chain.items, ml);
                    if (it.va > vml) try stack.append(allocator, .{ .a = it.a, .b = ml, .va = it.va, .vb = vml, .depth = it.depth + 1 });
                }
            } else {
                const vm = signChangesAt(chain.items, mid);
                if (vm > it.vb) try stack.append(allocator, .{ .a = mid, .b = it.b, .va = vm, .vb = it.vb, .depth = it.depth + 1 });
                if (it.va > vm) try stack.append(allocator, .{ .a = it.a, .b = mid, .va = it.va, .vb = vm, .depth = it.depth + 1 });
            }
        }
        if (@abs(eval(coeffs, hi)) <= 1e-10 and hi > lo) try roots.append(allocator, hi);
        std.mem.sort(f64, roots.items, {}, std.sort.asc(f64));
        // Deduplicate close roots (including even-multiplicity roots isolated via derivative!):
        if (d >= 3) {
            const deriv = try allocator.alloc(f64, d - 1);
            defer allocator.free(deriv);
            for (1..d) |i| deriv[i - 1] = coeffs[i] * @as(f64, @floatFromInt(i));
            const droots = try isolateRoots(allocator, deriv, lo, hi);
            defer allocator.free(droots);
            for (droots) |dr| {
                if (@abs(eval(coeffs, dr)) <= 1e-9) try roots.append(allocator, dr);
            }
            std.mem.sort(f64, roots.items, {}, std.sort.asc(f64));
        }
        var write_i: usize = 0;
        for (roots.items) |r| {
            if (write_i == 0 or @abs(r - roots.items[write_i - 1]) > 1e-7) {
                roots.items[write_i] = r;
                write_i += 1;
            }
        }
        roots.items.len = write_i;
        return roots.toOwnedSlice(allocator);
    }

    /// Builds complete 1D Cylindrical Algebraic Decomposition sample points across a family of polynomials!
    pub fn cadSamplePoints(allocator: Allocator, polys: []const []const f64, lo: f64, hi: f64) Allocator.Error![]f64 {
        var all_pts: std.ArrayList(f64) = .empty;
        errdefer all_pts.deinit(allocator);
        try all_pts.append(allocator, lo);
        try all_pts.append(allocator, hi);
        for (polys) |p| {
            const rs = try isolateRoots(allocator, p, lo, hi);
            defer allocator.free(rs);
            try all_pts.appendSlice(allocator, rs);
        }
        std.mem.sort(f64, all_pts.items, {}, std.sort.asc(f64));
        var uniq: std.ArrayList(f64) = .empty;
        defer uniq.deinit(allocator);
        for (all_pts.items) |pt| {
            if (uniq.items.len == 0 or @abs(pt - uniq.items[uniq.items.len - 1]) > 1e-8) {
                try uniq.append(allocator, pt);
            }
        }
        all_pts.clearRetainingCapacity();
        for (uniq.items, 0..) |pt, idx| {
            try all_pts.append(allocator, pt);
            if (idx + 1 < uniq.items.len) {
                try all_pts.append(allocator, 0.5 * (pt + uniq.items[idx + 1]));
            }
        }
        return all_pts.toOwnedSlice(allocator);
    }
};

/// Continuous Nonlinear Real Arithmetic (`QF_NRA`) CAD/Sturm + Quadratic Projection + Interval-Newton Solver!
/// Supports bounded/semi-bounded continuous `f64` domains, linear inequalities, bilinear/quadratic equations
/// `w == x * y`, and arbitrary-degree univariate polynomial sign conditions.
pub const NraSolver = struct {
    pub const Term = struct { var_id: VarId, coeff: f64 };
    pub const Ineq = struct { terms: []Term, rhs: f64 };
    pub const Box = struct { lo: f64, hi: f64 };
    pub const PolySign = enum { le_zero, lt_zero, eq_zero };
    pub const PolyAtom = struct { var_id: VarId, coeffs: []f64, sign: PolySign };
    pub const Result = union(enum) {
        sat: []f64,
        unsat,
        unknown,

        pub fn deinit(self: *Result, allocator: Allocator) void {
            if (self.* == .sat) allocator.free(self.sat);
        }
    };

    allocator: Allocator,
    vars: std.ArrayList(Box) = .empty,
    ineqs: std.ArrayList(Ineq) = .empty,
    prods: std.ArrayList(BilinearEq) = .empty,
    polys: std.ArrayList(PolyAtom) = .empty,
    eps: f64 = 1e-5,
    max_nodes: u32 = 4096,

    pub fn init(allocator: Allocator) NraSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *NraSolver) void {
        for (self.ineqs.items) |iq| self.allocator.free(iq.terms);
        self.ineqs.deinit(self.allocator);
        for (self.polys.items) |pa| self.allocator.free(pa.coeffs);
        self.polys.deinit(self.allocator);
        self.prods.deinit(self.allocator);
        self.vars.deinit(self.allocator);
    }

    pub fn addGe(self: *NraSolver, terms: []const Term, rhs: f64) Allocator.Error!void {
        const neg_t = try self.allocator.alloc(Term, terms.len);
        errdefer self.allocator.free(neg_t);
        for (terms, 0..) |t, i| neg_t[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
        try self.ineqs.append(self.allocator, .{ .terms = neg_t, .rhs = -rhs });
    }

    pub fn addEq(self: *NraSolver, terms: []const Term, rhs: f64) Allocator.Error!void {
        try self.addLe(terms, rhs);
        try self.addGe(terms, rhs);
    }

    pub fn addPolyConstraint(self: *NraSolver, var_id: VarId, coeffs: []const f64, sign: PolySign) Allocator.Error!void {
        const copy = try self.allocator.dupe(f64, coeffs);
        errdefer self.allocator.free(copy);
        try self.polys.append(self.allocator, .{ .var_id = var_id, .coeffs = copy, .sign = sign });
    }

    pub fn addVar(self: *NraSolver, lo: f64, hi: f64) Allocator.Error!VarId {
        const id: VarId = @intCast(self.vars.items.len);
        try self.vars.append(self.allocator, .{ .lo = lo, .hi = hi });
        return id;
    }

    pub fn addLe(self: *NraSolver, terms: []const Term, rhs: f64) Allocator.Error!void {
        const copy = try self.allocator.dupe(Term, terms);
        errdefer self.allocator.free(copy);
        try self.ineqs.append(self.allocator, .{ .terms = copy, .rhs = rhs });
    }

    pub fn addProduct(self: *NraSolver, x: VarId, y: VarId) Allocator.Error!VarId {
        const vx = self.vars.items[x];
        const vy = self.vars.items[y];
        const p1 = vx.lo * vy.lo;
        const p2 = vx.lo * vy.hi;
        const p3 = vx.hi * vy.lo;
        const p4 = vx.hi * vy.hi;
        var w_lo = @min(@min(p1, p2), @min(p3, p4));
        const w_hi = @max(@max(p1, p2), @max(p3, p4));
        if (x == y and vx.lo <= 0 and vx.hi >= 0) w_lo = 0.0;
        const w = try self.addVar(w_lo, w_hi);
        try self.prods.append(self.allocator, .{ .prod = w, .lhs = x, .rhs = y });
        return w;
    }

    pub fn isProdVarPublic(self: *const NraSolver, v: VarId) bool {
        return self.isProdVar(v);
    }

    fn isProdVar(self: *const NraSolver, v: VarId) bool {
        for (self.prods.items) |pr| {
            if (pr.prod == v) return true;
        }
        return false;
    }

    fn findSquareVar(self: *const NraSolver, x: VarId) ?VarId {
        for (self.prods.items) |pr| {
            if (pr.lhs == x and pr.rhs == x) return pr.prod;
        }
        return null;
    }

    fn evalPolyInterval(coeffs: []const f64, xl: f64, xu: f64) Box {
        if (coeffs.len == 0) return .{ .lo = 0.0, .hi = 0.0 };
        var lo_acc = coeffs[0];
        var hi_acc = coeffs[0];
        var pow_lo: f64 = 1.0;
        var pow_hi: f64 = 1.0;
        for (1..coeffs.len) |k| {
            if (k % 2 == 0) {
                const a2 = xl * xl;
                const b2 = xu * xu;
                pow_lo = if (xl <= 0.0 and xu >= 0.0) 0.0 else @min(a2, b2);
                pow_hi = @max(a2, b2);
            } else {
                const p1 = pow_lo * xl;
                const p2 = pow_lo * xu;
                const p3 = pow_hi * xl;
                const p4 = pow_hi * xu;
                pow_lo = @min(@min(p1, p2), @min(p3, p4));
                pow_hi = @max(@max(p1, p2), @max(p3, p4));
            }
            const c = coeffs[k];
            if (c >= 0.0) {
                lo_acc += c * pow_lo;
                hi_acc += c * pow_hi;
            } else {
                lo_acc += c * pow_hi;
                hi_acc += c * pow_lo;
            }
        }
        return .{ .lo = lo_acc, .hi = hi_acc };
    }

    fn tighten(self: *const NraSolver, lo: []f64, hi: []f64) bool {
        var iter: u32 = 0;
        while (iter < 28) : (iter += 1) {
            var changed = false;
            for (self.ineqs.items) |iq| {
                var min_sum: f64 = 0.0;
                for (iq.terms) |t| {
                    min_sum += if (t.coeff >= 0) t.coeff * lo[t.var_id] else t.coeff * hi[t.var_id];
                }
                if (min_sum > iq.rhs + 1e-9) return false;
                const slack = @max(0.0, iq.rhs - min_sum);
                for (iq.terms) |t| {
                    if (t.coeff > 1e-12) {
                        const nhi = lo[t.var_id] + slack / t.coeff;
                        if (nhi + 1e-12 < hi[t.var_id]) {
                            hi[t.var_id] = nhi;
                            changed = true;
                        }
                    } else if (t.coeff < -1e-12) {
                        const nlo = hi[t.var_id] - slack / (-t.coeff);
                        if (nlo > lo[t.var_id] + 1e-12) {
                            lo[t.var_id] = nlo;
                            changed = true;
                        }
                    }
                    if (lo[t.var_id] > hi[t.var_id] + 1e-9) return false;
                }

                // Quadratic parabola projection (`a * x^2 + b * x + rest_min <= rhs`)!
                for (iq.terms) |t_lin| {
                    const sq_v = self.findSquareVar(t_lin.var_id) orelse continue;
                    var a_coeff: f64 = 0.0;
                    for (iq.terms) |t2| {
                        if (t2.var_id == sq_v) a_coeff += t2.coeff;
                    }
                    if (a_coeff <= 1e-12) continue;
                    const x_v = t_lin.var_id;
                    const b_coeff = t_lin.coeff;
                    var rest_min: f64 = 0.0;
                    for (iq.terms) |t2| {
                        if (t2.var_id == x_v or t2.var_id == sq_v) continue;
                        rest_min += if (t2.coeff >= 0) t2.coeff * lo[t2.var_id] else t2.coeff * hi[t2.var_id];
                    }
                    // `a * x^2 + b * x + (rest_min - rhs) <= 0` with `a > 0`:
                    const c_val = rest_min - iq.rhs;
                    const disc = b_coeff * b_coeff - 4.0 * a_coeff * c_val;
                    if (disc < -1e-9) return false;
                    const s = @sqrt(@max(0.0, disc));
                    const r_lo = (-b_coeff - s) / (2.0 * a_coeff);
                    const r_hi = (-b_coeff + s) / (2.0 * a_coeff);
                    if (r_lo > lo[x_v] + 1e-12) {
                        lo[x_v] = r_lo;
                        changed = true;
                    }
                    if (r_hi + 1e-12 < hi[x_v]) {
                        hi[x_v] = r_hi;
                        changed = true;
                    }
                    if (lo[x_v] > hi[x_v] + 1e-9) return false;
                }
            }
            for (self.polys.items) |pa| {
                const pbox = evalPolyInterval(pa.coeffs, lo[pa.var_id], hi[pa.var_id]);
                switch (pa.sign) {
                    .le_zero => if (pbox.lo > 1e-9) return false,
                    .lt_zero => if (pbox.lo >= -1e-11) return false,
                    .eq_zero => if (pbox.lo > 1e-9 or pbox.hi < -1e-9) return false,
                }
            }
            for (self.prods.items) |pr| {
                const xl = lo[pr.lhs];
                const xu = hi[pr.lhs];
                const yl = lo[pr.rhs];
                const yu = hi[pr.rhs];
                const p1 = xl * yl;
                const p2 = xl * yu;
                const p3 = xu * yl;
                const p4 = xu * yu;
                var fwd_lo = @min(@min(p1, p2), @min(p3, p4));
                const fwd_hi = @max(@max(p1, p2), @max(p3, p4));
                if (pr.lhs == pr.rhs and xl <= 0 and xu >= 0) fwd_lo = 0.0;
                if (fwd_lo > lo[pr.prod] + 1e-12) {
                    lo[pr.prod] = fwd_lo;
                    changed = true;
                }
                if (fwd_hi + 1e-12 < hi[pr.prod]) {
                    hi[pr.prod] = fwd_hi;
                    changed = true;
                }
                if (lo[pr.prod] > hi[pr.prod] + 1e-9) return false;

                if (pr.lhs == pr.rhs) {
                    if (hi[pr.prod] < -1e-9) return false;
                    const r_hi = @sqrt(@max(0.0, hi[pr.prod]));
                    if (-r_hi > lo[pr.lhs] + 1e-12) {
                        lo[pr.lhs] = -r_hi;
                        changed = true;
                    }
                    if (r_hi + 1e-12 < hi[pr.lhs]) {
                        hi[pr.lhs] = r_hi;
                        changed = true;
                    }
                    if (lo[pr.prod] > 0.0) {
                        const r_lo = @sqrt(lo[pr.prod]);
                        if (lo[pr.lhs] > -r_lo + 1e-12 and r_lo > lo[pr.lhs] + 1e-12) {
                            lo[pr.lhs] = r_lo;
                            changed = true;
                        }
                        if (hi[pr.lhs] < r_lo - 1e-12 and -r_lo + 1e-12 < hi[pr.lhs]) {
                            hi[pr.lhs] = -r_lo;
                            changed = true;
                        }
                    }
                    if (lo[pr.lhs] > hi[pr.lhs] + 1e-9) return false;
                } else {
                    if (yl > 1e-12) {
                        const nlo = if (lo[pr.prod] >= 0) lo[pr.prod] / yu else lo[pr.prod] / yl;
                        const nhi = if (hi[pr.prod] >= 0) hi[pr.prod] / yl else hi[pr.prod] / yu;
                        if (nlo > lo[pr.lhs] + 1e-12) {
                            lo[pr.lhs] = nlo;
                            changed = true;
                        }
                        if (nhi + 1e-12 < hi[pr.lhs]) {
                            hi[pr.lhs] = nhi;
                            changed = true;
                        }
                        if (lo[pr.lhs] > hi[pr.lhs] + 1e-9) return false;
                    } else if (yu < -1e-12) {
                        // `y < 0` (`yl <= y <= yu < 0`): `prod / y` reverses sign & order!
                        const nlo = if (hi[pr.prod] >= 0) hi[pr.prod] / yu else hi[pr.prod] / yl;
                        const nhi = if (lo[pr.prod] >= 0) lo[pr.prod] / yl else lo[pr.prod] / yu;
                        if (nlo > lo[pr.lhs] + 1e-12) {
                            lo[pr.lhs] = nlo;
                            changed = true;
                        }
                        if (nhi + 1e-12 < hi[pr.lhs]) {
                            hi[pr.lhs] = nhi;
                            changed = true;
                        }
                        if (lo[pr.lhs] > hi[pr.lhs] + 1e-9) return false;
                    }
                    if (xl > 1e-12) {
                        const nlo = if (lo[pr.prod] >= 0) lo[pr.prod] / xu else lo[pr.prod] / xl;
                        const nhi = if (hi[pr.prod] >= 0) hi[pr.prod] / xl else hi[pr.prod] / xu;
                        if (nlo > lo[pr.rhs] + 1e-12) {
                            lo[pr.rhs] = nlo;
                            changed = true;
                        }
                        if (nhi + 1e-12 < hi[pr.rhs]) {
                            hi[pr.rhs] = nhi;
                            changed = true;
                        }
                        if (lo[pr.rhs] > hi[pr.rhs] + 1e-9) return false;
                    } else if (xu < -1e-12) {
                        const nlo = if (hi[pr.prod] >= 0) hi[pr.prod] / xu else hi[pr.prod] / xl;
                        const nhi = if (lo[pr.prod] >= 0) hi[pr.prod] / xl else lo[pr.prod] / xu;
                        if (nlo > lo[pr.rhs] + 1e-12) {
                            lo[pr.rhs] = nlo;
                            changed = true;
                        }
                        if (nhi + 1e-12 < hi[pr.rhs]) {
                            hi[pr.rhs] = nhi;
                            changed = true;
                        }
                        if (lo[pr.rhs] > hi[pr.rhs] + 1e-9) return false;
                    }
                }
            }
            if (!changed) break;
        }
        return true;
    }

    fn syncProducts(self: *const NraSolver, pt: []f64) void {
        for (self.prods.items) |pr| {
            pt[pr.prod] = pt[pr.lhs] * pt[pr.rhs];
        }
    }

    fn isPointFeasible(self: *const NraSolver, pt: []const f64) bool {
        for (self.vars.items, 0..) |b, i| {
            if (pt[i] < b.lo - self.eps or pt[i] > b.hi + self.eps) return false;
        }
        for (self.ineqs.items) |iq| {
            var s: f64 = 0.0;
            for (iq.terms) |t| s += t.coeff * pt[t.var_id];
            if (s > iq.rhs + self.eps) return false;
        }
        for (self.polys.items) |pa| {
            const pv = SturmCad.eval(pa.coeffs, pt[pa.var_id]);
            switch (pa.sign) {
                .le_zero => if (pv > self.eps) return false,
                .lt_zero => if (pv >= -self.eps * 0.01) return false,
                .eq_zero => if (@abs(pv) > self.eps) return false,
            }
        }
        for (self.prods.items) |pr| {
            if (@abs(pt[pr.prod] - pt[pr.lhs] * pt[pr.rhs]) > self.eps) return false;
        }
        return true;
    }

    /// Damped coordinate/Gauss-Seidel Newton polisher for smooth equality/active-boundary manifolds!
    fn polishCandidate(self: *const NraSolver, pt: []f64, lo: []const f64, hi: []const f64) void {
        self.syncProducts(pt);
        if (self.isPointFeasible(pt)) return;
        const h = 1e-7;
        for (0..6) |_| {
            for (0..pt.len) |v| {
                if (self.isProdVar(@intCast(v)) or hi[v] - lo[v] < 1e-13) continue;
                const base_viol = self.maxViolation(pt);
                if (base_viol <= self.eps * 0.5) return;
                const orig = pt[v];
                const step = @min(h, 0.25 * (hi[v] - lo[v]));
                if (step <= 0.0) continue;
                pt[v] = @min(hi[v], orig + step);
                self.syncProducts(pt);
                const vp = self.maxViolation(pt);
                pt[v] = @max(lo[v], orig - step);
                self.syncProducts(pt);
                const vm = self.maxViolation(pt);
                const grad = (vp - vm) / (@min(hi[v], orig + step) - @max(lo[v], orig - step));
                pt[v] = orig;
                if (@abs(grad) > 1e-10) {
                    const cand = std.math.clamp(orig - 0.7 * (base_viol / grad), lo[v], hi[v]);
                    pt[v] = cand;
                    self.syncProducts(pt);
                    if (self.maxViolation(pt) >= base_viol) {
                        pt[v] = orig;
                        self.syncProducts(pt);
                    }
                } else {
                    self.syncProducts(pt);
                }
            }
        }
    }

    fn maxViolation(self: *const NraSolver, pt: []const f64) f64 {
        var mv: f64 = 0.0;
        for (self.ineqs.items) |iq| {
            var s: f64 = 0.0;
            for (iq.terms) |t| s += t.coeff * pt[t.var_id];
            if (s - iq.rhs > mv) mv = s - iq.rhs;
        }
        for (self.polys.items) |pa| {
            const pv = SturmCad.eval(pa.coeffs, pt[pa.var_id]);
            switch (pa.sign) {
                .le_zero => if (pv > mv) {
                    mv = pv;
                },
                .lt_zero => if (pv + self.eps > mv) {
                    mv = pv + self.eps;
                },
                .eq_zero => if (@abs(pv) > mv) {
                    mv = @abs(pv);
                },
            }
        }
        return mv;
    }

    /// Solves using only interval contractors + 1D Sturm-CAD + interval Branch-and-Bound
    /// (Phase 7 baseline preserved for head-to-head benchmarking & high-arity fallback).
    pub fn solveIntervalOnly(self: *const NraSolver) Allocator.Error!Result {
        const n = self.vars.items.len;
        if (n == 0) return .{ .sat = try self.allocator.alloc(f64, 0) };
        const lo = try self.allocator.alloc(f64, n);
        defer self.allocator.free(lo);
        const hi = try self.allocator.alloc(f64, n);
        defer self.allocator.free(hi);
        for (self.vars.items, 0..) |b, i| {
            lo[i] = b.lo;
            hi[i] = b.hi;
        }
        if (!self.tighten(lo, hi)) return .unsat;

        var primary_count: usize = 0;
        var primary_v: usize = 0;
        for (0..n) |i| {
            if (!self.isProdVar(@intCast(i))) {
                primary_count += 1;
                primary_v = i;
            }
        }
        if (primary_count == 1 and self.polys.items.len > 0) {
            var p_slices = try self.allocator.alloc([]const f64, self.polys.items.len);
            defer self.allocator.free(p_slices);
            for (self.polys.items, 0..) |pa, k| p_slices[k] = pa.coeffs;
            const samples = try SturmCad.cadSamplePoints(self.allocator, p_slices, lo[primary_v], hi[primary_v]);
            defer self.allocator.free(samples);
            for (samples) |sx| {
                const cand = try self.allocator.alloc(f64, n);
                cand[primary_v] = sx;
                self.syncProducts(cand);
                if (self.isPointFeasible(cand)) return .{ .sat = cand };
                self.allocator.free(cand);
            }
            if (self.ineqs.items.len == 0) return .unsat;
        }

        var nodes: u32 = 0;
        var out_pt: ?[]f64 = null;
        errdefer if (out_pt) |p| self.allocator.free(p);

        const st = try self.search(lo, hi, &nodes, &out_pt);
        return switch (st) {
            .found => .{ .sat = out_pt.? },
            .pruned => .unsat,
            .limit => .unknown,
        };
    }

    /// Attempts exact multivariate `NLSAT` CAD solving when primary variables `<= nlsat.max_vars`
    /// and product definitions `prod = lhs * rhs` form an acyclic polynomial DAG.
    fn trySolveViaNlsat(self: *const NraSolver, lo: []const f64, hi: []const f64) Allocator.Error!?Result {
        const n = self.vars.items.len;
        var primary_to_cad = try self.allocator.alloc(u8, n);
        defer self.allocator.free(primary_to_cad);
        @memset(primary_to_cad, 0xff);

        var num_cad_vars: u8 = 0;
        for (0..n) |i| {
            if (!self.isProdVar(@intCast(i))) {
                if (num_cad_vars >= nlsat_mod.max_vars) return null;
                primary_to_cad[i] = num_cad_vars;
                num_cad_vars += 1;
            }
        }
        if (num_cad_vars == 0) return null;

        // Verify acyclic topological order on `prods` (`lhs < prod` and `rhs < prod`):
        for (self.prods.items) |pr| {
            if (pr.lhs >= pr.prod or pr.rhs >= pr.prod) return null;
        }

        var var_polys = try self.allocator.alloc(nlsat_mod.MultiPoly, n);
        var built_vp: usize = 0;
        defer {
            for (var_polys[0..built_vp]) |*mp| mp.deinit(self.allocator);
            self.allocator.free(var_polys);
        }
        for (0..n) |i| {
            if (primary_to_cad[i] != 0xff) {
                var_polys[i] = try nlsat_mod.MultiPoly.variable(self.allocator, primary_to_cad[i]);
            } else {
                var found_pr: ?BilinearEq = null;
                for (self.prods.items) |pr| {
                    if (pr.prod == i) {
                        found_pr = pr;
                        break;
                    }
                }
                const pr = found_pr orelse return null;
                var_polys[i] = try nlsat_mod.MultiPoly.mul(self.allocator, var_polys[pr.lhs], var_polys[pr.rhs]);
            }
            built_vp = i + 1;
        }

        var cad = nlsat_mod.NlsatSolver.init(self.allocator);
        defer cad.deinit();
        cad.num_vars = num_cad_vars;

        // Encode finite non-default variable box bounds `[lo, hi]` on primary variables:
        for (0..n) |i| {
            if (primary_to_cad[i] == 0xff) continue;
            if (lo[i] > -9.9e4) {
                var c_lo = try nlsat_mod.MultiPoly.constant(self.allocator, lo[i]);
                defer c_lo.deinit(self.allocator);
                var diff_lo = try nlsat_mod.MultiPoly.sub(self.allocator, c_lo, var_polys[i]); // lo - x <= 0
                defer diff_lo.deinit(self.allocator);
                try cad.assertPoly(diff_lo, .le);
            }
            if (hi[i] < 9.9e4) {
                var c_hi = try nlsat_mod.MultiPoly.constant(self.allocator, hi[i]);
                defer c_hi.deinit(self.allocator);
                var diff_hi = try nlsat_mod.MultiPoly.sub(self.allocator, var_polys[i], c_hi); // x - hi <= 0
                defer diff_hi.deinit(self.allocator);
                try cad.assertPoly(diff_hi, .le);
            }
        }

        // Convert `ineqs` (coalescing opposite `addEq` pairs into `.eq`!):
        const used_iq = try self.allocator.alloc(bool, self.ineqs.items.len);
        defer self.allocator.free(used_iq);
        @memset(used_iq, false);

        for (self.ineqs.items, 0..) |iq, idx| {
            if (used_iq[idx]) continue;
            var acc = try nlsat_mod.MultiPoly.constant(self.allocator, -iq.rhs);
            defer acc.deinit(self.allocator);
            for (iq.terms) |t| {
                var scaled = try var_polys[t.var_id].scale(self.allocator, t.coeff);
                defer scaled.deinit(self.allocator);
                const next = try nlsat_mod.MultiPoly.add(self.allocator, acc, scaled);
                acc.deinit(self.allocator);
                acc = next;
            }

            // Check if `idx + 1` is the exact negation (`addEq` pair):
            var is_eq_pair = false;
            if (idx + 1 < self.ineqs.items.len and !used_iq[idx + 1]) {
                const iq2 = self.ineqs.items[idx + 1];
                if (iq2.terms.len == iq.terms.len and @abs(iq2.rhs + iq.rhs) <= 1e-12) {
                    var all_neg = true;
                    for (iq.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or @abs(t1.coeff + t2.coeff) > 1e-12) {
                            all_neg = false;
                            break;
                        }
                    }
                    if (all_neg) {
                        is_eq_pair = true;
                        used_iq[idx + 1] = true;
                    }
                }
            }
            try cad.assertPoly(acc, if (is_eq_pair) .eq else .le);
        }

        // Convert univariate `PolyAtom`s:
        for (self.polys.items) |pa| {
            var p_acc = nlsat_mod.MultiPoly.zero();
            defer p_acc.deinit(self.allocator);
            for (pa.coeffs, 0..) |cf, deg| {
                if (@abs(cf) <= 1e-15) continue;
                var pw = try nlsat_mod.MultiPoly.pow(self.allocator, var_polys[pa.var_id], @intCast(deg));
                defer pw.deinit(self.allocator);
                var sc = try pw.scale(self.allocator, cf);
                defer sc.deinit(self.allocator);
                const next = try nlsat_mod.MultiPoly.add(self.allocator, p_acc, sc);
                p_acc.deinit(self.allocator);
                p_acc = next;
            }
            const sk: nlsat_mod.SignKind = switch (pa.sign) {
                .le_zero => .le,
                .lt_zero => .lt,
                .eq_zero => .eq,
            };
            try cad.assertPoly(p_acc, sk);
        }

        var cres = try cad.solve();
        defer cres.deinit(self.allocator);
        switch (cres) {
            .unsat => return .unsat,
            .unknown => return null,
            .sat => |cad_pt| {
                const full = try self.allocator.alloc(f64, n);
                errdefer self.allocator.free(full);
                for (0..n) |i| {
                    if (primary_to_cad[i] != 0xff) {
                        full[i] = cad_pt[primary_to_cad[i]];
                    } else {
                        full[i] = 0.0;
                    }
                }
                self.syncProducts(full);
                // Verify all box bounds (`lo <= full <= hi` within tolerance):
                for (0..n) |i| {
                    if (full[i] < lo[i] - self.eps or full[i] > hi[i] + self.eps) {
                        self.allocator.free(full);
                        return null;
                    }
                }
                return .{ .sat = full };
            },
        }
    }

    pub fn solve(self: *const NraSolver) Allocator.Error!Result {
        const n = self.vars.items.len;
        if (n == 0) return .{ .sat = try self.allocator.alloc(f64, 0) };
        const lo = try self.allocator.alloc(f64, n);
        defer self.allocator.free(lo);
        const hi = try self.allocator.alloc(f64, n);
        defer self.allocator.free(hi);
        for (self.vars.items, 0..) |b, i| {
            lo[i] = b.lo;
            hi[i] = b.hi;
        }
        if (!self.tighten(lo, hi)) return .unsat;

        // Exact 1D Sturm-CAD decision fast path when there is <= 1 primary variable with `polys`!
        var primary_count: usize = 0;
        var primary_v: usize = 0;
        for (0..n) |i| {
            if (!self.isProdVar(@intCast(i))) {
                primary_count += 1;
                primary_v = i;
            }
        }
        if (primary_count == 1 and self.polys.items.len > 0) {
            var p_slices = try self.allocator.alloc([]const f64, self.polys.items.len);
            defer self.allocator.free(p_slices);
            for (self.polys.items, 0..) |pa, k| p_slices[k] = pa.coeffs;
            const samples = try SturmCad.cadSamplePoints(self.allocator, p_slices, lo[primary_v], hi[primary_v]);
            defer self.allocator.free(samples);
            for (samples) |sx| {
                const cand = try self.allocator.alloc(f64, n);
                cand[primary_v] = sx;
                self.syncProducts(cand);
                if (self.isPointFeasible(cand)) return .{ .sat = cand };
                self.allocator.free(cand);
            }
            if (self.ineqs.items.len == 0) return .unsat;
        }

        // Phase 8 Multivariate `NLSAT` Cylindrical Algebraic Decomposition fast engine!
        if (self.prods.items.len > 0 or self.polys.items.len > 0) {
            if (try self.trySolveViaNlsat(lo, hi)) |nl_res| {
                return nl_res;
            }
        }

        var nodes: u32 = 0;
        var out_pt: ?[]f64 = null;
        errdefer if (out_pt) |p| self.allocator.free(p);

        const st = try self.search(lo, hi, &nodes, &out_pt);
        return switch (st) {
            .found => .{ .sat = out_pt.? },
            .pruned => .unsat,
            .limit => .unknown,
        };
    }

    const NraStatus = enum { found, pruned, limit };

    fn search(self: *const NraSolver, lo_in: []const f64, hi_in: []const f64, nodes: *u32, out_pt: *?[]f64) Allocator.Error!NraStatus {
        if (nodes.* >= self.max_nodes) return .limit;
        nodes.* += 1;

        const n = self.vars.items.len;
        const lo = try self.allocator.dupe(f64, lo_in);
        defer self.allocator.free(lo);
        const hi = try self.allocator.dupe(f64, hi_in);
        defer self.allocator.free(hi);

        if (!self.tighten(lo, hi)) return .pruned;

        // Test midpoint + Newton-polished candidate!
        var mid_owned: ?[]f64 = try self.allocator.alloc(f64, n);
        errdefer if (mid_owned) |m| self.allocator.free(m);
        const mid = mid_owned.?;
        for (0..n) |i| mid[i] = 0.5 * (lo[i] + hi[i]);
        self.polishCandidate(mid, lo, hi);
        if (self.isPointFeasible(mid)) {
            mid_owned = null;
            out_pt.* = mid;
            return .found;
        }
        mid_owned = null;
        self.allocator.free(mid);

        // Pick widest primary (non-product) variable first!
        var best_v: usize = 0;
        var best_span: f64 = -1.0;
        for (0..n) |i| {
            if (self.isProdVar(@intCast(i))) continue;
            const sp = hi[i] - lo[i];
            if (sp > best_span) {
                best_span = sp;
                best_v = i;
            }
        }
        if (best_span <= 0.0) {
            for (0..n) |i| {
                const sp = hi[i] - lo[i];
                if (sp > best_span) {
                    best_span = sp;
                    best_v = i;
                }
            }
        }
        if (best_span <= self.eps * 0.1) return .pruned;

        const split = 0.5 * (lo[best_v] + hi[best_v]);
        const saved_lo = lo[best_v];
        const saved_hi = hi[best_v];

        hi[best_v] = split;
        const r1 = try self.search(lo, hi, nodes, out_pt);
        hi[best_v] = saved_hi;
        if (r1 != .pruned) return r1;

        lo[best_v] = split;
        const r2 = try self.search(lo, hi, nodes, out_pt);
        lo[best_v] = saved_lo;
        return r2;
    }
};
