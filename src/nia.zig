const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const lia_mod = @import("lia.zig");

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

/// Continuous Nonlinear Real Arithmetic (`QF_NRA`) Interval + McCormick Spatial Branch-and-Bound Solver!
/// Supports bounded continuous `f64` domains, linear inequalities, and bilinear/quadratic equations
/// `w == x * y` up to configurable tolerance `eps`.
pub const NraSolver = struct {
    pub const Term = struct { var_id: VarId, coeff: f64 };
    pub const Ineq = struct { terms: []Term, rhs: f64 };
    pub const Box = struct { lo: f64, hi: f64 };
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
    eps: f64 = 1e-5,
    max_nodes: u32 = 4096,

    pub fn init(allocator: Allocator) NraSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *NraSolver) void {
        for (self.ineqs.items) |iq| self.allocator.free(iq.terms);
        self.ineqs.deinit(self.allocator);
        self.prods.deinit(self.allocator);
        self.vars.deinit(self.allocator);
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

    fn tighten(self: *const NraSolver, lo: []f64, hi: []f64) bool {
        var iter: u32 = 0;
        while (iter < 24) : (iter += 1) {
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
                    const r = @sqrt(@max(0.0, hi[pr.prod]));
                    if (-r > lo[pr.lhs] + 1e-12) {
                        lo[pr.lhs] = -r;
                        changed = true;
                    }
                    if (r + 1e-12 < hi[pr.lhs]) {
                        hi[pr.lhs] = r;
                        changed = true;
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
                    }
                }
            }
            if (!changed) break;
        }
        return true;
    }

    fn isPointFeasible(self: *const NraSolver, pt: []const f64) bool {
        for (self.ineqs.items) |iq| {
            var s: f64 = 0.0;
            for (iq.terms) |t| s += t.coeff * pt[t.var_id];
            if (s > iq.rhs + self.eps) return false;
        }
        for (self.prods.items) |pr| {
            if (@abs(pt[pr.prod] - pt[pr.lhs] * pt[pr.rhs]) > self.eps) return false;
        }
        return true;
    }

    pub fn solve(self: *const NraSolver) Allocator.Error!Result {
        const n = self.vars.items.len;
        const lo = try self.allocator.alloc(f64, n);
        defer self.allocator.free(lo);
        const hi = try self.allocator.alloc(f64, n);
        defer self.allocator.free(hi);
        for (self.vars.items, 0..) |b, i| {
            lo[i] = b.lo;
            hi[i] = b.hi;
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

        // Test midpoint feasibility!
        var mid_owned: ?[]f64 = try self.allocator.alloc(f64, n);
        errdefer if (mid_owned) |m| self.allocator.free(m);
        const mid = mid_owned.?;
        for (0..n) |i| mid[i] = 0.5 * (lo[i] + hi[i]);
        // Evaluate product midpoints directly from factors to check exact satisfiability.
        for (self.prods.items) |pr| {
            const p = mid[pr.lhs] * mid[pr.rhs];
            if (p >= lo[pr.prod] - self.eps and p <= hi[pr.prod] + self.eps) mid[pr.prod] = p;
        }
        if (self.isPointFeasible(mid)) {
            mid_owned = null;
            out_pt.* = mid;
            return .found;
        }
        mid_owned = null;
        self.allocator.free(mid);

        // Pick widest non-product (or widest overall) variable to bisect.
        var best_v: usize = 0;
        var best_span: f64 = -1.0;
        for (0..n) |i| {
            const sp = hi[i] - lo[i];
            if (sp > best_span) {
                best_span = sp;
                best_v = i;
            }
        }
        if (best_span <= self.eps * 0.25) return .pruned;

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
