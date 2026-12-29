const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const proof = @import("proof.zig");

pub const Term = proof.Term;
pub const LinearConstraint = proof.LinearConstraint;
pub const DivConstraint = proof.DivConstraint;
pub const ProofCertificate = proof.ProofCertificate;
pub const PresburgerNode = proof.PresburgerNode;
pub const CuttingPlaneStep = proof.CuttingPlaneStep;
pub const FarkasWeight = proof.FarkasWeight;

pub const Error = Allocator.Error || error{
    Overflow,
    InvalidConstraint,
    ResourceLimit,
    UnsupportedExpr,
};

/// Exact rational number `num / den` (`den > 0`, reduced by GCD).
/// Uses `i256` intermediates before reduction to avoid spurious `i128` overflows.
pub const Rat = struct {
    num: i128,
    den: i128,

    pub const zero: Rat = .{ .num = 0, .den = 1 };
    pub const one: Rat = .{ .num = 1, .den = 1 };

    pub fn fromInt(v: i128) Rat {
        return .{ .num = v, .den = 1 };
    }

    pub fn make(n_in: i256, d_in: i256) error{Overflow}!Rat {
        if (d_in == 0) return error.Overflow;
        var n = n_in;
        var d = d_in;
        if (d < 0) {
            n = -n;
            d = -d;
        }
        if (n == 0) return zero;
        const an: u256 = if (n < 0) @intCast(-n) else @intCast(n);
        const ad: u256 = @intCast(d);
        const g = gcdU256(an, ad);
        const rn = @divExact(n, @as(i256, @intCast(g)));
        const rd = @divExact(d, @as(i256, @intCast(g)));
        if (rn < std.math.minInt(i128) or rn > std.math.maxInt(i128) or rd > std.math.maxInt(i128)) {
            return error.Overflow;
        }
        return .{ .num = @intCast(rn), .den = @intCast(rd) };
    }

    pub fn isZero(self: Rat) bool {
        return self.num == 0;
    }

    pub fn isInt(self: Rat) bool {
        return self.den == 1;
    }

    pub fn neg(self: Rat) error{Overflow}!Rat {
        if (self.num == std.math.minInt(i128)) return error.Overflow;
        return .{ .num = -self.num, .den = self.den };
    }

    pub fn add(a: Rat, b: Rat) error{Overflow}!Rat {
        if (a.num == 0) return b;
        if (b.num == 0) return a;
        const n: i256 = @as(i256, a.num) * @as(i256, b.den) + @as(i256, b.num) * @as(i256, a.den);
        const d: i256 = @as(i256, a.den) * @as(i256, b.den);
        return make(n, d);
    }

    pub fn sub(a: Rat, b: Rat) error{Overflow}!Rat {
        if (b.num == 0) return a;
        const n: i256 = @as(i256, a.num) * @as(i256, b.den) - @as(i256, b.num) * @as(i256, a.den);
        const d: i256 = @as(i256, a.den) * @as(i256, b.den);
        return make(n, d);
    }

    pub fn mul(a: Rat, b: Rat) error{Overflow}!Rat {
        if (a.num == 0 or b.num == 0) return zero;
        const n: i256 = @as(i256, a.num) * @as(i256, b.num);
        const d: i256 = @as(i256, a.den) * @as(i256, b.den);
        return make(n, d);
    }

    pub fn div(a: Rat, b: Rat) error{Overflow}!Rat {
        if (b.num == 0) return error.Overflow;
        if (a.num == 0) return zero;
        const n: i256 = @as(i256, a.num) * @as(i256, b.den);
        const d: i256 = @as(i256, a.den) * @as(i256, b.num);
        return make(n, d);
    }

    pub fn cmp(a: Rat, b: Rat) std.math.Order {
        const lhs: i256 = @as(i256, a.num) * @as(i256, b.den);
        const rhs: i256 = @as(i256, b.num) * @as(i256, a.den);
        return std.math.order(lhs, rhs);
    }

    pub fn cmpInt(a: Rat, b: i128) std.math.Order {
        const lhs: i256 = a.num;
        const rhs: i256 = @as(i256, b) * @as(i256, a.den);
        return std.math.order(lhs, rhs);
    }

    pub fn floorInt(self: Rat) i128 {
        return expr.floorDiv(self.num, self.den).?;
    }

    pub fn fracPart(self: Rat) error{Overflow}!Rat {
        const fl = self.floorInt();
        return self.sub(fromInt(fl));
    }
};

fn gcdU256(a_in: u256, b_in: u256) u256 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn lcmU256(a: u256, b: u256) error{Overflow}!u256 {
    if (a == 0 or b == 0) return 0;
    const g = gcdU256(a, b);
    const prod = @mulWithOverflow(a / g, b);
    if (prod[1] != 0) return error.Overflow;
    return prod[0];
}

/// Satisfying integer assignment for variables appearing in an `LiaSolver`.
pub const Model = struct {
    allocator: Allocator,
    values: std.AutoHashMapUnmanaged(u32, i128) = .empty,

    pub fn deinit(self: *Model) void {
        self.values.deinit(self.allocator);
    }

    pub fn get(self: *const Model, var_id: u32) i128 {
        return self.values.get(var_id) orelse 0;
    }
};

pub const Result = union(enum) {
    sat: Model,
    unsat: ProofCertificate,

    pub fn deinit(self: *Result, allocator: Allocator) void {
        switch (self.*) {
            .sat => |*m| m.deinit(),
            .unsat => |*p| p.deinit(allocator),
        }
    }
};

const OwnedLinear = struct {
    terms: []Term,
    rhs: i128,
};

const OwnedDiv = struct {
    terms: []Term,
    constant: i128,
    divisor: i128,
};

pub const ProblemSnapshot = struct {
    allocator: Allocator,
    inequalities: []LinearConstraint,
    divisibilities: []DivConstraint,
    aux_var_base: u32,

    pub fn asProblem(self: *const ProblemSnapshot) proof.Problem {
        return .{
            .inequalities = self.inequalities,
            .divisibilities = self.divisibilities,
            .aux_var_base = self.aux_var_base,
        };
    }

    pub fn deinit(self: *ProblemSnapshot) void {
        self.allocator.free(self.inequalities);
        self.allocator.free(self.divisibilities);
    }
};

const BoundInfo = struct {
    val: i128,
    constraint_idx: u32,
};

const VarPos = struct {
    is_basic: bool,
    idx: u32, // row index if basic, col index if non-basic
};

const BoundUndo = struct {
    var_idx: u32,
    is_upper: bool,
    prev: ?BoundInfo,
};

/// Exact Rational Dutertre-de Moura Simplex Tableau.
/// Maintains `basic[r] = sum_c coeffs[r][c] * nonbasic[c]` and tracks active
/// bound constraint indices so UNSAT rows emit exact Farkas witnesses directly.
const SimplexTableau = struct {
    allocator: Allocator,
    num_orig_vars: u32,
    num_basic: u32,
    num_nonbasic: u32,
    total_vars: u32,

    basic: std.ArrayList(u32) = .empty,
    nonbasic: std.ArrayList(u32) = .empty,
    pos: std.ArrayList(VarPos) = .empty,
    vals: std.ArrayList(Rat) = .empty,
    lo: std.ArrayList(?BoundInfo) = .empty,
    hi: std.ArrayList(?BoundInfo) = .empty,
    // Flat dense matrix `num_basic x num_nonbasic`.
    coeffs: std.ArrayList(Rat) = .empty,
    undo: std.ArrayList(BoundUndo) = .empty,

    fn init(allocator: Allocator, num_orig_vars: u32) Error!SimplexTableau {
        var tab: SimplexTableau = .{
            .allocator = allocator,
            .num_orig_vars = num_orig_vars,
            .num_basic = 0,
            .num_nonbasic = num_orig_vars,
            .total_vars = num_orig_vars,
        };
        errdefer tab.deinit();

        try tab.nonbasic.ensureTotalCapacity(allocator, num_orig_vars);
        try tab.pos.ensureTotalCapacity(allocator, num_orig_vars);
        try tab.vals.ensureTotalCapacity(allocator, num_orig_vars);
        try tab.lo.ensureTotalCapacity(allocator, num_orig_vars);
        try tab.hi.ensureTotalCapacity(allocator, num_orig_vars);

        var idx: u32 = 0;
        while (idx < num_orig_vars) : (idx += 1) {
            tab.nonbasic.appendAssumeCapacity(idx);
            tab.pos.appendAssumeCapacity(.{ .is_basic = false, .idx = idx });
            tab.vals.appendAssumeCapacity(Rat.zero);
            tab.lo.appendAssumeCapacity(null);
            tab.hi.appendAssumeCapacity(null);
        }
        return tab;
    }

    fn deinit(self: *SimplexTableau) void {
        self.basic.deinit(self.allocator);
        self.nonbasic.deinit(self.allocator);
        self.pos.deinit(self.allocator);
        self.vals.deinit(self.allocator);
        self.lo.deinit(self.allocator);
        self.hi.deinit(self.allocator);
        self.coeffs.deinit(self.allocator);
        self.undo.deinit(self.allocator);
    }

    fn clone(self: *const SimplexTableau) Error!SimplexTableau {
        var copy: SimplexTableau = .{
            .allocator = self.allocator,
            .num_orig_vars = self.num_orig_vars,
            .num_basic = self.num_basic,
            .num_nonbasic = self.num_nonbasic,
            .total_vars = self.total_vars,
        };
        errdefer copy.deinit();
        try copy.basic.appendSlice(self.allocator, self.basic.items);
        try copy.nonbasic.appendSlice(self.allocator, self.nonbasic.items);
        try copy.pos.appendSlice(self.allocator, self.pos.items);
        try copy.vals.appendSlice(self.allocator, self.vals.items);
        try copy.lo.appendSlice(self.allocator, self.lo.items);
        try copy.hi.appendSlice(self.allocator, self.hi.items);
        try copy.coeffs.appendSlice(self.allocator, self.coeffs.items);
        return copy;
    }

    fn coeffAt(self: *const SimplexTableau, row: u32, col: u32) Rat {
        return self.coeffs.items[@as(usize, row) * @as(usize, self.num_nonbasic) + @as(usize, col)];
    }

    fn coeffPtr(self: *SimplexTableau, row: u32, col: u32) *Rat {
        return &self.coeffs.items[@as(usize, row) * @as(usize, self.num_nonbasic) + @as(usize, col)];
    }

    /// Adds a slack variable `s = sum(terms)` with upper bound `s <= rhs` (`constraint_idx`).
    /// Expresses `s` in terms of current non-basic variables even after pivots.
    fn addRow(self: *SimplexTableau, terms: []const Term, rhs: i128, constraint_idx: u32) Error!void {
        const slack_var = self.total_vars;
        const row_idx = self.num_basic;

        const old_coeffs_len = self.coeffs.items.len;
        const old_basic_len = self.basic.items.len;
        const old_pos_len = self.pos.items.len;
        const old_vals_len = self.vals.items.len;
        const old_lo_len = self.lo.items.len;
        const old_hi_len = self.hi.items.len;
        errdefer {
            self.coeffs.shrinkRetainingCapacity(old_coeffs_len);
            self.basic.shrinkRetainingCapacity(old_basic_len);
            self.pos.shrinkRetainingCapacity(old_pos_len);
            self.vals.shrinkRetainingCapacity(old_vals_len);
            self.lo.shrinkRetainingCapacity(old_lo_len);
            self.hi.shrinkRetainingCapacity(old_hi_len);
        }

        try self.coeffs.resize(self.allocator, old_coeffs_len + @as(usize, self.num_nonbasic));
        const new_row = self.coeffs.items[old_coeffs_len..];
        @memset(new_row, Rat.zero);

        for (terms) |t| {
            const c_rat = Rat.fromInt(t.coeff);
            const vp = self.pos.items[t.var_id];
            if (!vp.is_basic) {
                new_row[vp.idx] = try new_row[vp.idx].add(c_rat);
            } else {
                const src_row = vp.idx;
                var col: u32 = 0;
                while (col < self.num_nonbasic) : (col += 1) {
                    const entry = self.coeffAt(src_row, col);
                    if (!entry.isZero()) {
                        const prod = try c_rat.mul(entry);
                        new_row[col] = try new_row[col].add(prod);
                    }
                }
            }
        }

        var row_val = Rat.zero;
        var col: u32 = 0;
        while (col < self.num_nonbasic) : (col += 1) {
            if (!new_row[col].isZero()) {
                const term_val = try new_row[col].mul(self.vals.items[self.nonbasic.items[col]]);
                row_val = try row_val.add(term_val);
            }
        }

        try self.basic.append(self.allocator, slack_var);
        try self.pos.append(self.allocator, .{ .is_basic = true, .idx = row_idx });
        try self.vals.append(self.allocator, row_val);
        try self.lo.append(self.allocator, null);
        try self.hi.append(self.allocator, .{ .val = rhs, .constraint_idx = constraint_idx });

        self.num_basic += 1;
        self.total_vars += 1;
    }

    fn pushBound(self: *SimplexTableau, var_idx: u32, is_upper: bool, bound_val: i128, constraint_idx: u32) Error!?[]FarkasWeight {
        if (is_upper) {
            const prev = self.hi.items[var_idx];
            if (prev != null and prev.?.val <= bound_val) return null;
            if (self.lo.items[var_idx]) |lb| {
                if (bound_val < lb.val) {
                    const w = try self.allocator.alloc(FarkasWeight, 2);
                    w[0] = .{ .constraint_idx = lb.constraint_idx, .weight = 1 };
                    w[1] = .{ .constraint_idx = constraint_idx, .weight = 1 };
                    return w;
                }
            }
            try self.undo.append(self.allocator, .{ .var_idx = var_idx, .is_upper = true, .prev = prev });
            self.hi.items[var_idx] = .{ .val = bound_val, .constraint_idx = constraint_idx };
        } else {
            const prev = self.lo.items[var_idx];
            if (prev != null and prev.?.val >= bound_val) return null;
            if (self.hi.items[var_idx]) |ub| {
                if (bound_val > ub.val) {
                    const w = try self.allocator.alloc(FarkasWeight, 2);
                    w[0] = .{ .constraint_idx = constraint_idx, .weight = 1 };
                    w[1] = .{ .constraint_idx = ub.constraint_idx, .weight = 1 };
                    return w;
                }
            }
            try self.undo.append(self.allocator, .{ .var_idx = var_idx, .is_upper = false, .prev = prev });
            self.lo.items[var_idx] = .{ .val = bound_val, .constraint_idx = constraint_idx };
        }
        return null;
    }

    fn popBoundsTo(self: *SimplexTableau, mark: usize) void {
        while (self.undo.items.len > mark) {
            const entry = self.undo.pop().?;
            if (entry.is_upper) {
                self.hi.items[entry.var_idx] = entry.prev;
            } else {
                self.lo.items[entry.var_idx] = entry.prev;
            }
        }
    }

    fn updateNonBasic(self: *SimplexTableau, col: u32, new_val: Rat) Error!void {
        const nb_var = self.nonbasic.items[col];
        const delta = try new_val.sub(self.vals.items[nb_var]);
        if (delta.isZero()) return;
        self.vals.items[nb_var] = new_val;
        var row: u32 = 0;
        while (row < self.num_basic) : (row += 1) {
            const c = self.coeffAt(row, col);
            if (!c.isZero()) {
                const bv = self.basic.items[row];
                self.vals.items[bv] = try self.vals.items[bv].add(try c.mul(delta));
            }
        }
    }

    fn pivot(self: *SimplexTableau, row: u32, col: u32, new_basic_val: Rat) Error!void {
        const b_var = self.basic.items[row];
        const nb_var = self.nonbasic.items[col];
        const p = self.coeffAt(row, col);
        std.debug.assert(!p.isZero());

        const theta = try (try new_basic_val.sub(self.vals.items[b_var])).div(p);
        self.vals.items[b_var] = new_basic_val;
        self.vals.items[nb_var] = try self.vals.items[nb_var].add(theta);

        var other_row: u32 = 0;
        while (other_row < self.num_basic) : (other_row += 1) {
            if (other_row == row) continue;
            const c = self.coeffAt(other_row, col);
            if (!c.isZero()) {
                const obv = self.basic.items[other_row];
                self.vals.items[obv] = try self.vals.items[obv].add(try c.mul(theta));
            }
        }

        // Rewrite pivot row: nb_var = (1/p)*b_var + sum_{j != col} (-c[row][j]/p)*v_j
        const inv_p = try Rat.one.div(p);
        const neg_inv_p = try inv_p.neg();
        var j_col: u32 = 0;
        while (j_col < self.num_nonbasic) : (j_col += 1) {
            if (j_col == col) {
                self.coeffPtr(row, j_col).* = inv_p;
            } else {
                const cur = self.coeffAt(row, j_col);
                if (!cur.isZero()) {
                    self.coeffPtr(row, j_col).* = try cur.mul(neg_inv_p);
                }
            }
        }

        // Eliminate nb_var from all other rows.
        other_row = 0;
        while (other_row < self.num_basic) : (other_row += 1) {
            if (other_row == row) continue;
            const alpha = self.coeffAt(other_row, col);
            if (alpha.isZero()) continue;
            self.coeffPtr(other_row, col).* = try alpha.mul(inv_p);
            j_col = 0;
            while (j_col < self.num_nonbasic) : (j_col += 1) {
                if (j_col == col) continue;
                const prow = self.coeffAt(row, j_col);
                if (!prow.isZero()) {
                    const addend = try alpha.mul(prow);
                    self.coeffPtr(other_row, j_col).* = try self.coeffAt(other_row, j_col).add(addend);
                }
            }
        }

        self.basic.items[row] = nb_var;
        self.nonbasic.items[col] = b_var;
        self.pos.items[nb_var] = .{ .is_basic = true, .idx = row };
        self.pos.items[b_var] = .{ .is_basic = false, .idx = col };
    }

    const CheckResult = union(enum) {
        feasible,
        unsat: []FarkasWeight,
    };

    /// Runs exact rational Simplex using Bland's rule.
    /// Returns `.feasible` or an exact positive-integer Farkas certificate on `.unsat`.
    fn checkFeasible(self: *SimplexTableau, max_pivots: u32) Error!CheckResult {
        // Bring all non-basic variables within their bounds first.
        var col: u32 = 0;
        while (col < self.num_nonbasic) : (col += 1) {
            const nb = self.nonbasic.items[col];
            if (self.lo.items[nb]) |lb| {
                if (self.vals.items[nb].cmpInt(lb.val) == .lt) {
                    try self.updateNonBasic(col, Rat.fromInt(lb.val));
                }
            }
            if (self.hi.items[nb]) |ub| {
                if (self.vals.items[nb].cmpInt(ub.val) == .gt) {
                    try self.updateNonBasic(col, Rat.fromInt(ub.val));
                }
            }
        }

        var pivots: u32 = 0;
        while (pivots < max_pivots) : (pivots += 1) {
            // Bland's rule: pick violated basic variable with smallest variable ID.
            var best_row: ?u32 = null;
            var best_var: u32 = std.math.maxInt(u32);
            var violated_upper = false;

            var row: u32 = 0;
            while (row < self.num_basic) : (row += 1) {
                const bv = self.basic.items[row];
                if (bv >= best_var) continue;
                if (self.lo.items[bv]) |lb| {
                    if (self.vals.items[bv].cmpInt(lb.val) == .lt) {
                        best_row = row;
                        best_var = bv;
                        violated_upper = false;
                        continue;
                    }
                }
                if (self.hi.items[bv]) |ub| {
                    if (self.vals.items[bv].cmpInt(ub.val) == .gt) {
                        best_row = row;
                        best_var = bv;
                        violated_upper = true;
                    }
                }
            }

            const prow = best_row orelse return .feasible;
            const bv = self.basic.items[prow];

            // Find entering non-basic variable with smallest variable ID (Bland's rule).
            var enter_col: ?u32 = null;
            var enter_var: u32 = std.math.maxInt(u32);
            col = 0;
            while (col < self.num_nonbasic) : (col += 1) {
                const c = self.coeffAt(prow, col);
                if (c.isZero()) continue;
                const nb = self.nonbasic.items[col];
                if (nb >= enter_var) continue;
                const can_move = if (!violated_upper)
                    // Need to increase bv.
                    (c.num > 0 and (self.hi.items[nb] == null or self.vals.items[nb].cmpInt(self.hi.items[nb].?.val) == .lt)) or
                        (c.num < 0 and (self.lo.items[nb] == null or self.vals.items[nb].cmpInt(self.lo.items[nb].?.val) == .gt))
                else
                    // Need to decrease bv.
                    (c.num > 0 and (self.lo.items[nb] == null or self.vals.items[nb].cmpInt(self.lo.items[nb].?.val) == .gt)) or
                        (c.num < 0 and (self.hi.items[nb] == null or self.vals.items[nb].cmpInt(self.hi.items[nb].?.val) == .lt));
                if (can_move) {
                    enter_col = col;
                    enter_var = nb;
                }
            }

            if (enter_col) |ecol| {
                const target = if (violated_upper) self.hi.items[bv].?.val else self.lo.items[bv].?.val;
                try self.pivot(prow, ecol, Rat.fromInt(target));
            } else {
                const farkas = try self.extractFarkas(prow, violated_upper);
                return .{ .unsat = farkas };
            }
        }
        return error.ResourceLimit;
    }

    /// Reads an exact positive-integer Farkas certificate straight off a conflicting Simplex row.
    fn extractFarkas(self: *const SimplexTableau, row: u32, violated_upper: bool) Error![]FarkasWeight {
        const RatWeight = struct { idx: u32, w: Rat };
        var raw: std.ArrayList(RatWeight) = .empty;
        defer raw.deinit(self.allocator);

        const bv = self.basic.items[row];
        const bv_idx = if (violated_upper) self.hi.items[bv].?.constraint_idx else self.lo.items[bv].?.constraint_idx;
        try raw.append(self.allocator, .{ .idx = bv_idx, .w = Rat.one });

        var lcm_den: u256 = 1;
        var col: u32 = 0;
        while (col < self.num_nonbasic) : (col += 1) {
            const c = self.coeffAt(row, col);
            if (c.isZero()) continue;
            const nb = self.nonbasic.items[col];
            const c_idx = if (violated_upper)
                (if (c.num > 0) self.lo.items[nb].?.constraint_idx else self.hi.items[nb].?.constraint_idx)
            else
                (if (c.num > 0) self.hi.items[nb].?.constraint_idx else self.lo.items[nb].?.constraint_idx);
            const abs_c = if (c.num < 0) try c.neg() else c;
            try raw.append(self.allocator, .{ .idx = c_idx, .w = abs_c });
            lcm_den = try lcmU256(lcm_den, @intCast(abs_c.den));
        }

        return scaleRatWeights(self.allocator, raw.items, lcm_den);
    }

    const GomoryCut = struct {
        combine_weights: []FarkasWeight,
        divisor: i128,
        rounded_terms: []Term,
        rounded_rhs: i128,

        fn deinit(self: *const GomoryCut, allocator: Allocator) void {
            allocator.free(self.combine_weights);
            allocator.free(self.rounded_terms);
        }
    };

    /// Pivots unbounded (free) non-basic variables into the basis and snaps any interior
    /// bounded non-basic variables to an extreme LP vertex so non-basic columns are tight
    /// at integer bounds (`at_lo` or `at_hi`) for Gomory cut generation!
    fn snapToExtremeVertex(self: *SimplexTableau) Error!void {
        // Pass 1: Pivot free (`lo == null and hi == null`) non-basic variables into the basis
        // in exchange for bounded basic variables (`theta = 0`, preserving primal feasibility!).
        var col: u32 = 0;
        while (col < self.num_nonbasic) : (col += 1) {
            const nb = self.nonbasic.items[col];
            if (self.lo.items[nb] != null or self.hi.items[nb] != null) continue;
            var best_row: ?u32 = null;
            var r: u32 = 0;
            while (r < self.num_basic) : (r += 1) {
                const c = self.coeffAt(r, col);
                if (c.isZero()) continue;
                const bv = self.basic.items[r];
                if (self.lo.items[bv] != null or self.hi.items[bv] != null) {
                    best_row = r;
                    if (c.den == 1 and (c.num == 1 or c.num == -1)) break;
                }
            }
            if (best_row) |prow| {
                const bv = self.basic.items[prow];
                try self.pivot(prow, col, self.vals.items[bv]);
            }
        }

        // Pass 2: Push any bounded interior non-basic variable that participates with a fractional
        // coefficient in a fractional basic row until either it or a basic variable hits a bound!
        var guard: u32 = 0;
        const max_snaps: u32 = self.num_nonbasic * 2 + 4;
        col = 0;
        while (col < self.num_nonbasic and guard < max_snaps) {
            const nb = self.nonbasic.items[col];
            const lo_b = self.lo.items[nb];
            const hi_b = self.hi.items[nb];
            if (lo_b == null and hi_b == null) {
                col += 1;
                continue;
            }
            const cur_v = self.vals.items[nb];
            const at_hi = hi_b != null and cur_v.cmpInt(hi_b.?.val) == .eq;
            const at_lo = lo_b != null and cur_v.cmpInt(lo_b.?.val) == .eq;
            if (at_hi or at_lo) {
                col += 1;
                continue;
            }

            // Check if `col` has a fractional entry in any fractional basic row.
            var blocks_cut = false;
            for (0..self.num_basic) |r_usize| {
                const r: u32 = @intCast(r_usize);
                const bv = self.basic.items[r];
                if (!self.vals.items[bv].isInt() and !self.coeffAt(r, col).isInt()) {
                    blocks_cut = true;
                    break;
                }
            }
            if (!blocks_cut) {
                col += 1;
                continue;
            }

            const push_up = (hi_b != null);
            const own_target_i: i128 = if (push_up) hi_b.?.val else lo_b.?.val;
            var max_delta = if (push_up)
                try Rat.fromInt(own_target_i).sub(cur_v)
            else
                try cur_v.sub(Rat.fromInt(own_target_i));

            var lim_row: ?u32 = null;
            var lim_bound_val: i128 = 0;

            for (0..self.num_basic) |r_usize| {
                const r: u32 = @intCast(r_usize);
                const c = self.coeffAt(r, col);
                if (c.isZero()) continue;
                const bv = self.basic.items[r];
                const bval = self.vals.items[bv];
                const eff_sign_pos = if (push_up) (c.num > 0) else (c.num < 0);
                const abs_c = if (c.num < 0) try c.neg() else c;
                if (eff_sign_pos) {
                    if (self.hi.items[bv]) |ub| {
                        const slack = try Rat.fromInt(ub.val).sub(bval);
                        const step_cap = try slack.div(abs_c);
                        if (step_cap.cmp(max_delta) == .lt) {
                            max_delta = step_cap;
                            lim_row = r;
                            lim_bound_val = ub.val;
                        }
                    }
                } else {
                    if (self.lo.items[bv]) |lb| {
                        const slack = try bval.sub(Rat.fromInt(lb.val));
                        const step_cap = try slack.div(abs_c);
                        if (step_cap.cmp(max_delta) == .lt) {
                            max_delta = step_cap;
                            lim_row = r;
                            lim_bound_val = lb.val;
                        }
                    }
                }
            }

            guard += 1;
            if (lim_row) |prow| {
                try self.pivot(prow, col, Rat.fromInt(lim_bound_val));
                // Re-inspect `col` since a new variable just entered `nonbasic[col]`!
            } else {
                try self.updateNonBasic(col, Rat.fromInt(own_target_i));
                col += 1;
            }
        }
    }

    fn tryGomoryCutSign(
        self: *const SimplexTableau,
        row: u32,
        base_constraints: []const OwnedLinear,
        negate_row: bool,
    ) Error!?GomoryCut {
        const bv = self.basic.items[row];
        const bval_raw = self.vals.items[bv];
        if (bval_raw.isInt()) return null;
        const bval = if (negate_row) try bval_raw.neg() else bval_raw;

        const RatWeight = struct { idx: u32, w: Rat };
        var raw_f: std.ArrayList(RatWeight) = .empty;
        defer raw_f.deinit(self.allocator);

        var lcm_den: u256 = @intCast(bval.den);
        var col: u32 = 0;
        while (col < self.num_nonbasic) : (col += 1) {
            const c_raw = self.coeffAt(row, col);
            if (c_raw.isZero() or c_raw.isInt()) continue;
            const c = if (negate_row) try c_raw.neg() else c_raw;
            const nb = self.nonbasic.items[col];
            const at_hi = self.hi.items[nb] != null and self.vals.items[nb].cmpInt(self.hi.items[nb].?.val) == .eq;
            const at_lo = self.lo.items[nb] != null and self.vals.items[nb].cmpInt(self.lo.items[nb].?.val) == .eq;
            if (!at_hi and !at_lo) return null;

            const alpha = if (at_hi) c else try c.neg();
            const frac = try alpha.fracPart();
            if (!frac.isZero()) {
                const c_idx = if (at_hi) self.hi.items[nb].?.constraint_idx else self.lo.items[nb].?.constraint_idx;
                try raw_f.append(self.allocator, .{ .idx = c_idx, .w = frac });
                lcm_den = try lcmU256(lcm_den, @intCast(frac.den));
            }
        }
        if (raw_f.items.len == 0) return null;
        if (lcm_den <= 1 or lcm_den > 1_000_000_000_000) return null;
        const divisor: i128 = @intCast(lcm_den);

        var merged: std.AutoHashMapUnmanaged(u32, i128) = .empty;
        defer merged.deinit(self.allocator);
        for (raw_f.items) |rw| {
            const scaled256: u256 = (@as(u256, @intCast(rw.w.num)) * lcm_den) / @as(u256, @intCast(rw.w.den));
            if (scaled256 == 0 or scaled256 > @as(u256, @intCast(std.math.maxInt(i128)))) return null;
            const w_i128: i128 = @intCast(scaled256);
            const e = try merged.getOrPut(self.allocator, rw.idx);
            if (!e.found_existing) {
                e.value_ptr.* = w_i128;
            } else {
                e.value_ptr.* = expr.checkedAdd(e.value_ptr.*, w_i128) orelse return null;
            }
        }

        const combine_weights = try self.allocator.alloc(FarkasWeight, merged.count());
        var owns_weights = true;
        errdefer if (owns_weights) self.allocator.free(combine_weights);
        var w_idx: usize = 0;
        var mit = merged.iterator();
        while (mit.next()) |e| {
            combine_weights[w_idx] = .{ .constraint_idx = e.key_ptr.*, .weight = e.value_ptr.* };
            w_idx += 1;
        }
        std.mem.sort(FarkasWeight, combine_weights, {}, struct {
            fn lt(_: void, a: FarkasWeight, b: FarkasWeight) bool {
                return a.constraint_idx < b.constraint_idx;
            }
        }.lt);

        var term_acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
        defer term_acc.deinit(self.allocator);
        var rhs_sum: i128 = 0;
        for (combine_weights) |fw| {
            if (fw.constraint_idx >= base_constraints.len) {
                self.allocator.free(combine_weights);
                return null;
            }
            const c = base_constraints[fw.constraint_idx];
            const wr = expr.checkedMul(fw.weight, c.rhs) orelse {
                self.allocator.free(combine_weights);
                return null;
            };
            rhs_sum = expr.checkedAdd(rhs_sum, wr) orelse {
                self.allocator.free(combine_weights);
                return null;
            };
            for (c.terms) |t| {
                const wc = expr.checkedMul(fw.weight, t.coeff) orelse {
                    self.allocator.free(combine_weights);
                    return null;
                };
                const e = try term_acc.getOrPut(self.allocator, t.var_id);
                if (!e.found_existing) {
                    e.value_ptr.* = wc;
                } else {
                    e.value_ptr.* = expr.checkedAdd(e.value_ptr.*, wc) orelse {
                        self.allocator.free(combine_weights);
                        return null;
                    };
                }
            }
        }

        var nz: usize = 0;
        var tit = term_acc.iterator();
        while (tit.next()) |e| {
            if (e.value_ptr.* == 0) continue;
            if (@rem(e.value_ptr.*, divisor) != 0) {
                self.allocator.free(combine_weights);
                return null;
            }
            nz += 1;
        }
        if ((expr.floorMod(rhs_sum, divisor) orelse 0) == 0) {
            self.allocator.free(combine_weights);
            return null;
        }

        const rounded_rhs = expr.floorDiv(rhs_sum, divisor) orelse {
            self.allocator.free(combine_weights);
            return null;
        };
        const rounded_terms = try self.allocator.alloc(Term, nz);
        var t_idx: usize = 0;
        var tit2 = term_acc.iterator();
        while (tit2.next()) |e| {
            if (e.value_ptr.* != 0) {
                rounded_terms[t_idx] = .{
                    .var_id = e.key_ptr.*,
                    .coeff = @divExact(e.value_ptr.*, divisor),
                };
                t_idx += 1;
            }
        }
        std.mem.sort(Term, rounded_terms, {}, struct {
            fn lt(_: void, a: Term, b: Term) bool {
                return a.var_id < b.var_id;
            }
        }.lt);
        owns_weights = false;
        return .{
            .combine_weights = combine_weights,
            .divisor = divisor,
            .rounded_terms = rounded_terms,
            .rounded_rhs = rounded_rhs,
        };
    }

    /// Generates the stronger of the `+row` and `-row` Chvátal–Gomory fractional cuts
    /// (guaranteeing fractional violation >= 1/2!).
    fn tryGomoryCut(
        self: *const SimplexTableau,
        row: u32,
        base_constraints: []const OwnedLinear,
    ) Error!?GomoryCut {
        const pos_opt = try self.tryGomoryCutSign(row, base_constraints, false);
        errdefer if (pos_opt) |pc| pc.deinit(self.allocator);
        const neg_opt = try self.tryGomoryCutSign(row, base_constraints, true);
        if (pos_opt == null) return neg_opt;
        if (neg_opt == null) return pos_opt;
        const pc = pos_opt.?;
        const nc = neg_opt.?;
        const prefer_neg = (nc.rounded_terms.len == 0 and nc.rounded_rhs < 0) or
            (!(pc.rounded_terms.len == 0 and pc.rounded_rhs < 0) and
                (nc.rounded_terms.len < pc.rounded_terms.len or
                    (nc.rounded_terms.len == pc.rounded_terms.len and nc.divisor < pc.divisor)));
        if (prefer_neg) {
            pc.deinit(self.allocator);
            return nc;
        } else {
            nc.deinit(self.allocator);
            return pc;
        }
    }
};

fn scaleRatWeights(
    allocator: Allocator,
    raw: anytype,
    lcm_den: u256,
) Error![]FarkasWeight {
    var merged: std.AutoHashMapUnmanaged(u32, u256) = .empty;
    defer merged.deinit(allocator);

    for (raw) |rw| {
        const num_u: u256 = @intCast(rw.w.num);
        const den_u: u256 = @intCast(rw.w.den);
        const scaled = (num_u * lcm_den) / den_u;
        if (scaled == 0) continue;
        const e = try merged.getOrPut(allocator, rw.idx);
        if (!e.found_existing) {
            e.value_ptr.* = scaled;
        } else {
            const sum = @addWithOverflow(e.value_ptr.*, scaled);
            if (sum[1] != 0) return error.Overflow;
            e.value_ptr.* = sum[0];
        }
    }

    var g: u256 = 0;
    var it = merged.iterator();
    while (it.next()) |e| g = gcdU256(g, e.value_ptr.*);
    if (g == 0) g = 1;

    const out = try allocator.alloc(FarkasWeight, merged.count());
    errdefer allocator.free(out);
    var idx: usize = 0;
    var it2 = merged.iterator();
    while (it2.next()) |e| {
        const reduced = e.value_ptr.* / g;
        if (reduced == 0 or reduced > @as(u256, @intCast(std.math.maxInt(i128)))) {
            return error.Overflow;
        }
        out[idx] = .{ .constraint_idx = e.key_ptr.*, .weight = @intCast(reduced) };
        idx += 1;
    }
    std.mem.sort(FarkasWeight, out, {}, struct {
        fn lessThan(_: void, a: FarkasWeight, b: FarkasWeight) bool {
            return a.constraint_idx < b.constraint_idx;
        }
    }.lessThan);
    return out;
}

/// Presburger / Linear Integer Arithmetic Feasibility & Implication Solver.
/// Combines exact rational Simplex, Chvatal-Gomory / Gomory fractional cuts,
/// and Branch-and-Bound, emitting verifiable `ProofCertificate`s on UNSAT.
pub const LiaSolver = struct {
    allocator: Allocator,
    ineqs: std.ArrayList(OwnedLinear) = .empty,
    divs: std.ArrayList(OwnedDiv) = .empty,
    max_pivots: u32 = 8192,
    max_branch_nodes: u32 = 4096,
    enable_cutting_planes: bool = true,

    pub fn init(allocator: Allocator) LiaSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *LiaSolver) void {
        for (self.ineqs.items) |c| self.allocator.free(c.terms);
        self.ineqs.deinit(self.allocator);
        for (self.divs.items) |d| self.allocator.free(d.terms);
        self.divs.deinit(self.allocator);
    }

    pub fn reset(self: *LiaSolver) void {
        for (self.ineqs.items) |c| self.allocator.free(c.terms);
        self.ineqs.clearRetainingCapacity();
        for (self.divs.items) |d| self.allocator.free(d.terms);
        self.divs.clearRetainingCapacity();
    }

    /// Adds `sum(terms) <= rhs`.
    pub fn addLe(self: *LiaSolver, terms: []const Term, rhs: i128) Error!void {
        const canon = try canonicalizeTerms(self.allocator, terms, 1);
        errdefer self.allocator.free(canon);
        try self.ineqs.append(self.allocator, .{ .terms = canon, .rhs = rhs });
    }

    /// Adds `sum(terms) >= rhs` (encoded as `-sum(terms) <= -rhs`).
    pub fn addGe(self: *LiaSolver, terms: []const Term, rhs: i128) Error!void {
        const neg_rhs = expr.checkedSub(0, rhs) orelse return error.Overflow;
        const canon = try canonicalizeTerms(self.allocator, terms, -1);
        errdefer self.allocator.free(canon);
        try self.ineqs.append(self.allocator, .{ .terms = canon, .rhs = neg_rhs });
    }

    /// Adds `sum(terms) < rhs` (encoded over Z as `sum(terms) <= rhs - 1`).
    pub fn addLt(self: *LiaSolver, terms: []const Term, rhs: i128) Error!void {
        const tight_rhs = expr.checkedSub(rhs, 1) orelse return error.Overflow;
        try self.addLe(terms, tight_rhs);
    }

    /// Adds `sum(terms) > rhs` (encoded over Z as `-sum(terms) <= -rhs - 1`).
    pub fn addGt(self: *LiaSolver, terms: []const Term, rhs: i128) Error!void {
        const neg_rhs = expr.checkedSub(0, rhs) orelse return error.Overflow;
        const tight = expr.checkedSub(neg_rhs, 1) orelse return error.Overflow;
        const canon = try canonicalizeTerms(self.allocator, terms, -1);
        errdefer self.allocator.free(canon);
        try self.ineqs.append(self.allocator, .{ .terms = canon, .rhs = tight });
    }

    /// Adds `sum(terms) == rhs` as both `<= rhs` and `>= rhs`.
    pub fn addEq(self: *LiaSolver, terms: []const Term, rhs: i128) Error!void {
        try self.addLe(terms, rhs);
        errdefer {
            const last = self.ineqs.pop().?;
            self.allocator.free(last.terms);
        }
        try self.addGe(terms, rhs);
    }

    /// Adds `divisor | (sum(terms) + constant)` with `divisor > 0`.
    pub fn addDivisible(self: *LiaSolver, terms: []const Term, constant: i128, divisor: i128) Error!void {
        if (divisor <= 0) return error.InvalidConstraint;
        const canon = try canonicalizeTerms(self.allocator, terms, 1);
        errdefer self.allocator.free(canon);
        try self.divs.append(self.allocator, .{ .terms = canon, .constant = constant, .divisor = divisor });
    }

    /// Bridges boolean conjunctions and linear comparisons from `ExprArena` into `LiaSolver`.
    pub fn addExpr(self: *LiaSolver, arena: *const expr.ExprArena, id: expr.ExprId) Error!void {
        switch (arena.node(id)) {
            .bool_const => |b| {
                if (!b) try self.addLe(&.{}, -1);
            },
            .bool_and => |bin| {
                try self.addExpr(arena, bin.lhs);
                try self.addExpr(arena, bin.rhs);
            },
            .le => |bin| try self.addExprCompare(arena, bin.lhs, bin.rhs, .le),
            .lt => |bin| try self.addExprCompare(arena, bin.lhs, bin.rhs, .lt),
            .ge => |bin| try self.addExprCompare(arena, bin.rhs, bin.lhs, .le),
            .gt => |bin| try self.addExprCompare(arena, bin.rhs, bin.lhs, .lt),
            .eq => |bin| {
                // Recognize `mod(affine, const_d) == const_r` as divisibility!
                if (try self.tryAddModEq(arena, bin.lhs, bin.rhs)) return;
                if (try self.tryAddModEq(arena, bin.rhs, bin.lhs)) return;
                try self.addExprCompare(arena, bin.lhs, bin.rhs, .eq);
            },
            else => return error.UnsupportedExpr,
        }
    }

    fn tryAddModEq(self: *LiaSolver, arena: *const expr.ExprArena, maybe_mod: expr.ExprId, maybe_const: expr.ExprId) Error!bool {
        const nm = arena.node(maybe_mod);
        const nc = arena.node(maybe_const);
        if (nm != .mod or nc != .int_const) return false;
        const nd = arena.node(nm.mod.rhs);
        if (nd != .int_const or nd.int_const <= 0) return false;
        const d = nd.int_const;
        const r = nc.int_const;
        if (r < 0 or r >= d) {
            try self.addLe(&.{}, -1);
            return true;
        }
        var acc: std.ArrayList(Term) = .empty;
        defer acc.deinit(self.allocator);
        var c_val: i128 = 0;
        if (!try extractAffineFromExpr(self.allocator, arena, nm.mod.lhs, 1, &acc, &c_val)) return false;
        const shifted = expr.checkedSub(c_val, r) orelse return error.Overflow;
        try self.addDivisible(acc.items, shifted, d);
        return true;
    }

    fn addExprCompare(
        self: *LiaSolver,
        arena: *const expr.ExprArena,
        lhs: expr.ExprId,
        rhs: expr.ExprId,
        kind: enum { le, lt, eq },
    ) Error!void {
        var acc: std.ArrayList(Term) = .empty;
        defer acc.deinit(self.allocator);
        var c_val: i128 = 0;
        if (!try extractAffineFromExpr(self.allocator, arena, lhs, 1, &acc, &c_val)) return error.UnsupportedExpr;
        if (!try extractAffineFromExpr(self.allocator, arena, rhs, -1, &acc, &c_val)) return error.UnsupportedExpr;
        const rhs_val = expr.checkedSub(0, c_val) orelse return error.Overflow;
        switch (kind) {
            .le => try self.addLe(acc.items, rhs_val),
            .lt => try self.addLt(acc.items, rhs_val),
            .eq => try self.addEq(acc.items, rhs_val),
        }
    }

    /// Computes the first fresh auxiliary variable ID strictly greater than all user variables.
    pub fn auxVarBase(self: *const LiaSolver) u32 {
        var max_v: u32 = 0;
        var any = false;
        for (self.ineqs.items) |c| {
            for (c.terms) |t| {
                if (!any or t.var_id > max_v) {
                    max_v = t.var_id;
                    any = true;
                }
            }
        }
        for (self.divs.items) |d| {
            for (d.terms) |t| {
                if (!any or t.var_id > max_v) {
                    max_v = t.var_id;
                    any = true;
                }
            }
        }
        return if (any) max_v + 1 else 0;
    }

    /// Builds a `proof.Problem` snapshot suitable for passing to `ProofChecker.verify`.
    pub fn snapshotProblem(self: *const LiaSolver) Allocator.Error!ProblemSnapshot {
        const ineq_slice = try self.allocator.alloc(LinearConstraint, self.ineqs.items.len);
        errdefer self.allocator.free(ineq_slice);
        for (self.ineqs.items, 0..) |c, idx| {
            ineq_slice[idx] = .{ .terms = c.terms, .rhs = c.rhs };
        }
        const div_slice = try self.allocator.alloc(DivConstraint, self.divs.items.len);
        for (self.divs.items, 0..) |d, idx| {
            div_slice[idx] = .{ .terms = d.terms, .constant = d.constant, .divisor = d.divisor };
        }
        return .{
            .allocator = self.allocator,
            .inequalities = ineq_slice,
            .divisibilities = div_slice,
            .aux_var_base = self.auxVarBase(),
        };
    }

    /// Checks feasibility of all added constraints over Z.
    /// Returns `.sat` with an exact integer witness `Model` or `.unsat` with a verifiable `ProofCertificate`.
    pub fn solve(self: *const LiaSolver) Error!Result {
        // 1. Direct divisibility GCD contradictions.
        for (self.divs.items, 0..) |d, idx| {
            var g: u128 = @intCast(d.divisor);
            for (d.terms) |t| g = expr.gcdU128(g, expr.absU128(t.coeff));
            if (expr.absU128(d.constant) % g != 0) {
                return .{ .unsat = .{ .presburger = .{ .div_direct = @intCast(idx) } } };
            }
        }

        // 2. Collect and compact all user variables, then append divisibility witness variables q_k.
        var ext_to_compact: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        defer ext_to_compact.deinit(self.allocator);
        var compact_to_ext: std.ArrayList(u32) = .empty;
        defer compact_to_ext.deinit(self.allocator);

        for (self.ineqs.items) |c| {
            for (c.terms) |t| try registerVar(self.allocator, &ext_to_compact, &compact_to_ext, t.var_id);
        }
        for (self.divs.items) |d| {
            for (d.terms) |t| try registerVar(self.allocator, &ext_to_compact, &compact_to_ext, t.var_id);
        }
        std.mem.sort(u32, compact_to_ext.items, {}, std.sort.asc(u32));
        for (compact_to_ext.items, 0..) |ext_id, c_idx| {
            try ext_to_compact.put(self.allocator, ext_id, @intCast(c_idx));
        }

        const n_user_vars: u32 = @intCast(compact_to_ext.items.len);
        const aux_base = self.auxVarBase();
        for (0..self.divs.items.len) |k| {
            const q_ext = std.math.add(u32, aux_base, @intCast(k)) catch return error.Overflow;
            try compact_to_ext.append(self.allocator, q_ext);
            try ext_to_compact.put(self.allocator, q_ext, n_user_vars + @as(u32, @intCast(k)));
        }
        const n_total_orig: u32 = @intCast(compact_to_ext.items.len);

        // 3. Build compact base constraint list matching `ProofChecker.buildBaseConstraints` 1-to-1.
        var all_constraints: std.ArrayList(OwnedLinear) = .empty;
        defer {
            for (all_constraints.items) |c| self.allocator.free(c.terms);
            all_constraints.deinit(self.allocator);
        }

        for (self.ineqs.items, 0..) |c, idx| {
            if (c.terms.len == 0 and c.rhs < 0) {
                const w = try self.allocator.alloc(FarkasWeight, 1);
                w[0] = .{ .constraint_idx = @intCast(idx), .weight = 1 };
                return .{ .unsat = .{ .farkas = .{ .multipliers = w } } };
            }
            const remapped = try remapTerms(self.allocator, c.terms, &ext_to_compact);
            errdefer self.allocator.free(remapped);
            try all_constraints.append(self.allocator, .{ .terms = remapped, .rhs = c.rhs });
        }

        for (self.divs.items, 0..) |d, k| {
            const q_compact: u32 = n_user_vars + @as(u32, @intCast(k));
            const neg_c = expr.checkedSub(0, d.constant) orelse return error.Overflow;
            const neg_d = expr.checkedSub(0, d.divisor) orelse return error.Overflow;

            const pos_terms = try self.allocator.alloc(Term, d.terms.len + 1);
            errdefer self.allocator.free(pos_terms);
            for (d.terms, 0..) |t, idx| {
                pos_terms[idx] = .{ .var_id = ext_to_compact.get(t.var_id).?, .coeff = t.coeff };
            }
            pos_terms[d.terms.len] = .{ .var_id = q_compact, .coeff = neg_d };
            try all_constraints.append(self.allocator, .{ .terms = pos_terms, .rhs = neg_c });

            const neg_terms = try self.allocator.alloc(Term, d.terms.len + 1);
            errdefer self.allocator.free(neg_terms);
            for (d.terms, 0..) |t, idx| {
                const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
                neg_terms[idx] = .{ .var_id = ext_to_compact.get(t.var_id).?, .coeff = nc };
            }
            neg_terms[d.terms.len] = .{ .var_id = q_compact, .coeff = d.divisor };
            try all_constraints.append(self.allocator, .{ .terms = neg_terms, .rhs = d.constant });
        }

        if (all_constraints.items.len == 0) {
            return .{ .sat = .{ .allocator = self.allocator } };
        }

        // 4. Prelude GCD / Chvatal-Gomory cuts on every base constraint (`gcd > 1` or univariate normalization!).
        var prelude_steps: std.ArrayList(CuttingPlaneStep) = .empty;
        defer freeCuttingSteps(self.allocator, &prelude_steps);

        const base_count = all_constraints.items.len;
        for (0..base_count) |idx| {
            const c = all_constraints.items[idx];
            if (c.terms.len == 0) continue;
            var g: u128 = 0;
            for (c.terms) |t| g = expr.gcdU128(g, expr.absU128(t.coeff));
            if (g > 1 and g <= @as(u128, @intCast(std.math.maxInt(i128)))) {
                const g_i128: i128 = @intCast(g);
                const non_div = (expr.floorMod(c.rhs, g_i128) orelse 0) != 0;
                // Normalize ALL univariate constraints (`a*x <= b` -> `(+/-1)*x <= floor(b/|a|)`) AND
                // any multivariate row where `g` does not divide `rhs`!
                if (non_div or (self.enable_cutting_planes and c.terms.len == 1)) {
                    const new_rhs = expr.floorDiv(c.rhs, g_i128) orelse return error.Overflow;
                    const new_terms = try self.allocator.alloc(Term, c.terms.len);
                    var owns_new = true;
                    errdefer if (owns_new) self.allocator.free(new_terms);
                    for (c.terms, 0..) |t, tidx| {
                        new_terms[tidx] = .{ .var_id = t.var_id, .coeff = @divExact(t.coeff, g_i128) };
                    }
                    try all_constraints.append(self.allocator, .{ .terms = new_terms, .rhs = new_rhs });
                    owns_new = false;
                    try prelude_steps.append(self.allocator, .{
                        .cg_round = .{ .source_idx = @intCast(idx), .divisor = g_i128 },
                    });
                }
            }
        }

        // 4b. Proof-producing Hermite / Diophantine Equality GCD Elimination (`E_r <- m_r E_r +/- m_p E_p`):
        if (self.enable_cutting_planes) {
            if (try self.deriveEqualityGcdCuts(&all_constraints, &prelude_steps)) |eq_unsat_weights| {
                return self.wrapUnsat(eq_unsat_weights, &prelude_steps);
            }
        }

        // 5. Build initial Simplex tableau (loading unit bounds `x <= ub` / `-x <= -lb` directly onto variables!).
        var tab = try SimplexTableau.init(self.allocator, n_total_orig);
        defer tab.deinit();

        for (all_constraints.items, 0..) |c, idx| {
            if (c.terms.len == 0) {
                if (c.rhs < 0) {
                    const w = try self.allocator.alloc(FarkasWeight, 1);
                    w[0] = .{ .constraint_idx = @intCast(idx), .weight = 1 };
                    return self.wrapUnsat(w, &prelude_steps);
                }
                continue;
            }
            if (self.enable_cutting_planes and c.terms.len == 1 and (c.terms[0].coeff == 1 or c.terms[0].coeff == -1)) {
                const v = c.terms[0].var_id;
                const is_upper = (c.terms[0].coeff == 1);
                const bval = if (is_upper) c.rhs else (expr.checkedSub(0, c.rhs) orelse return error.Overflow);
                if (try tab.pushBound(v, is_upper, bval, @intCast(idx))) |direct_farkas| {
                    return self.wrapUnsat(direct_farkas, &prelude_steps);
                }
                continue;
            }
            try tab.addRow(c.terms, c.rhs, @intCast(idx));
        }

        // 5b. Proof-producing constraint-propagation variable-bound tightening at root!
        if (self.enable_cutting_planes) {
            if (try self.tightenVarBoundsWithProof(&tab, &all_constraints, &prelude_steps, 4)) |bt_farkas| {
                return self.wrapUnsat(bt_farkas, &prelude_steps);
            }
        }

        // 6. Multi-row Gomory Mixed-Integer Cutting-Plane loop at root!
        const max_root_rounds: u32 = if (self.enable_cutting_planes) 32 else 0;
        var root_gomory: u32 = 0;
        while (root_gomory < max_root_rounds) : (root_gomory += 1) {
            switch (try tab.checkFeasible(self.max_pivots)) {
                .unsat => |weights| return self.wrapUnsat(weights, &prelude_steps),
                .feasible => {},
            }
            if (pickFractionalVar(&tab) == null) {
                const model = try extractModel(self.allocator, &tab, compact_to_ext.items[0..n_user_vars]);
                return .{ .sat = model };
            }

            try tab.snapToExtremeVertex();
            if (pickFractionalVar(&tab) == null) {
                const model = try extractModel(self.allocator, &tab, compact_to_ext.items[0..n_user_vars]);
                return .{ .sat = model };
            }

            const added = try self.emitGomoryCutBatch(&tab, &all_constraints, &prelude_steps, 4);
            if (added.unsat_weights) |uw| {
                return self.wrapUnsat(uw, &prelude_steps);
            }
            if (added.cuts_added == 0) break;

            if (try self.tightenVarBoundsWithProof(&tab, &all_constraints, &prelude_steps, 1)) |bt_farkas| {
                return self.wrapUnsat(bt_farkas, &prelude_steps);
            }
        }

        // 7. Exact Branch-and-Cut / Branch-and-Bound with proof tree construction.
        var nodes_explored: u32 = 0;
        const bnb_res = try self.branchAndBound(
            &tab,
            &all_constraints,
            compact_to_ext.items,
            n_user_vars,
            @intCast(all_constraints.items.len),
            0,
            &nodes_explored,
        );
        switch (bnb_res) {
            .sat => |model| return .{ .sat = model },
            .unsat => |node| {
                if (prelude_steps.items.len == 0) {
                    if (node == .farkas) {
                        return .{ .unsat = .{ .farkas = .{ .multipliers = node.farkas } } };
                    }
                    return .{ .unsat = .{ .presburger = node } };
                }
                errdefer node.deinit(self.allocator);
                const child_ptr = try self.allocator.create(PresburgerNode);
                errdefer self.allocator.destroy(child_ptr);
                child_ptr.* = node;
                const owned_steps = try prelude_steps.toOwnedSlice(self.allocator);
                return .{
                    .unsat = .{
                        .presburger = .{
                            .with_cuts = .{
                                .derived = owned_steps,
                                .child = child_ptr,
                            },
                        },
                    },
                };
            },
        }
    }

    fn sameLinearRow(a: OwnedLinear, b: OwnedLinear) bool {
        if (a.rhs != b.rhs or a.terms.len != b.terms.len) return false;
        for (a.terms, b.terms) |ta, tb| {
            if (ta.var_id != tb.var_id or ta.coeff != tb.coeff) return false;
        }
        return true;
    }

    /// Scans all fractional basic rows in `tab` and emits up to `max_cuts` deduplicated
    /// Chvátal–Gomory cuts into `all_constraints`, `steps`, and `tab`.
    fn emitGomoryCutBatch(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        max_cuts: u32,
    ) Error!struct { cuts_added: u32, unsat_weights: ?[]FarkasWeight } {
        var cuts_added: u32 = 0;
        const orig_basic_count = tab.num_basic;
        var r: u32 = 0;
        while (r < orig_basic_count and cuts_added < max_cuts) : (r += 1) {
            const bv = tab.basic.items[r];
            if (tab.vals.items[bv].isInt()) continue;
            const cut_opt = try tab.tryGomoryCut(r, all_constraints.items);
            const cut = cut_opt orelse continue;

            // Skip if an identical cut constraint is already present at the tail of `all_constraints`!
            const check_start = if (all_constraints.items.len > 32) all_constraints.items.len - 32 else 0;
            var is_dup = false;
            for (all_constraints.items[check_start..]) |prev_c| {
                if (sameLinearRow(prev_c, .{ .terms = cut.rounded_terms, .rhs = cut.rounded_rhs })) {
                    is_dup = true;
                    break;
                }
            }
            if (is_dup) {
                cut.deinit(self.allocator);
                continue;
            }

            var owns_weights = true;
            var owns_rounded = true;
            errdefer {
                if (owns_weights) self.allocator.free(cut.combine_weights);
                if (owns_rounded) self.allocator.free(cut.rounded_terms);
            }

            const combine_idx: u32 = @intCast(all_constraints.items.len);
            const dummy_terms = try self.allocator.alloc(Term, 0);
            var owns_dummy = true;
            errdefer if (owns_dummy) self.allocator.free(dummy_terms);
            try all_constraints.append(self.allocator, .{ .terms = dummy_terms, .rhs = 0 });
            owns_dummy = false;

            const rounded_idx: u32 = @intCast(all_constraints.items.len);
            try all_constraints.append(self.allocator, .{ .terms = cut.rounded_terms, .rhs = cut.rounded_rhs });
            owns_rounded = false;

            try steps.append(self.allocator, .{ .farkas_combine = cut.combine_weights });
            owns_weights = false;
            try steps.append(self.allocator, .{
                .cg_round = .{ .source_idx = combine_idx, .divisor = cut.divisor },
            });

            const r_terms = all_constraints.items[rounded_idx].terms;
            const r_rhs = all_constraints.items[rounded_idx].rhs;
            if (r_terms.len == 0 and r_rhs < 0) {
                const w = try self.allocator.alloc(FarkasWeight, 1);
                w[0] = .{ .constraint_idx = rounded_idx, .weight = 1 };
                return .{ .cuts_added = cuts_added + 1, .unsat_weights = w };
            }
            if (r_terms.len == 1 and (r_terms[0].coeff == 1 or r_terms[0].coeff == -1)) {
                const v = r_terms[0].var_id;
                const is_up = (r_terms[0].coeff == 1);
                const bval = if (is_up) r_rhs else (expr.checkedSub(0, r_rhs) orelse return error.Overflow);
                if (try tab.pushBound(v, is_up, bval, rounded_idx)) |direct_farkas| {
                    return .{ .cuts_added = cuts_added + 1, .unsat_weights = direct_farkas };
                }
            } else {
                try tab.addRow(r_terms, r_rhs, rounded_idx);
            }
            cuts_added += 1;
        }
        return .{ .cuts_added = cuts_added, .unsat_weights = null };
    }

    /// Proof-producing integer domain / bound propagation (`a_i x_i <= rhs - sum_{j!=i} a_j bound(x_j)`),
    /// emitting exact `farkas_combine` + `cg_round` steps into `all_constraints` & `steps`!
    fn tightenVarBoundsWithProof(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        max_passes: u32,
    ) Error!?[]FarkasWeight {
        var pass: u32 = 0;
        while (pass < max_passes) : (pass += 1) {
            var changed = false;
            const n_scan = all_constraints.items.len;
            for (0..n_scan) |c_idx_usize| {
                const c_idx: u32 = @intCast(c_idx_usize);
                const c = all_constraints.items[c_idx_usize];
                if (c.terms.len < 2 or c.terms.len > 16) continue;

                for (0..c.terms.len) |target_k| {
                    const target = c.terms[target_k];
                    const a_i = target.coeff;
                    if (a_i == 0) continue;

                    // Check if all other variables `j != target_k` have finite bounds cancelling `a_j * x_j`!
                    var can_bound = true;
                    var adj_rhs: i128 = c.rhs;
                    for (c.terms, 0..) |other, j| {
                        if (j == target_k) continue;
                        if (other.coeff > 0) {
                            // Need lower bound `-x_j <= -lb_j` (`weight = other.coeff`): `a_i x_i <= rhs - other.coeff * lb_j`
                            const lb = tab.lo.items[other.var_id] orelse {
                                can_bound = false;
                                break;
                            };
                            const prod = expr.checkedMul(other.coeff, lb.val) orelse {
                                can_bound = false;
                                break;
                            };
                            adj_rhs = expr.checkedSub(adj_rhs, prod) orelse {
                                can_bound = false;
                                break;
                            };
                        } else {
                            // `other.coeff < 0`: need upper bound `x_j <= ub_j` (`weight = -other.coeff`):
                            // `a_i x_i <= rhs + (-other.coeff) * ub_j`
                            const ub = tab.hi.items[other.var_id] orelse {
                                can_bound = false;
                                break;
                            };
                            const abs_c = expr.checkedSub(0, other.coeff) orelse {
                                can_bound = false;
                                break;
                            };
                            const prod = expr.checkedMul(abs_c, ub.val) orelse {
                                can_bound = false;
                                break;
                            };
                            adj_rhs = expr.checkedAdd(adj_rhs, prod) orelse {
                                can_bound = false;
                                break;
                            };
                        }
                    }
                    if (!can_bound) continue;

                    const abs_ai_u = expr.absU128(a_i);
                    if (abs_ai_u == 0 or abs_ai_u > @as(u128, @intCast(std.math.maxInt(i128)))) continue;
                    const abs_ai: i128 = @intCast(abs_ai_u);
                    const rounded_rhs = expr.floorDiv(adj_rhs, abs_ai) orelse continue;

                    const is_upper = (a_i > 0);
                    const new_bound_val: i128 = if (is_upper)
                        rounded_rhs
                    else
                        (expr.checkedSub(0, rounded_rhs) orelse continue);

                    // Only emit proof steps if strictly tighter than existing bound in `tab`!
                    if (is_upper) {
                        if (tab.hi.items[target.var_id]) |cur_ub| {
                            if (new_bound_val >= cur_ub.val) continue;
                        }
                    } else {
                        if (tab.lo.items[target.var_id]) |cur_lb| {
                            if (new_bound_val <= cur_lb.val) continue;
                        }
                    }

                    // Build merged positive Farkas weights: `(c_idx, 1)` + `(bound_idx_j, |a_j|)`!
                    var wmap: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                    defer wmap.deinit(self.allocator);
                    try wmap.put(self.allocator, c_idx, 1);
                    var weight_overflow = false;
                    for (c.terms, 0..) |other, j| {
                        if (j == target_k) continue;
                        const b_cidx: u32 = if (other.coeff > 0)
                            tab.lo.items[other.var_id].?.constraint_idx
                        else
                            tab.hi.items[other.var_id].?.constraint_idx;
                        const w_j: i128 = if (other.coeff > 0) other.coeff else (expr.checkedSub(0, other.coeff) orelse {
                            weight_overflow = true;
                            break;
                        });
                        const gop = try wmap.getOrPut(self.allocator, b_cidx);
                        if (!gop.found_existing) {
                            gop.value_ptr.* = w_j;
                        } else {
                            gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, w_j) orelse {
                                weight_overflow = true;
                                break;
                            };
                        }
                    }
                    if (weight_overflow) continue;

                    const fweights = try self.allocator.alloc(FarkasWeight, wmap.count());
                    var owns_fw = true;
                    errdefer if (owns_fw) self.allocator.free(fweights);
                    var wi: usize = 0;
                    var wit = wmap.iterator();
                    while (wit.next()) |e| {
                        fweights[wi] = .{ .constraint_idx = e.key_ptr.*, .weight = e.value_ptr.* };
                        wi += 1;
                    }

                    const sign_coeff: i128 = if (is_upper) 1 else -1;
                    if (abs_ai == 1) {
                        const unit_terms = try self.allocator.alloc(Term, 1);
                        var owns_ut = true;
                        errdefer if (owns_ut) self.allocator.free(unit_terms);
                        unit_terms[0] = .{ .var_id = target.var_id, .coeff = sign_coeff };
                        const derived_idx: u32 = @intCast(all_constraints.items.len);
                        try all_constraints.append(self.allocator, .{ .terms = unit_terms, .rhs = rounded_rhs });
                        owns_ut = false;
                        try steps.append(self.allocator, .{ .farkas_combine = fweights });
                        owns_fw = false;
                        if (try tab.pushBound(target.var_id, is_upper, new_bound_val, derived_idx)) |df| return df;
                    } else {
                        const combine_idx: u32 = @intCast(all_constraints.items.len);
                        const dummy = try self.allocator.alloc(Term, 0);
                        var owns_dm = true;
                        errdefer if (owns_dm) self.allocator.free(dummy);
                        try all_constraints.append(self.allocator, .{ .terms = dummy, .rhs = 0 });
                        owns_dm = false;

                        const unit_terms = try self.allocator.alloc(Term, 1);
                        var owns_ut = true;
                        errdefer if (owns_ut) self.allocator.free(unit_terms);
                        unit_terms[0] = .{ .var_id = target.var_id, .coeff = sign_coeff };
                        const derived_idx: u32 = @intCast(all_constraints.items.len);
                        try all_constraints.append(self.allocator, .{ .terms = unit_terms, .rhs = rounded_rhs });
                        owns_ut = false;

                        try steps.append(self.allocator, .{ .farkas_combine = fweights });
                        owns_fw = false;
                        try steps.append(self.allocator, .{
                            .cg_round = .{ .source_idx = combine_idx, .divisor = abs_ai },
                        });
                        if (try tab.pushBound(target.var_id, is_upper, new_bound_val, derived_idx)) |df| return df;
                    }
                    changed = true;
                }
            }
            if (!changed) break;
        }
        return null;
    }

    /// Detects linear equality pairs (`+A x <= b` and `-A x <= -b`) and performs bounded integer
    /// Hermite row reduction to expose hidden multi-equation Diophantine GCD contradictions over Z^n!
    fn deriveEqualityGcdCuts(
        self: *const LiaSolver,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
    ) Error!?[]FarkasWeight {
        const EqPairRow = struct {
            terms: []Term,
            rhs: i128,
            pos_idx: u32,
            neg_idx: u32,
            pivoted: bool = false,
        };
        var eqs: std.ArrayList(EqPairRow) = .empty;
        defer {
            for (eqs.items) |er| self.allocator.free(er.terms);
            eqs.deinit(self.allocator);
        }

        const n_init = all_constraints.items.len;
        if (n_init < 4) return null;

        // Scan for opposite inequality pairs `c_i` and `c_j` (`terms_j == -terms_i` and `rhs_j == -rhs_i`).
        var paired = try self.allocator.alloc(bool, n_init);
        defer self.allocator.free(paired);
        @memset(paired, false);

        for (0..n_init) |i| {
            if (paired[i]) continue;
            const ci = all_constraints.items[i];
            if (ci.terms.len == 0 or ci.terms.len > 16) continue;
            for (i + 1..n_init) |j| {
                if (paired[j]) continue;
                const cj = all_constraints.items[j];
                if (cj.terms.len != ci.terms.len) continue;
                const neg_rhs = expr.checkedSub(0, ci.rhs) orelse continue;
                if (cj.rhs != neg_rhs) continue;
                var opp = true;
                for (ci.terms, cj.terms) |ti, tj| {
                    const neg_c = expr.checkedSub(0, ti.coeff) orelse {
                        opp = false;
                        break;
                    };
                    if (ti.var_id != tj.var_id or tj.coeff != neg_c) {
                        opp = false;
                        break;
                    }
                }
                if (opp) {
                    paired[i] = true;
                    paired[j] = true;
                    const tcopy = try self.allocator.dupe(Term, ci.terms);
                    errdefer self.allocator.free(tcopy);
                    try eqs.append(self.allocator, .{
                        .terms = tcopy,
                        .rhs = ci.rhs,
                        .pos_idx = @intCast(i),
                        .neg_idx = @intCast(j),
                    });
                    if (eqs.items.len >= 24) break;
                    break;
                }
            }
            if (eqs.items.len >= 24) break;
        }

        if (eqs.items.len < 2) return null;

        var elim_step: usize = 0;
        while (elim_step < eqs.items.len) : (elim_step += 1) {
            // Choose unpivoted equality with smallest `|coeff|` (`<= 1_000_000`) on its leading variable.
            var best_r: ?usize = null;
            var best_var: u32 = 0;
            var best_abs: u128 = std.math.maxInt(u128);

            for (eqs.items, 0..) |er, r_idx| {
                if (er.pivoted or er.terms.len == 0) continue;
                for (er.terms) |t| {
                    const ac = expr.absU128(t.coeff);
                    if (ac > 0 and ac <= 1_000_000 and ac < best_abs) {
                        best_abs = ac;
                        best_r = r_idx;
                        best_var = t.var_id;
                    }
                }
            }
            const piv_idx = best_r orelse break;
            eqs.items[piv_idx].pivoted = true;

            var c_piv: i128 = 0;
            for (eqs.items[piv_idx].terms) |t| if (t.var_id == best_var) {
                c_piv = t.coeff;
                break;
            };
            if (c_piv == 0) continue;

            for (0..eqs.items.len) |r_idx| {
                if (r_idx == piv_idx) continue;
                var c_row: i128 = 0;
                for (eqs.items[r_idx].terms) |t| if (t.var_id == best_var) {
                    c_row = t.coeff;
                    break;
                };
                if (c_row == 0) continue;

                const g_u = expr.gcdU128(expr.absU128(c_piv), expr.absU128(c_row));
                const m_row_u = expr.absU128(c_piv) / g_u;
                const m_piv_u = expr.absU128(c_row) / g_u;
                if (m_row_u == 0 or m_piv_u == 0 or m_row_u > 1_000_000 or m_piv_u > 1_000_000) continue;
                const m_row: i128 = @intCast(m_row_u);
                const m_piv: i128 = @intCast(m_piv_u);
                const add_same: bool = (c_row > 0) != (c_piv > 0);
                const s_piv: i128 = if (add_same) m_piv else -m_piv;

                // Compute `new_eq = m_row * eq[r_idx] + s_piv * eq[piv_idx]`.
                var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                defer acc.deinit(self.allocator);
                var coeff_ov = false;
                for (eqs.items[r_idx].terms) |t| {
                    const p = expr.checkedMul(m_row, t.coeff) orelse {
                        coeff_ov = true;
                        break;
                    };
                    try acc.put(self.allocator, t.var_id, p);
                }
                if (coeff_ov) continue;
                for (eqs.items[piv_idx].terms) |t| {
                    const p = expr.checkedMul(s_piv, t.coeff) orelse {
                        coeff_ov = true;
                        break;
                    };
                    const gop = try acc.getOrPut(self.allocator, t.var_id);
                    if (!gop.found_existing) {
                        gop.value_ptr.* = p;
                    } else {
                        gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, p) orelse {
                            coeff_ov = true;
                            break;
                        };
                    }
                }
                if (coeff_ov) continue;
                const r1 = expr.checkedMul(m_row, eqs.items[r_idx].rhs) orelse continue;
                const r2 = expr.checkedMul(s_piv, eqs.items[piv_idx].rhs) orelse continue;
                const new_rhs_raw = expr.checkedAdd(r1, r2) orelse continue;

                var nz: usize = 0;
                var max_c: u128 = 0;
                var row_gcd: u128 = 0;
                var ait = acc.iterator();
                while (ait.next()) |e| {
                    if (e.value_ptr.* != 0) {
                        nz += 1;
                        const ac = expr.absU128(e.value_ptr.*);
                        max_c = @max(max_c, ac);
                        row_gcd = expr.gcdU128(row_gcd, ac);
                    }
                }
                if (max_c > 1_000_000_000_000) continue;

                // Emit `+new_eq` and `-new_eq` via `farkas_combine`!
                const piv_for_pos: u32 = if (add_same) eqs.items[piv_idx].pos_idx else eqs.items[piv_idx].neg_idx;
                const piv_for_neg: u32 = if (add_same) eqs.items[piv_idx].neg_idx else eqs.items[piv_idx].pos_idx;

                const pos_comb_idx = try self.emitTwoRowCombine(
                    all_constraints,
                    steps,
                    eqs.items[r_idx].pos_idx,
                    m_row,
                    piv_for_pos,
                    m_piv,
                    &acc,
                    nz,
                    1,
                    new_rhs_raw,
                );
                const neg_rhs_raw = expr.checkedSub(0, new_rhs_raw) orelse continue;
                const neg_comb_idx = try self.emitTwoRowCombine(
                    all_constraints,
                    steps,
                    eqs.items[r_idx].neg_idx,
                    m_row,
                    piv_for_neg,
                    m_piv,
                    &acc,
                    nz,
                    -1,
                    neg_rhs_raw,
                );

                if (nz == 0) {
                    if (new_rhs_raw != 0) {
                        const bad_idx = if (new_rhs_raw < 0) pos_comb_idx else neg_comb_idx;
                        const w = try self.allocator.alloc(FarkasWeight, 1);
                        w[0] = .{ .constraint_idx = bad_idx, .weight = 1 };
                        return w;
                    }
                    self.allocator.free(eqs.items[r_idx].terms);
                    eqs.items[r_idx].terms = try self.allocator.alloc(Term, 0);
                    eqs.items[r_idx].rhs = 0;
                    eqs.items[r_idx].pos_idx = pos_comb_idx;
                    eqs.items[r_idx].neg_idx = neg_comb_idx;
                    continue;
                }

                var final_pos_idx = pos_comb_idx;
                var final_neg_idx = neg_comb_idx;
                var final_div: i128 = 1;
                if (row_gcd > 1 and row_gcd <= @as(u128, @intCast(std.math.maxInt(i128)))) {
                    const g_i128: i128 = @intCast(row_gcd);
                    final_pos_idx = try self.emitRoundConstraint(all_constraints, steps, pos_comb_idx, g_i128);
                    final_neg_idx = try self.emitRoundConstraint(all_constraints, steps, neg_comb_idx, g_i128);
                    if ((expr.floorMod(new_rhs_raw, g_i128) orelse 0) != 0) {
                        // Immediate Diophantine GCD contradiction: `L <= floor(b/g)` and `-L <= -floor(b/g) - 1`!
                        const w = try self.allocator.alloc(FarkasWeight, 2);
                        w[0] = .{ .constraint_idx = final_pos_idx, .weight = 1 };
                        w[1] = .{ .constraint_idx = final_neg_idx, .weight = 1 };
                        return w;
                    }
                    final_div = g_i128;
                }

                const new_row_terms = try self.allocator.dupe(Term, all_constraints.items[final_pos_idx].terms);
                self.allocator.free(eqs.items[r_idx].terms);
                eqs.items[r_idx].terms = new_row_terms;
                eqs.items[r_idx].rhs = @divExact(new_rhs_raw, final_div);
                eqs.items[r_idx].pos_idx = final_pos_idx;
                eqs.items[r_idx].neg_idx = final_neg_idx;
            }
        }
        return null;
    }

    fn emitTwoRowCombine(
        self: *const LiaSolver,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        idx_a: u32,
        w_a: i128,
        idx_b: u32,
        w_b: i128,
        acc: *const std.AutoHashMapUnmanaged(u32, i128),
        nz: usize,
        sign: i128,
        rhs_val: i128,
    ) Error!u32 {
        const terms = try self.allocator.alloc(Term, nz);
        var owns_terms = true;
        errdefer if (owns_terms) self.allocator.free(terms);
        var ti: usize = 0;
        var it = acc.iterator();
        while (it.next()) |e| {
            if (e.value_ptr.* != 0) {
                terms[ti] = .{
                    .var_id = e.key_ptr.*,
                    .coeff = expr.checkedMul(e.value_ptr.*, sign) orelse return error.Overflow,
                };
                ti += 1;
            }
        }
        std.mem.sort(Term, terms, {}, struct {
            fn lt(_: void, a: Term, b: Term) bool {
                return a.var_id < b.var_id;
            }
        }.lt);

        const fw = if (idx_a == idx_b) blk: {
            const w = try self.allocator.alloc(FarkasWeight, 1);
            w[0] = .{ .constraint_idx = idx_a, .weight = expr.checkedAdd(w_a, w_b) orelse {
                self.allocator.free(w);
                return error.Overflow;
            } };
            break :blk w;
        } else blk: {
            const w = try self.allocator.alloc(FarkasWeight, 2);
            if (idx_a < idx_b) {
                w[0] = .{ .constraint_idx = idx_a, .weight = w_a };
                w[1] = .{ .constraint_idx = idx_b, .weight = w_b };
            } else {
                w[0] = .{ .constraint_idx = idx_b, .weight = w_b };
                w[1] = .{ .constraint_idx = idx_a, .weight = w_a };
            }
            break :blk w;
        };
        var owns_fw = true;
        errdefer if (owns_fw) self.allocator.free(fw);

        const out_idx: u32 = @intCast(all_constraints.items.len);
        try all_constraints.append(self.allocator, .{ .terms = terms, .rhs = rhs_val });
        owns_terms = false;
        try steps.append(self.allocator, .{ .farkas_combine = fw });
        owns_fw = false;
        return out_idx;
    }

    fn emitRoundConstraint(
        self: *const LiaSolver,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        src_idx: u32,
        divisor: i128,
    ) Error!u32 {
        const src = all_constraints.items[src_idx];
        const new_rhs = expr.floorDiv(src.rhs, divisor) orelse return error.Overflow;
        const terms = try self.allocator.alloc(Term, src.terms.len);
        var owns_terms = true;
        errdefer if (owns_terms) self.allocator.free(terms);
        for (src.terms, 0..) |t, i| {
            terms[i] = .{ .var_id = t.var_id, .coeff = @divExact(t.coeff, divisor) };
        }
        const out_idx: u32 = @intCast(all_constraints.items.len);
        try all_constraints.append(self.allocator, .{ .terms = terms, .rhs = new_rhs });
        owns_terms = false;
        try steps.append(self.allocator, .{ .cg_round = .{ .source_idx = src_idx, .divisor = divisor } });
        return out_idx;
    }

    fn truncateOwnedLinear(allocator: Allocator, list: *std.ArrayList(OwnedLinear), target_len: usize) void {
        while (list.items.len > target_len) {
            const popped = list.pop().?;
            allocator.free(popped.terms);
        }
    }

    fn wrapNodeWithLocalCuts(
        self: *const LiaSolver,
        child: PresburgerNode,
        local_steps: *std.ArrayList(CuttingPlaneStep),
    ) Allocator.Error!PresburgerNode {
        if (local_steps.items.len == 0) return child;
        errdefer child.deinit(self.allocator);
        const child_ptr = try self.allocator.create(PresburgerNode);
        errdefer self.allocator.destroy(child_ptr);
        child_ptr.* = child;
        const owned = try local_steps.toOwnedSlice(self.allocator);
        return .{ .with_cuts = .{ .derived = owned, .child = child_ptr } };
    }

    fn wrapUnsat(self: *const LiaSolver, weights: []FarkasWeight, prelude_steps: *std.ArrayList(CuttingPlaneStep)) Error!Result {
        if (prelude_steps.items.len == 0) {
            return .{ .unsat = .{ .farkas = .{ .multipliers = weights } } };
        }
        errdefer self.allocator.free(weights);
        const child_ptr = try self.allocator.create(PresburgerNode);
        errdefer self.allocator.destroy(child_ptr);
        child_ptr.* = .{ .farkas = weights };
        const owned_steps = try prelude_steps.toOwnedSlice(self.allocator);
        return .{
            .unsat = .{
                .presburger = .{
                    .with_cuts = .{
                        .derived = owned_steps,
                        .child = child_ptr,
                    },
                },
            },
        };
    }

    const BnbResult = union(enum) {
        sat: Model,
        unsat: PresburgerNode,
    };

    fn branchAndBound(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        compact_to_ext: []const u32,
        n_user_vars: u32,
        next_proof_idx: u32,
        depth: u32,
        nodes_explored: *u32,
    ) Error!BnbResult {
        nodes_explored.* += 1;
        if (nodes_explored.* > self.max_branch_nodes or depth > 128) return error.ResourceLimit;

        switch (try tab.checkFeasible(self.max_pivots)) {
            .unsat => |weights| return .{ .unsat = .{ .farkas = weights } },
            .feasible => {},
        }

        if (pickFractionalVar(tab) == null) {
            const model = try extractModel(self.allocator, tab, compact_to_ext[0..n_user_vars]);
            return .{ .sat = model };
        }

        // Subtree Branch-and-Cut (`depth in 1..=6`): clone `tab` locally and apply Gomory cuts + bound tightening!
        if (self.enable_cutting_planes and depth >= 1 and depth <= 6) {
            var local_tab = try tab.clone();
            defer local_tab.deinit();
            var local_steps: std.ArrayList(CuttingPlaneStep) = .empty;
            defer freeCuttingSteps(self.allocator, &local_steps);
            const c_mark = all_constraints.items.len;
            defer truncateOwnedLinear(self.allocator, all_constraints, c_mark);

            try local_tab.snapToExtremeVertex();
            if (pickFractionalVar(&local_tab) == null) {
                const model = try extractModel(self.allocator, &local_tab, compact_to_ext[0..n_user_vars]);
                return .{ .sat = model };
            }

            if (try self.tightenVarBoundsWithProof(&local_tab, all_constraints, &local_steps, 1)) |bt_w| {
                return .{ .unsat = try self.wrapNodeWithLocalCuts(.{ .farkas = bt_w }, &local_steps) };
            }

            var sub_round: u32 = 0;
            while (sub_round < 2) : (sub_round += 1) {
                const batch = try self.emitGomoryCutBatch(&local_tab, all_constraints, &local_steps, 2);
                if (batch.unsat_weights) |uw| {
                    return .{ .unsat = try self.wrapNodeWithLocalCuts(.{ .farkas = uw }, &local_steps) };
                }
                if (batch.cuts_added == 0) break;
                switch (try local_tab.checkFeasible(self.max_pivots)) {
                    .unsat => |weights| {
                        return .{ .unsat = try self.wrapNodeWithLocalCuts(.{ .farkas = weights }, &local_steps) };
                    },
                    .feasible => {},
                }
                if (pickFractionalVar(&local_tab) == null) {
                    const model = try extractModel(self.allocator, &local_tab, compact_to_ext[0..n_user_vars]);
                    return .{ .sat = model };
                }
            }

            if (local_steps.items.len > 0) {
                const sub_res = try self.branchAndBoundNoLocalCuts(
                    &local_tab,
                    all_constraints,
                    compact_to_ext,
                    n_user_vars,
                    @intCast(all_constraints.items.len),
                    depth,
                    nodes_explored,
                );
                return switch (sub_res) {
                    .sat => |m| .{ .sat = m },
                    .unsat => |n| .{ .unsat = try self.wrapNodeWithLocalCuts(n, &local_steps) },
                };
            }
        }

        return self.branchAndBoundNoLocalCuts(
            tab,
            all_constraints,
            compact_to_ext,
            n_user_vars,
            next_proof_idx,
            depth,
            nodes_explored,
        );
    }

    fn branchAndBoundNoLocalCuts(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        compact_to_ext: []const u32,
        n_user_vars: u32,
        next_proof_idx: u32,
        depth: u32,
        nodes_explored: *u32,
    ) Error!BnbResult {
        const frac_var = pickFractionalVar(tab) orelse {
            const model = try extractModel(self.allocator, tab, compact_to_ext[0..n_user_vars]);
            return .{ .sat = model };
        };

        const split_val = tab.vals.items[frac_var].floorInt();
        const right_lo = expr.checkedAdd(split_val, 1) orelse return error.Overflow;
        const neg_right_lo = expr.checkedSub(0, right_lo) orelse return error.Overflow;
        const ext_var_id = compact_to_ext[frac_var];

        // Left branch: `x <= split_val` at proof index `next_proof_idx` (`all_constraints` kept 1-to-1!).
        const left_mark = tab.undo.items.len;
        const left_c_mark = all_constraints.items.len;
        const left_node: PresburgerNode = blk: {
            const l_terms = try self.allocator.dupe(Term, &.{.{ .var_id = frac_var, .coeff = 1 }});
            errdefer self.allocator.free(l_terms);
            try all_constraints.append(self.allocator, .{ .terms = l_terms, .rhs = split_val });
            defer truncateOwnedLinear(self.allocator, all_constraints, left_c_mark);

            if (try tab.pushBound(frac_var, true, split_val, next_proof_idx)) |direct_farkas| {
                break :blk .{ .farkas = direct_farkas };
            }
            defer tab.popBoundsTo(left_mark);
            const left_res = try self.branchAndBound(
                tab,
                all_constraints,
                compact_to_ext,
                n_user_vars,
                next_proof_idx + 1,
                depth + 1,
                nodes_explored,
            );
            switch (left_res) {
                .sat => |m| return .{ .sat = m },
                .unsat => |n| break :blk n,
            }
        };
        errdefer left_node.deinit(self.allocator);

        // Right branch: `-x <= -(split_val + 1)` at proof index `next_proof_idx`.
        const right_mark = tab.undo.items.len;
        const right_c_mark = all_constraints.items.len;
        const right_node: PresburgerNode = blk: {
            const r_terms = try self.allocator.dupe(Term, &.{.{ .var_id = frac_var, .coeff = -1 }});
            errdefer self.allocator.free(r_terms);
            try all_constraints.append(self.allocator, .{ .terms = r_terms, .rhs = neg_right_lo });
            defer truncateOwnedLinear(self.allocator, all_constraints, right_c_mark);

            if (try tab.pushBound(frac_var, false, right_lo, next_proof_idx)) |direct_farkas| {
                break :blk .{ .farkas = direct_farkas };
            }
            defer tab.popBoundsTo(right_mark);
            const right_res = try self.branchAndBound(
                tab,
                all_constraints,
                compact_to_ext,
                n_user_vars,
                next_proof_idx + 1,
                depth + 1,
                nodes_explored,
            );
            switch (right_res) {
                .sat => |m| {
                    left_node.deinit(self.allocator);
                    return .{ .sat = m };
                },
                .unsat => |n| break :blk n,
            }
        };
        errdefer right_node.deinit(self.allocator);

        const left_ptr = try self.allocator.create(PresburgerNode);
        errdefer self.allocator.destroy(left_ptr);
        left_ptr.* = left_node;

        const right_ptr = try self.allocator.create(PresburgerNode);
        errdefer self.allocator.destroy(right_ptr);
        right_ptr.* = right_node;

        return .{
            .unsat = .{
                .branch_split = .{
                    .var_id = ext_var_id,
                    .split_val = split_val,
                    .left = left_ptr,
                    .right = right_ptr,
                },
            },
        };
    }

    /// Implication check: checks whether current constraints imply `lhs <= rhs`.
    /// Returns `.unsat` (with verified proof) when implication holds, or `.sat` (counterexample) when it fails.
    pub fn checkImpliesLe(self: *LiaSolver, terms: []const Term, rhs: i128) Error!Result {
        // Negation of `sum <= rhs` over Z is `sum >= rhs + 1`, i.e., `-sum <= -(rhs + 1)`.
        const plus_one = expr.checkedAdd(rhs, 1) orelse return error.Overflow;
        try self.addGe(terms, plus_one);
        defer {
            const popped = self.ineqs.pop().?;
            self.allocator.free(popped.terms);
        }
        return self.solve();
    }

    /// Pure exact rational Simplex feasibility solver (`QF_LRA`, zero integer branch-and-bound).
    /// Returns `out[0..num_out_vars]` (`Rat` values for external var IDs `0..num_out_vars-1`) if feasible, or `null` if infeasible.
    pub fn solveRational(self: *const LiaSolver, num_out_vars: u32) Error!?[]Rat {
        var ext_to_compact: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        defer ext_to_compact.deinit(self.allocator);
        var compact_to_ext: std.ArrayList(u32) = .empty;
        defer compact_to_ext.deinit(self.allocator);

        for (self.ineqs.items) |c| {
            if (c.terms.len == 0 and c.rhs < 0) return null;
            for (c.terms) |t| try registerVar(self.allocator, &ext_to_compact, &compact_to_ext, t.var_id);
        }
        std.mem.sort(u32, compact_to_ext.items, {}, std.sort.asc(u32));
        for (compact_to_ext.items, 0..) |ext_id, c_idx| {
            try ext_to_compact.put(self.allocator, ext_id, @intCast(c_idx));
        }
        const n_vars: u32 = @intCast(compact_to_ext.items.len);
        var tab = try SimplexTableau.init(self.allocator, n_vars);
        defer tab.deinit();

        for (self.ineqs.items, 0..) |c, idx| {
            if (c.terms.len == 0) continue;
            const remapped = try remapTerms(self.allocator, c.terms, &ext_to_compact);
            defer self.allocator.free(remapped);
            try tab.addRow(remapped, c.rhs, @intCast(idx));
        }
        switch (try tab.checkFeasible(self.max_pivots)) {
            .unsat => |weights| {
                self.allocator.free(weights);
                return null;
            },
            .feasible => {},
        }
        const out = try self.allocator.alloc(Rat, num_out_vars);
        for (0..num_out_vars) |i| {
            if (ext_to_compact.get(@intCast(i))) |c_idx| {
                out[i] = tab.vals.items[c_idx];
            } else {
                out[i] = Rat.zero;
            }
        }
        return out;
    }
};

/// Exact Fourier-Motzkin linear elimination of `elim_var_id` from a list of linear inequalities.
/// Caller owns the returned slice and every `terms` slice inside it (free via `freeEliminated`).
pub fn fourierMotzkinElim(
    allocator: Allocator,
    constraints: []const LinearConstraint,
    elim_var_id: u32,
) Error![]OwnedLinear {
    var pos: std.ArrayList(struct { c: LinearConstraint, coeff: i128 }) = .empty;
    defer pos.deinit(allocator);
    var neg: std.ArrayList(struct { c: LinearConstraint, coeff: i128 }) = .empty;
    defer neg.deinit(allocator);
    var out: std.ArrayList(OwnedLinear) = .empty;
    errdefer {
        for (out.items) |item| allocator.free(item.terms);
        out.deinit(allocator);
    }

    for (constraints) |c| {
        var coeff: i128 = 0;
        for (c.terms) |t| {
            if (t.var_id == elim_var_id) {
                coeff = expr.checkedAdd(coeff, t.coeff) orelse return error.Overflow;
            }
        }
        if (coeff > 0) {
            try pos.append(allocator, .{ .c = c, .coeff = coeff });
        } else if (coeff < 0) {
            try neg.append(allocator, .{ .c = c, .coeff = -coeff });
        } else {
            const copy = try canonicalizeTerms(allocator, c.terms, 1);
            errdefer allocator.free(copy);
            try out.append(allocator, .{ .terms = copy, .rhs = c.rhs });
        }
    }

    for (pos.items) |p| {
        for (neg.items) |n| {
            const g = expr.gcdU128(expr.absU128(p.coeff), expr.absU128(n.coeff));
            const g_i128: i128 = @intCast(g);
            const wp = @divExact(n.coeff, g_i128);
            const wn = @divExact(p.coeff, g_i128);

            const r1 = expr.checkedMul(wp, p.c.rhs) orelse return error.Overflow;
            const r2 = expr.checkedMul(wn, n.c.rhs) orelse return error.Overflow;
            const new_rhs = expr.checkedAdd(r1, r2) orelse return error.Overflow;

            var combined: std.ArrayList(Term) = .empty;
            defer combined.deinit(allocator);
            for (p.c.terms) |t| {
                if (t.var_id == elim_var_id) continue;
                const sc = expr.checkedMul(wp, t.coeff) orelse return error.Overflow;
                try combined.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
            }
            for (n.c.terms) |t| {
                if (t.var_id == elim_var_id) continue;
                const sc = expr.checkedMul(wn, t.coeff) orelse return error.Overflow;
                try combined.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
            }
            const canon = try canonicalizeTerms(allocator, combined.items, 1);
            errdefer allocator.free(canon);
            try out.append(allocator, .{ .terms = canon, .rhs = new_rhs });
        }
    }

    return out.toOwnedSlice(allocator);
}

pub fn freeEliminated(allocator: Allocator, list: []OwnedLinear) void {
    for (list) |item| allocator.free(item.terms);
    allocator.free(list);
}

fn pickFractionalVar(tab: *const SimplexTableau) ?u32 {
    var best_var: ?u32 = null;
    var best_dist_num: i256 = std.math.maxInt(i256);
    var best_dist_den: i256 = 1;

    var v_idx: u32 = 0;
    while (v_idx < tab.num_orig_vars) : (v_idx += 1) {
        const val = tab.vals.items[v_idx];
        if (val.isInt()) continue;
        // Distance from 1/2: |2 * frac - 1| = |2 * (num - floor*den) - den| / (2*den)
        const fl = val.floorInt();
        const frac_num: i256 = @as(i256, val.num) - @as(i256, fl) * @as(i256, val.den);
        var dist_num: i256 = 2 * frac_num - @as(i256, val.den);
        if (dist_num < 0) dist_num = -dist_num;
        const dist_den: i256 = 2 * @as(i256, val.den);
        if (best_var == null or dist_num * best_dist_den < best_dist_num * dist_den) {
            best_var = v_idx;
            best_dist_num = dist_num;
            best_dist_den = dist_den;
        }
    }
    return best_var;
}

fn extractModel(allocator: Allocator, tab: *const SimplexTableau, user_ext_ids: []const u32) Allocator.Error!Model {
    var model: Model = .{ .allocator = allocator };
    errdefer model.deinit();
    for (user_ext_ids, 0..) |ext_id, c_idx| {
        const r = tab.vals.items[c_idx];
        std.debug.assert(r.isInt());
        try model.values.put(allocator, ext_id, r.num);
    }
    return model;
}

fn registerVar(
    allocator: Allocator,
    map: *std.AutoHashMapUnmanaged(u32, u32),
    list: *std.ArrayList(u32),
    ext_id: u32,
) Allocator.Error!void {
    if (map.contains(ext_id)) return;
    try map.put(allocator, ext_id, @intCast(list.items.len));
    errdefer _ = map.remove(ext_id);
    try list.append(allocator, ext_id);
}

fn remapTerms(
    allocator: Allocator,
    terms: []const Term,
    ext_to_compact: *const std.AutoHashMapUnmanaged(u32, u32),
) Allocator.Error![]Term {
    const out = try allocator.alloc(Term, terms.len);
    for (terms, 0..) |t, idx| {
        out[idx] = .{ .var_id = ext_to_compact.get(t.var_id).?, .coeff = t.coeff };
    }
    return out;
}

fn canonicalizeTerms(allocator: Allocator, terms: []const Term, scale: i128) Error![]Term {
    var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
    defer acc.deinit(allocator);
    for (terms) |t| {
        if (t.coeff == 0) continue;
        const sc = expr.checkedMul(t.coeff, scale) orelse return error.Overflow;
        const e = try acc.getOrPut(allocator, t.var_id);
        if (!e.found_existing) {
            e.value_ptr.* = sc;
        } else {
            e.value_ptr.* = expr.checkedAdd(e.value_ptr.*, sc) orelse return error.Overflow;
        }
    }
    var count: usize = 0;
    var it = acc.iterator();
    while (it.next()) |e| if (e.value_ptr.* != 0) {
        count += 1;
    };
    const out = try allocator.alloc(Term, count);
    var idx: usize = 0;
    var it2 = acc.iterator();
    while (it2.next()) |e| if (e.value_ptr.* != 0) {
        out[idx] = .{ .var_id = e.key_ptr.*, .coeff = e.value_ptr.* };
        idx += 1;
    };
    std.mem.sort(Term, out, {}, struct {
        fn lessThan(_: void, a: Term, b: Term) bool {
            return a.var_id < b.var_id;
        }
    }.lessThan);
    return out;
}

fn extractAffineFromExpr(
    allocator: Allocator,
    arena: *const expr.ExprArena,
    id: expr.ExprId,
    scale: i128,
    terms: *std.ArrayList(Term),
    constant: *i128,
) Error!bool {
    if (scale == 0) return true;
    switch (arena.node(id)) {
        .int_const => |c| {
            const sc = expr.checkedMul(c, scale) orelse return error.Overflow;
            constant.* = expr.checkedAdd(constant.*, sc) orelse return error.Overflow;
            return true;
        },
        .int_var => |vid| {
            try terms.append(allocator, .{ .var_id = vid, .coeff = scale });
            return true;
        },
        .affine => |r| {
            const sc = expr.checkedMul(r.constant, scale) orelse return error.Overflow;
            constant.* = expr.checkedAdd(constant.*, sc) orelse return error.Overflow;
            for (arena.affineSlice(r)) |t| {
                const tc = expr.checkedMul(t.coeff, scale) orelse return error.Overflow;
                try terms.append(allocator, .{ .var_id = t.var_id, .coeff = tc });
            }
            return true;
        },
        .add => |bin| return (try extractAffineFromExpr(allocator, arena, bin.lhs, scale, terms, constant)) and
            (try extractAffineFromExpr(allocator, arena, bin.rhs, scale, terms, constant)),
        .sub => |bin| {
            const neg_scale = expr.checkedSub(0, scale) orelse return error.Overflow;
            return (try extractAffineFromExpr(allocator, arena, bin.lhs, scale, terms, constant)) and
                (try extractAffineFromExpr(allocator, arena, bin.rhs, neg_scale, terms, constant));
        },
        .mul => |bin| {
            const nl = arena.node(bin.lhs);
            const nr = arena.node(bin.rhs);
            if (nl == .int_const) {
                const ns = expr.checkedMul(nl.int_const, scale) orelse return error.Overflow;
                return extractAffineFromExpr(allocator, arena, bin.rhs, ns, terms, constant);
            }
            if (nr == .int_const) {
                const ns = expr.checkedMul(nr.int_const, scale) orelse return error.Overflow;
                return extractAffineFromExpr(allocator, arena, bin.lhs, ns, terms, constant);
            }
            return false;
        },
        else => return false,
    }
}

fn freeCuttingSteps(allocator: Allocator, list: *std.ArrayList(CuttingPlaneStep)) void {
    for (list.items) |st| {
        if (st == .farkas_combine) allocator.free(st.farkas_combine);
    }
    list.deinit(allocator);
}
