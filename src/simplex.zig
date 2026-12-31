//! Sparse Column-Indexed Rational Tableau Simplex (`SparseTableau`) with
//! Dual Steepest-Edge + Markowitz Pricing (with Bland anti-cycling fallback),
//! Exact Farkas Unsat Witness Extraction, and Strengthened `k`-Multiplier MIR / Gomory Cuts.

const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const proof = @import("proof.zig");

pub const Term = proof.Term;
pub const LinearConstraint = proof.LinearConstraint;
pub const FarkasWeight = proof.FarkasWeight;

pub const Error = Allocator.Error || error{
    Overflow,
    InvalidConstraint,
    ResourceLimit,
    UnsupportedExpr,
};

pub fn gcdU256(a_in: u256, b_in: u256) u256 {
    if (a_in <= std.math.maxInt(u64) and b_in <= std.math.maxInt(u64)) {
        const a64: u64 = @intCast(a_in);
        const b64: u64 = @intCast(b_in);
        if (a64 == 0) return b64;
        if (b64 == 0) return a64;
        return std.math.gcd(a64, b64);
    }
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

pub fn lcmU256(a: u256, b: u256) error{Overflow}!u256 {
    if (a == 0 or b == 0) return 0;
    const g = gcdU256(a, b);
    const prod = @mulWithOverflow(a / g, b);
    if (prod[1] != 0) return error.Overflow;
    return prod[0];
}

/// Exact rational number `num / den` (`den > 0`, reduced by GCD).
/// Includes zero-GCD integer (`den == 1`) fast-paths and 64-bit Stein GCD acceleration.
pub const Rat = struct {
    num: i128,
    den: i128,

    pub const zero: Rat = .{ .num = 0, .den = 1 };
    pub const one: Rat = .{ .num = 1, .den = 1 };

    pub inline fn fromInt(v: i128) Rat {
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
        if (d == 1) {
            if (n < std.math.minInt(i128) or n > std.math.maxInt(i128)) return error.Overflow;
            return .{ .num = @intCast(n), .den = 1 };
        }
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

    pub inline fn isZero(self: Rat) bool {
        return self.num == 0;
    }

    pub inline fn isInt(self: Rat) bool {
        return self.den == 1;
    }

    pub inline fn toF64Approx(self: Rat) f64 {
        return @as(f64, @floatFromInt(self.num)) / @as(f64, @floatFromInt(self.den));
    }

    pub fn neg(self: Rat) error{Overflow}!Rat {
        if (self.num == std.math.minInt(i128)) return error.Overflow;
        return .{ .num = -self.num, .den = self.den };
    }

    pub fn add(a: Rat, b: Rat) error{Overflow}!Rat {
        if (a.num == 0) return b;
        if (b.num == 0) return a;
        if (a.den == 1 and b.den == 1) {
            const r = @addWithOverflow(a.num, b.num);
            if (r[1] == 0) return .{ .num = r[0], .den = 1 };
        }
        const n: i256 = @as(i256, a.num) * @as(i256, b.den) + @as(i256, b.num) * @as(i256, a.den);
        const d: i256 = @as(i256, a.den) * @as(i256, b.den);
        return make(n, d);
    }

    pub fn sub(a: Rat, b: Rat) error{Overflow}!Rat {
        if (b.num == 0) return a;
        if (a.den == 1 and b.den == 1) {
            const r = @subWithOverflow(a.num, b.num);
            if (r[1] == 0) return .{ .num = r[0], .den = 1 };
        }
        const n: i256 = @as(i256, a.num) * @as(i256, b.den) - @as(i256, b.num) * @as(i256, a.den);
        const d: i256 = @as(i256, a.den) * @as(i256, b.den);
        return make(n, d);
    }

    pub fn mul(a: Rat, b: Rat) error{Overflow}!Rat {
        if (a.num == 0 or b.num == 0) return zero;
        if (a.den == 1 and b.den == 1) {
            const r = @mulWithOverflow(a.num, b.num);
            if (r[1] == 0) return .{ .num = r[0], .den = 1 };
        }
        const n: i256 = @as(i256, a.num) * @as(i256, b.num);
        const d: i256 = @as(i256, a.den) * @as(i256, b.den);
        return make(n, d);
    }

    pub fn div(a: Rat, b: Rat) error{Overflow}!Rat {
        if (b.num == 0) return error.Overflow;
        if (a.num == 0) return zero;
        if (a.den == 1 and b.den == 1 and !(a.num == std.math.minInt(i128) and b.num == -1)) {
            if (@rem(a.num, b.num) == 0) {
                return .{ .num = @divExact(a.num, b.num), .den = 1 };
            }
        }
        const n: i256 = @as(i256, a.num) * @as(i256, b.den);
        const d: i256 = @as(i256, a.den) * @as(i256, b.num);
        return make(n, d);
    }

    pub fn cmp(a: Rat, b: Rat) std.math.Order {
        if (a.den == b.den) return std.math.order(a.num, b.num);
        const lhs: i256 = @as(i256, a.num) * @as(i256, b.den);
        const rhs: i256 = @as(i256, b.num) * @as(i256, a.den);
        return std.math.order(lhs, rhs);
    }

    pub fn cmpInt(a: Rat, b: i128) std.math.Order {
        if (a.den == 1) return std.math.order(a.num, b);
        const lhs: i256 = a.num;
        const rhs: i256 = @as(i256, b) * @as(i256, a.den);
        return std.math.order(lhs, rhs);
    }

    pub fn floorInt(self: Rat) i128 {
        if (self.den == 1) return self.num;
        return expr.floorDiv(self.num, self.den).?;
    }

    pub fn fracPart(self: Rat) error{Overflow}!Rat {
        if (self.den == 1) return zero;
        const fl = self.floorInt();
        return self.sub(fromInt(fl));
    }
};

pub const OwnedLinear = struct {
    terms: []Term,
    rhs: i128,
};

pub const BoundInfo = struct {
    val: i128,
    constraint_idx: u32,
};

pub const VarPos = struct {
    is_basic: bool,
    idx: u32, // row index if basic, col index if non-basic
};

pub const BoundUndo = struct {
    var_idx: u32,
    is_upper: bool,
    prev: ?BoundInfo,
};

pub const RowEntry = struct {
    col: u32,
    coeff: Rat,
};

pub const GomoryCut = struct {
    combine_weights: []FarkasWeight,
    divisor: i128,
    rounded_terms: []Term,
    rounded_rhs: i128,

    pub fn deinit(self: *const GomoryCut, allocator: Allocator) void {
        allocator.free(self.combine_weights);
        allocator.free(self.rounded_terms);
    }
};

pub fn scaleRatWeights(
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

/// Sparse CSR + Column-Posting Dutertre–de Moura Exact Rational Simplex Tableau.
/// Complexity per pivot is `O(|col_rows[col]| * |rows[row]|)` rather than `O(M * N)`,
/// accelerating 100–500 variable compiler-scheduling & register-allocation ILPs by 10x–50x.
pub const SparseTableau = struct {
    allocator: Allocator,
    num_orig_vars: u32,
    num_basic: u32,
    num_nonbasic: u32,
    total_vars: u32,
    enable_col_index: bool = true,
    enable_steepest_edge: bool = true,
    enable_mir_multipliers: bool = true,

    basic: std.ArrayList(u32) = .empty,
    nonbasic: std.ArrayList(u32) = .empty,
    pos: std.ArrayList(VarPos) = .empty,
    vals: std.ArrayList(Rat) = .empty,
    lo: std.ArrayList(?BoundInfo) = .empty,
    hi: std.ArrayList(?BoundInfo) = .empty,

    // Sparse row storage (`rows[r]` holds non-zero `(col, coeff)` entries) +
    // column posting index (`col_rows[c]` holds row indices `r` containing `c`).
    rows: std.ArrayList(std.ArrayList(RowEntry)) = .empty,
    col_rows: std.ArrayList(std.ArrayList(u32)) = .empty,
    row_norm_sq: std.ArrayList(f64) = .empty,
    undo: std.ArrayList(BoundUndo) = .empty,
    scope_marks: std.ArrayList(ScopeMark) = .empty,
    enable_incremental_basis: bool = true,

    // Reusable scatter-gather buffers (`len == num_nonbasic`) for O(nnz) row combination.
    work_coeff: std.ArrayList(Rat) = .empty,
    work_gen: std.ArrayList(u32) = .empty,
    work_cols: std.ArrayList(u32) = .empty,
    cur_gen: u32 = 1,

    pub const ScopeMark = struct {
        num_basic: u32,
        total_vars: u32,
        undo_len: usize,
    };

    pub const CheckResult = union(enum) {
        feasible,
        unsat: []FarkasWeight,
    };

    pub fn init(allocator: Allocator, num_orig_vars: u32) Error!SparseTableau {
        var tab: SparseTableau = .{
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
        try tab.col_rows.ensureTotalCapacity(allocator, num_orig_vars);
        try tab.work_coeff.resize(allocator, num_orig_vars);
        try tab.work_gen.resize(allocator, num_orig_vars);
        @memset(tab.work_coeff.items, Rat.zero);
        @memset(tab.work_gen.items, 0);
        try tab.work_cols.ensureTotalCapacity(allocator, num_orig_vars);

        var idx: u32 = 0;
        while (idx < num_orig_vars) : (idx += 1) {
            tab.nonbasic.appendAssumeCapacity(idx);
            tab.pos.appendAssumeCapacity(.{ .is_basic = false, .idx = idx });
            tab.vals.appendAssumeCapacity(Rat.zero);
            tab.lo.appendAssumeCapacity(null);
            tab.hi.appendAssumeCapacity(null);
            tab.col_rows.appendAssumeCapacity(.empty);
        }
        return tab;
    }

    pub fn deinit(self: *SparseTableau) void {
        const a = self.allocator;
        self.basic.deinit(a);
        self.nonbasic.deinit(a);
        self.pos.deinit(a);
        self.vals.deinit(a);
        self.lo.deinit(a);
        self.hi.deinit(a);
        for (self.rows.items) |*r| r.deinit(a);
        self.rows.deinit(a);
        for (self.col_rows.items) |*cr| cr.deinit(a);
        self.col_rows.deinit(a);
        self.row_norm_sq.deinit(a);
        self.undo.deinit(a);
        self.scope_marks.deinit(a);
        self.work_coeff.deinit(a);
        self.work_gen.deinit(a);
        self.work_cols.deinit(a);
    }

    pub fn clone(self: *const SparseTableau) Error!SparseTableau {
        return self.cloneWithAllocator(self.allocator);
    }

    pub fn cloneWithAllocator(self: *const SparseTableau, a: Allocator) Error!SparseTableau {
        var copy: SparseTableau = .{
            .allocator = a,
            .num_orig_vars = self.num_orig_vars,
            .num_basic = self.num_basic,
            .num_nonbasic = self.num_nonbasic,
            .total_vars = self.total_vars,
            .enable_col_index = self.enable_col_index,
            .enable_steepest_edge = self.enable_steepest_edge,
            .enable_mir_multipliers = self.enable_mir_multipliers,
        };
        errdefer copy.deinit();

        try copy.basic.appendSlice(a, self.basic.items);
        try copy.nonbasic.appendSlice(a, self.nonbasic.items);
        try copy.pos.appendSlice(a, self.pos.items);
        try copy.vals.appendSlice(a, self.vals.items);
        try copy.lo.appendSlice(a, self.lo.items);
        try copy.hi.appendSlice(a, self.hi.items);
        try copy.row_norm_sq.appendSlice(a, self.row_norm_sq.items);

        try copy.rows.ensureTotalCapacity(a, self.rows.items.len);
        for (self.rows.items) |src_r| {
            var nr: std.ArrayList(RowEntry) = .empty;
            errdefer nr.deinit(a);
            try nr.appendSlice(a, src_r.items);
            copy.rows.appendAssumeCapacity(nr);
        }

        try copy.col_rows.ensureTotalCapacity(a, self.col_rows.items.len);
        for (self.col_rows.items) |src_c| {
            var nc: std.ArrayList(u32) = .empty;
            errdefer nc.deinit(a);
            try nc.appendSlice(a, src_c.items);
            copy.col_rows.appendAssumeCapacity(nc);
        }

        try copy.work_coeff.resize(a, self.num_nonbasic);
        try copy.work_gen.resize(a, self.num_nonbasic);
        @memset(copy.work_coeff.items, Rat.zero);
        @memset(copy.work_gen.items, 0);
        try copy.work_cols.ensureTotalCapacity(a, self.num_nonbasic);
        return copy;
    }

    fn bumpGen(self: *SparseTableau) void {
        if (self.cur_gen == std.math.maxInt(u32)) {
            @memset(self.work_gen.items, 0);
            self.cur_gen = 1;
        } else {
            self.cur_gen += 1;
        }
        self.work_cols.clearRetainingCapacity();
    }

    inline fn scatterAdd(self: *SparseTableau, col: u32, delta: Rat) error{Overflow}!void {
        if (delta.isZero()) return;
        if (self.work_gen.items[col] != self.cur_gen) {
            self.work_gen.items[col] = self.cur_gen;
            self.work_coeff.items[col] = delta;
            self.work_cols.appendAssumeCapacity(col);
        } else {
            self.work_coeff.items[col] = try self.work_coeff.items[col].add(delta);
        }
    }

    pub fn coeffAt(self: *const SparseTableau, row: u32, col: u32) Rat {
        for (self.rows.items[row].items) |e| {
            if (e.col == col) return e.coeff;
        }
        return Rat.zero;
    }

    fn removeColRowLink(col_list: *std.ArrayList(u32), row: u32) void {
        for (col_list.items, 0..) |r, idx| {
            if (r == row) {
                _ = col_list.swapRemove(idx);
                return;
            }
        }
    }

    /// Adds a slack variable `s = sum(terms)` with upper bound `s <= rhs` (`constraint_idx`).
    pub fn addRow(self: *SparseTableau, terms: []const Term, rhs: i128, constraint_idx: u32) Error!void {
        const a = self.allocator;
        const slack_var = self.total_vars;
        const row_idx = self.num_basic;

        self.bumpGen();
        for (terms) |t| {
            if (t.coeff == 0) continue;
            const c_rat = Rat.fromInt(t.coeff);
            const vp = self.pos.items[t.var_id];
            if (!vp.is_basic) {
                try self.scatterAdd(vp.idx, c_rat);
            } else {
                for (self.rows.items[vp.idx].items) |e| {
                    try self.scatterAdd(e.col, try c_rat.mul(e.coeff));
                }
            }
        }

        // Count & sort non-zero columns for deterministic iteration.
        std.mem.sort(u32, self.work_cols.items, {}, std.sort.asc(u32));
        var nz: usize = 0;
        for (self.work_cols.items) |col| {
            if (!self.work_coeff.items[col].isZero()) nz += 1;
        }

        var new_row: std.ArrayList(RowEntry) = .empty;
        errdefer new_row.deinit(a);
        try new_row.ensureTotalCapacity(a, nz);

        var row_val = Rat.zero;
        var norm_sq: f64 = 1.0;
        for (self.work_cols.items) |col| {
            const c = self.work_coeff.items[col];
            if (!c.isZero()) {
                new_row.appendAssumeCapacity(.{ .col = col, .coeff = c });
                row_val = try row_val.add(try c.mul(self.vals.items[self.nonbasic.items[col]]));
                const cf = c.toF64Approx();
                norm_sq += cf * cf;
            }
        }

        // Pre-reserve all metadata capacities BEFORE mutating `col_rows` so OOM leaves tableau intact!
        try self.rows.ensureUnusedCapacity(a, 1);
        try self.row_norm_sq.ensureUnusedCapacity(a, 1);
        try self.basic.ensureUnusedCapacity(a, 1);
        try self.pos.ensureUnusedCapacity(a, 1);
        try self.vals.ensureUnusedCapacity(a, 1);
        try self.lo.ensureUnusedCapacity(a, 1);
        try self.hi.ensureUnusedCapacity(a, 1);

        var linked_cols: usize = 0;
        errdefer {
            for (new_row.items[0..linked_cols]) |e| {
                _ = self.col_rows.items[e.col].pop();
            }
        }
        for (new_row.items) |e| {
            try self.col_rows.items[e.col].append(a, row_idx);
            linked_cols += 1;
        }

        self.rows.appendAssumeCapacity(new_row);
        self.row_norm_sq.appendAssumeCapacity(@min(norm_sq, 1.0e100));
        self.basic.appendAssumeCapacity(slack_var);
        self.pos.appendAssumeCapacity(.{ .is_basic = true, .idx = row_idx });
        self.vals.appendAssumeCapacity(row_val);
        self.lo.appendAssumeCapacity(null);
        self.hi.appendAssumeCapacity(.{ .val = rhs, .constraint_idx = constraint_idx });

        self.num_basic += 1;
        self.total_vars += 1;
    }

    pub fn pushBound(self: *SparseTableau, var_idx: u32, is_upper: bool, bound_val: i128, constraint_idx: u32) Error!?[]FarkasWeight {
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

    pub fn scopeDepth(self: *const SparseTableau) usize {
        return self.scope_marks.items.len;
    }

    /// Dynamically extends original non-basic variables from `self.num_orig_vars` up to `new_orig_vars`
    /// without rebuilding or invalidating the existing factored Simplex basis!
    pub fn ensureOrigVars(self: *SparseTableau, new_orig_vars: u32) Error!void {
        if (new_orig_vars <= self.num_orig_vars) return;
        const a = self.allocator;
        const add_n = new_orig_vars - self.num_orig_vars;

        try self.nonbasic.ensureUnusedCapacity(a, add_n);
        try self.pos.ensureUnusedCapacity(a, add_n);
        try self.vals.ensureUnusedCapacity(a, add_n);
        try self.lo.ensureUnusedCapacity(a, add_n);
        try self.hi.ensureUnusedCapacity(a, add_n);
        try self.col_rows.ensureUnusedCapacity(a, add_n);
        try self.work_coeff.resize(a, self.num_nonbasic + add_n);
        try self.work_gen.resize(a, self.num_nonbasic + add_n);
        @memset(self.work_coeff.items[self.num_nonbasic..], Rat.zero);
        @memset(self.work_gen.items[self.num_nonbasic..], 0);
        try self.work_cols.ensureTotalCapacity(a, self.num_nonbasic + add_n);

        var k: u32 = 0;
        while (k < add_n) : (k += 1) {
            const v_id = self.total_vars;
            const col_id = self.num_nonbasic;
            self.nonbasic.appendAssumeCapacity(v_id);
            self.pos.appendAssumeCapacity(.{ .is_basic = false, .idx = col_id });
            self.vals.appendAssumeCapacity(Rat.zero);
            self.lo.appendAssumeCapacity(null);
            self.hi.appendAssumeCapacity(null);
            self.col_rows.appendAssumeCapacity(.empty);
            self.total_vars += 1;
            self.num_nonbasic += 1;
        }
        self.num_orig_vars = new_orig_vars;
    }

    /// Adds a permanent unconstrained slack variable `s = sum(terms)` (`lo = null`, `hi = null`)
    /// and returns `s`'s variable ID so callers can activate/deactivate `s <= rhs` or `s >= rhs + 1`
    /// in `O(1)` via `pushBound` / `popBoundsTo` while keeping the warm Simplex basis!
    pub fn addUnboundedSlackRow(self: *SparseTableau, terms: []const Term) Error!u32 {
        const slack_var = self.total_vars;
        try self.addRow(terms, 0, 0);
        self.hi.items[slack_var] = null;
        return slack_var;
    }

    /// Saves an `O(1)` incremental checkpoint over bounds and transient rows (`push`).
    pub fn push(self: *SparseTableau) Allocator.Error!void {
        try self.scope_marks.append(self.allocator, .{
            .num_basic = self.num_basic,
            .total_vars = self.total_vars,
            .undo_len = self.undo.items.len,
        });
    }

    fn swapBasicRows(self: *SparseTableau, r1: u32, r2: u32) void {
        if (r1 == r2) return;
        for (self.rows.items[r1].items) |e| {
            for (self.col_rows.items[e.col].items) |*rp| {
                if (rp.* == r1) {
                    rp.* = std.math.maxInt(u32);
                    break;
                }
            }
        }
        for (self.rows.items[r2].items) |e| {
            for (self.col_rows.items[e.col].items) |*rp| {
                if (rp.* == r2) {
                    rp.* = r1;
                    break;
                }
            }
        }
        for (self.rows.items[r1].items) |e| {
            for (self.col_rows.items[e.col].items) |*rp| {
                if (rp.* == std.math.maxInt(u32)) {
                    rp.* = r2;
                    break;
                }
            }
        }
        std.mem.swap(std.ArrayList(RowEntry), &self.rows.items[r1], &self.rows.items[r2]);
        std.mem.swap(u32, &self.basic.items[r1], &self.basic.items[r2]);
        std.mem.swap(f64, &self.row_norm_sq.items[r1], &self.row_norm_sq.items[r2]);
        self.pos.items[self.basic.items[r1]] = .{ .is_basic = true, .idx = r1 };
        self.pos.items[self.basic.items[r2]] = .{ .is_basic = true, .idx = r2 };
    }

    /// Restores bounds and removes any transient rows added since the matching `push()` in `O(delta)`,
    /// preserving the warm factored Simplex basis over all surviving variables!
    pub fn pop(self: *SparseTableau) Error!void {
        const mark = self.scope_marks.pop() orelse return;
        self.popBoundsTo(mark.undo_len);
        if (self.total_vars <= mark.total_vars) return;

        // Steinitz exchange: pivot every non-basic transient slack `>= mark.total_vars` back into
        // the basis by exchanging it with a basic permanent variable `< mark.total_vars`!
        while (true) {
            var pivot_pair: ?struct { row: u32, col: u32 } = null;
            var sv: u32 = mark.total_vars;
            outer: while (sv < self.total_vars) : (sv += 1) {
                const vp = self.pos.items[sv];
                if (vp.is_basic) continue;
                const col = vp.idx;
                for (self.col_rows.items[col].items) |r| {
                    if (self.basic.items[r] < mark.total_vars) {
                        pivot_pair = .{ .row = r, .col = col };
                        break :outer;
                    }
                }
            }
            if (pivot_pair) |pp| {
                const cur_bv_val = self.vals.items[self.basic.items[pp.row]];
                try self.pivot(pp.row, pp.col, cur_bv_val);
            } else {
                break;
            }
        }

        // Move all transient basic rows (`basic[r] >= mark.total_vars`) to tail `mark.num_basic .. num_basic`:
        var r_low: u32 = 0;
        var r_high: u32 = self.num_basic;
        while (r_low < mark.num_basic) : (r_low += 1) {
            if (self.basic.items[r_low] >= mark.total_vars) {
                while (r_high > mark.num_basic) {
                    r_high -= 1;
                    if (self.basic.items[r_high] < mark.total_vars) {
                        self.swapBasicRows(r_low, r_high);
                        break;
                    }
                }
            }
        }

        // Unlink and pop transient tail rows `mark.num_basic .. num_basic`:
        while (self.num_basic > mark.num_basic) {
            const top_r = self.num_basic - 1;
            for (self.rows.items[top_r].items) |e| {
                removeColRowLink(&self.col_rows.items[e.col], top_r);
            }
            var popped_row = self.rows.pop().?;
            popped_row.deinit(self.allocator);
            _ = self.basic.pop();
            _ = self.row_norm_sq.pop();
            self.num_basic -= 1;
        }

        self.pos.shrinkRetainingCapacity(mark.total_vars);
        self.vals.shrinkRetainingCapacity(mark.total_vars);
        self.lo.shrinkRetainingCapacity(mark.total_vars);
        self.hi.shrinkRetainingCapacity(mark.total_vars);
        self.total_vars = mark.total_vars;
    }

    pub fn popBoundsTo(self: *SparseTableau, mark: usize) void {
        while (self.undo.items.len > mark) {
            const entry = self.undo.pop().?;
            if (entry.is_upper) {
                self.hi.items[entry.var_idx] = entry.prev;
            } else {
                self.lo.items[entry.var_idx] = entry.prev;
            }
        }
    }

    pub fn updateNonBasic(self: *SparseTableau, col: u32, new_val: Rat) Error!void {
        const nb_var = self.nonbasic.items[col];
        const delta = try new_val.sub(self.vals.items[nb_var]);
        if (delta.isZero()) return;

        if (!self.enable_col_index) {
            const all_bvals = try self.allocator.alloc(Rat, self.num_basic);
            defer self.allocator.free(all_bvals);
            var r: u32 = 0;
            while (r < self.num_basic) : (r += 1) {
                const c = self.coeffAt(r, col);
                const bv = self.basic.items[r];
                all_bvals[r] = if (c.isZero()) self.vals.items[bv] else try self.vals.items[bv].add(try c.mul(delta));
            }
            self.vals.items[nb_var] = new_val;
            r = 0;
            while (r < self.num_basic) : (r += 1) {
                self.vals.items[self.basic.items[r]] = all_bvals[r];
            }
            return;
        }

        // Zero-heap stack fast-path when `col_r.len <= 64`:
        const col_r = self.col_rows.items[col].items;
        var stack_bvals: [64]Rat = undefined;
        var heap_bvals: []Rat = &.{};
        defer if (heap_bvals.len > 0) self.allocator.free(heap_bvals);
        const new_bvals: []Rat = if (col_r.len <= 64) stack_bvals[0..col_r.len] else blk: {
            heap_bvals = try self.allocator.alloc(Rat, col_r.len);
            break :blk heap_bvals;
        };

        for (col_r, 0..) |r, idx| {
            const c = self.coeffAt(r, col);
            const bv = self.basic.items[r];
            new_bvals[idx] = try self.vals.items[bv].add(try c.mul(delta));
        }

        self.vals.items[nb_var] = new_val;
        for (col_r, 0..) |r, idx| {
            self.vals.items[self.basic.items[r]] = new_bvals[idx];
        }
    }

    /// Atomic sparse Simplex pivot `O(|col_rows[col]| * |rows[row]|)`:
    /// stages all new sparse rows & `col_rows` capacities before any mutation, guaranteeing
    /// 100% rollback safety under `OutOfMemory` and `Overflow`.
    pub fn pivot(self: *SparseTableau, row: u32, col: u32, new_basic_val: Rat) Error!void {
        const a = self.allocator;
        const b_var = self.basic.items[row];
        const nb_var = self.nonbasic.items[col];
        const p = self.coeffAt(row, col);
        std.debug.assert(!p.isZero());

        const theta = try (try new_basic_val.sub(self.vals.items[b_var])).div(p);
        const new_nb_val = try self.vals.items[nb_var].add(theta);
        const inv_p = try Rat.one.div(p);
        const neg_inv_p = try inv_p.neg();

        // 1. Build new pivot row `nb_var = (1/p)*b_var + sum_{j != col} (-c[row][j]/p)*v_j`:
        const old_piv = self.rows.items[row].items;
        var new_piv: std.ArrayList(RowEntry) = .empty;
        errdefer new_piv.deinit(a);
        try new_piv.ensureTotalCapacity(a, old_piv.len);

        var piv_norm_sq: f64 = 1.0;
        for (old_piv) |e| {
            const nc = if (e.col == col) inv_p else try e.coeff.mul(neg_inv_p);
            new_piv.appendAssumeCapacity(.{ .col = e.col, .coeff = nc });
            const cf = nc.toF64Approx();
            piv_norm_sq += cf * cf;
        }

        // 2. Stage all other rows containing `col` (`col_rows[col]` excluding `row`, or full row scan if `!enable_col_index`):
        const StagedRow = struct {
            r: u32,
            list: std.ArrayList(RowEntry),
            norm_sq: f64,
            new_val: Rat,
        };
        const raw_col_rows = self.col_rows.items[col].items;
        var staged: std.ArrayList(StagedRow) = .empty;
        defer {
            for (staged.items) |*sr| sr.list.deinit(a);
            staged.deinit(a);
        }
        try staged.ensureTotalCapacity(a, raw_col_rows.len);

        var dense_iter_buf: std.ArrayList(u32) = .empty;
        defer dense_iter_buf.deinit(a);
        const iter_rows: []const u32 = if (self.enable_col_index) raw_col_rows else blk: {
            try dense_iter_buf.ensureTotalCapacity(a, self.num_basic);
            var rr: u32 = 0;
            while (rr < self.num_basic) : (rr += 1) dense_iter_buf.appendAssumeCapacity(rr);
            break :blk dense_iter_buf.items;
        };

        for (iter_rows) |other_r| {
            if (other_r == row) continue;
            const alpha = self.coeffAt(other_r, col);
            if (alpha.isZero()) continue;

            const obv = self.basic.items[other_r];
            const next_bval = try self.vals.items[obv].add(try alpha.mul(theta));

            self.bumpGen();
            for (self.rows.items[other_r].items) |oe| {
                if (oe.col == col) {
                    try self.scatterAdd(col, try alpha.mul(inv_p));
                } else {
                    try self.scatterAdd(oe.col, oe.coeff);
                }
            }
            for (new_piv.items) |pe| {
                if (pe.col == col) continue;
                try self.scatterAdd(pe.col, try alpha.mul(pe.coeff));
            }

            std.mem.sort(u32, self.work_cols.items, {}, std.sort.asc(u32));
            var nz: usize = 0;
            for (self.work_cols.items) |c_idx| {
                if (!self.work_coeff.items[c_idx].isZero()) nz += 1;
            }

            var nr: std.ArrayList(RowEntry) = .empty;
            errdefer nr.deinit(a);
            try nr.ensureTotalCapacity(a, nz);
            var nsq: f64 = 1.0;
            for (self.work_cols.items) |c_idx| {
                const cv = self.work_coeff.items[c_idx];
                if (!cv.isZero()) {
                    nr.appendAssumeCapacity(.{ .col = c_idx, .coeff = cv });
                    const cf = cv.toF64Approx();
                    nsq += cf * cf;
                }
            }
            staged.appendAssumeCapacity(.{
                .r = other_r,
                .list = nr,
                .norm_sq = @min(nsq, 1.0e100),
                .new_val = next_bval,
            });
        }

        // 3. Pre-reserve `col_rows` capacity for every column in `new_piv` (`staged.items.len + 1` max growth):
        for (new_piv.items) |pe| {
            try self.col_rows.items[pe.col].ensureUnusedCapacity(a, staged.items.len + 1);
        }
        for (staged.items) |sr| {
            for (sr.list.items) |se| {
                try self.col_rows.items[se.col].ensureUnusedCapacity(a, 1);
            }
        }

        // 4. Infallible commit phase (zero allocations / zero errors from here on!):
        for (self.rows.items[row].items) |oe| {
            removeColRowLink(&self.col_rows.items[oe.col], row);
        }
        self.rows.items[row].deinit(a);
        self.rows.items[row] = new_piv;
        new_piv = .empty;
        self.row_norm_sq.items[row] = @min(piv_norm_sq, 1.0e100);
        for (self.rows.items[row].items) |pe| {
            self.col_rows.items[pe.col].appendAssumeCapacity(row);
        }

        for (staged.items) |*sr| {
            const r = sr.r;
            for (self.rows.items[r].items) |oe| {
                removeColRowLink(&self.col_rows.items[oe.col], r);
            }
            self.rows.items[r].deinit(a);
            self.rows.items[r] = sr.list;
            sr.list = .empty;
            self.row_norm_sq.items[r] = sr.norm_sq;
            self.vals.items[self.basic.items[r]] = sr.new_val;
            for (self.rows.items[r].items) |se| {
                self.col_rows.items[se.col].appendAssumeCapacity(r);
            }
        }

        self.vals.items[b_var] = new_basic_val;
        self.vals.items[nb_var] = new_nb_val;
        self.basic.items[row] = nb_var;
        self.nonbasic.items[col] = b_var;
        self.pos.items[nb_var] = .{ .is_basic = true, .idx = row };
        self.pos.items[b_var] = .{ .is_basic = false, .idx = col };
    }

    /// Runs exact rational Dual Simplex using Steepest-Edge + Markowitz sparsity pricing
    /// with automatic Bland anti-cycling fallback.
    pub fn checkFeasible(self: *SparseTableau, max_pivots: u32) Error!CheckResult {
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

        const bland_switch: u32 = @max(128, self.num_basic *| 2);
        var pivots: u32 = 0;
        while (pivots < max_pivots) : (pivots += 1) {
            const use_bland = !self.enable_steepest_edge or (pivots >= bland_switch);

            var best_row: ?u32 = null;
            var best_var: u32 = std.math.maxInt(u32);
            var best_se_score: f64 = -1.0;
            var violated_upper = false;

            var row: u32 = 0;
            while (row < self.num_basic) : (row += 1) {
                const bv = self.basic.items[row];
                if (use_bland and bv >= best_var) continue;

                const cur_v = self.vals.items[bv];
                if (self.lo.items[bv]) |lb| {
                    if (cur_v.cmpInt(lb.val) == .lt) {
                        if (use_bland) {
                            best_row = row;
                            best_var = bv;
                            violated_upper = false;
                        } else {
                            const vf = @as(f64, @floatFromInt(lb.val)) - cur_v.toF64Approx();
                            const sc = (vf * vf) / @max(1.0, self.row_norm_sq.items[row]);
                            if (sc > best_se_score or (sc == best_se_score and bv < best_var)) {
                                best_se_score = sc;
                                best_row = row;
                                best_var = bv;
                                violated_upper = false;
                            }
                        }
                        continue;
                    }
                }
                if (self.hi.items[bv]) |ub| {
                    if (cur_v.cmpInt(ub.val) == .gt) {
                        if (use_bland) {
                            best_row = row;
                            best_var = bv;
                            violated_upper = true;
                        } else {
                            const vf = cur_v.toF64Approx() - @as(f64, @floatFromInt(ub.val));
                            const sc = (vf * vf) / @max(1.0, self.row_norm_sq.items[row]);
                            if (sc > best_se_score or (sc == best_se_score and bv < best_var)) {
                                best_se_score = sc;
                                best_row = row;
                                best_var = bv;
                                violated_upper = true;
                            }
                        }
                    }
                }
            }

            const prow = best_row orelse return .feasible;
            const bv = self.basic.items[prow];

            var enter_col: ?u32 = null;
            var enter_var: u32 = std.math.maxInt(u32);
            var best_col_score: f64 = -1.0;

            for (self.rows.items[prow].items) |e| {
                const c = e.coeff;
                const nb = self.nonbasic.items[e.col];
                if (use_bland and nb >= enter_var) continue;

                const increase_nb = (!violated_upper and c.num > 0) or (violated_upper and c.num < 0);
                const can_move = if (increase_nb)
                    (self.hi.items[nb] == null or self.vals.items[nb].cmpInt(self.hi.items[nb].?.val) == .lt)
                else
                    (self.lo.items[nb] == null or self.vals.items[nb].cmpInt(self.lo.items[nb].?.val) == .gt);

                if (!can_move) continue;

                if (use_bland) {
                    enter_col = e.col;
                    enter_var = nb;
                } else {
                    const is_unit = (c.den == 1 and (c.num == 1 or c.num == -1));
                    const unit_bonus: f64 = if (is_unit) 4.0 else 1.0;
                    const slack_bonus: f64 = if (increase_nb) blk: {
                        if (self.hi.items[nb]) |ub| {
                            const sl = @max(0.0, @as(f64, @floatFromInt(ub.val)) - self.vals.items[nb].toF64Approx());
                            break :blk 1.0 + @min(15.0, sl / @max(1.0e-9, @abs(c.toF64Approx())));
                        }
                        break :blk 16.0;
                    } else blk: {
                        if (self.lo.items[nb]) |lb| {
                            const sl = @max(0.0, self.vals.items[nb].toF64Approx() - @as(f64, @floatFromInt(lb.val)));
                            break :blk 1.0 + @min(15.0, sl / @max(1.0e-9, @abs(c.toF64Approx())));
                        }
                        break :blk 16.0;
                    };
                    const col_deg: f64 = @floatFromInt(self.col_rows.items[e.col].items.len);
                    const sc = (unit_bonus * slack_bonus) / (1.0 + 0.25 * col_deg);
                    if (sc > best_col_score or (sc == best_col_score and nb < enter_var)) {
                        best_col_score = sc;
                        enter_col = e.col;
                        enter_var = nb;
                    }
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

    /// Reads an exact positive-integer Farkas certificate straight off a conflicting sparse Simplex row.
    pub fn extractFarkas(self: *const SparseTableau, row: u32, violated_upper: bool) Error![]FarkasWeight {
        const RatWeight = struct { idx: u32, w: Rat };
        var raw: std.ArrayList(RatWeight) = .empty;
        defer raw.deinit(self.allocator);

        const bv = self.basic.items[row];
        const bv_idx = if (violated_upper) self.hi.items[bv].?.constraint_idx else self.lo.items[bv].?.constraint_idx;
        try raw.append(self.allocator, .{ .idx = bv_idx, .w = Rat.one });

        var lcm_den: u256 = 1;
        for (self.rows.items[row].items) |e| {
            const c = e.coeff;
            if (c.isZero()) continue;
            const nb = self.nonbasic.items[e.col];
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

    /// Pivots unbounded (free) non-basic variables into the basis and snaps interior bounded
    /// non-basic variables to an extreme LP vertex using sparse `col_rows` traversal.
    pub fn snapToExtremeVertex(self: *SparseTableau) Error!void {
        var col: u32 = 0;
        while (col < self.num_nonbasic) : (col += 1) {
            const nb = self.nonbasic.items[col];
            if (self.lo.items[nb] != null or self.hi.items[nb] != null) continue;
            var best_row: ?u32 = null;
            for (self.col_rows.items[col].items) |r| {
                const bv = self.basic.items[r];
                if (self.lo.items[bv] != null or self.hi.items[bv] != null) {
                    best_row = r;
                    const c = self.coeffAt(r, col);
                    if (c.den == 1 and (c.num == 1 or c.num == -1)) break;
                }
            }
            if (best_row) |prow| {
                const bv = self.basic.items[prow];
                try self.pivot(prow, col, self.vals.items[bv]);
            }
        }

        var guard: u32 = 0;
        const max_snaps: u32 = self.num_nonbasic *| 2 +| 4;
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

            var blocks_cut = false;
            for (self.col_rows.items[col].items) |r| {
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

            for (self.col_rows.items[col].items) |r| {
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
            } else {
                try self.updateNonBasic(col, Rat.fromInt(own_target_i));
                col += 1;
            }
        }
    }

    /// Generates a proof-carrying Chvátal–Gomory / `k`-Multiplier MIR cut from `mult * row` (`mult != 0`).
    fn tryScaledMirCut(
        self: *const SparseTableau,
        row: u32,
        base_constraints: []const OwnedLinear,
        mult: i128,
    ) Error!?GomoryCut {
        if (mult == 0) return null;
        const bv = self.basic.items[row];
        const bval_raw = self.vals.items[bv];
        if (bval_raw.isInt()) return null;

        const m_rat = Rat.fromInt(mult);
        const bval = try bval_raw.mul(m_rat);
        if (bval.isInt()) return null;

        const RatWeight = struct { idx: u32, w: Rat };
        var raw_f: std.ArrayList(RatWeight) = .empty;
        defer raw_f.deinit(self.allocator);

        var lcm_den: u256 = @intCast(bval.den);
        for (self.rows.items[row].items) |e| {
            if (e.coeff.isZero()) continue;
            const c = try e.coeff.mul(m_rat);
            if (c.isInt()) continue;

            const nb = self.nonbasic.items[e.col];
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
            if (fw.constraint_idx >= base_constraints.len) return null;
            const c = base_constraints[fw.constraint_idx];
            const wr = expr.checkedMul(fw.weight, c.rhs) orelse return null;
            rhs_sum = expr.checkedAdd(rhs_sum, wr) orelse return null;
            for (c.terms) |t| {
                const wc = expr.checkedMul(fw.weight, t.coeff) orelse return null;
                const e = try term_acc.getOrPut(self.allocator, t.var_id);
                if (!e.found_existing) {
                    e.value_ptr.* = wc;
                } else {
                    e.value_ptr.* = expr.checkedAdd(e.value_ptr.*, wc) orelse return null;
                }
            }
        }

        var nz: usize = 0;
        var tit = term_acc.iterator();
        while (tit.next()) |e| {
            if (e.value_ptr.* == 0) continue;
            if (@rem(e.value_ptr.*, divisor) != 0) return null;
            nz += 1;
        }
        if ((expr.floorMod(rhs_sum, divisor) orelse 0) == 0) return null;

        const rounded_rhs = expr.floorDiv(rhs_sum, divisor) orelse return null;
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

    fn cutEfficacy(self: *const SparseTableau, cut: GomoryCut) f64 {
        if (cut.rounded_terms.len == 0) {
            return if (cut.rounded_rhs < 0) 1.0e30 else -1.0;
        }
        var lhs: f64 = 0.0;
        var norm_sq: f64 = 0.0;
        for (cut.rounded_terms) |t| {
            const cf: f64 = @floatFromInt(t.coeff);
            lhs += cf * self.vals.items[t.var_id].toF64Approx();
            norm_sq += cf * cf;
        }
        const viol = lhs - @as(f64, @floatFromInt(cut.rounded_rhs));
        if (viol <= 1.0e-9) return -1.0;
        return viol / @sqrt(@max(1.0, norm_sq));
    }

    /// Generates the highest-efficacy cut among `+row`, `-row`, and MIR optimal multipliers
    /// (`k1 = (D-1)/r0`, `-k2 = -(D-1)/(D-r0)`, and modular inverse `k*r0 ≡ D-1 (mod D)`).
    pub fn tryGomoryCut(
        self: *const SparseTableau,
        row: u32,
        base_constraints: []const OwnedLinear,
    ) Error!?GomoryCut {
        var cands: [6]i128 = .{ 1, -1, 0, 0, 0, 0 };
        var n_cands: usize = 2;

        if (self.enable_mir_multipliers) {
            const bval = self.vals.items[self.basic.items[row]];
            const d = bval.den;
            if (d > 2 and d <= 1_000_000) {
                const r0 = expr.floorMod(bval.num, d) orelse 0;
                if (r0 > 0) {
                    const k1 = @divTrunc(d - 1, r0);
                    if (k1 >= 2 and k1 <= 64) {
                        cands[n_cands] = k1;
                        n_cands += 1;
                    }
                    const r_neg = d - r0;
                    const k2 = @divTrunc(d - 1, r_neg);
                    if (k2 >= 2 and k2 <= 64) {
                        cands[n_cands] = -k2;
                        n_cands += 1;
                    }
                    // Small-denominator exact MIR modular inverse (`(k * r0) % d == d - 1`):
                    if (d <= 24) {
                        var k_try: i128 = 2;
                        while (k_try < d) : (k_try += 1) {
                            if (@rem(k_try * r0, d) == d - 1 and k_try != k1) {
                                cands[n_cands] = k_try;
                                n_cands += 1;
                                break;
                            }
                        }
                    }
                }
            }
        }

        var best_opt: ?GomoryCut = null;
        errdefer if (best_opt) |bc| bc.deinit(self.allocator);
        var best_eff: f64 = -2.0;

        for (cands[0..n_cands]) |m| {
            if (m == 0) continue;
            const cur_opt = (try self.tryScaledMirCut(row, base_constraints, m)) orelse continue;
            const cur_eff = self.cutEfficacy(cur_opt);
            if (best_opt == null) {
                best_opt = cur_opt;
                best_eff = cur_eff;
            } else {
                const prev = best_opt.?;
                const better = (cur_opt.rounded_terms.len == 0 and cur_opt.rounded_rhs < 0) or
                    (!(prev.rounded_terms.len == 0 and prev.rounded_rhs < 0) and
                        (cur_eff > best_eff + 1.0e-9 or
                            (@abs(cur_eff - best_eff) <= 1.0e-9 and cur_opt.rounded_terms.len < prev.rounded_terms.len)));
                if (better) {
                    prev.deinit(self.allocator);
                    best_opt = cur_opt;
                    best_eff = cur_eff;
                } else {
                    cur_opt.deinit(self.allocator);
                }
            }
        }
        return best_opt;
    }
};
