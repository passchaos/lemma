const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const proof = @import("proof.zig");
const simplex = @import("simplex.zig");
const rat_simplex = @import("rational_simplex.zig");

pub const Term = proof.Term;
pub const LinearConstraint = proof.LinearConstraint;
pub const DivConstraint = proof.DivConstraint;
pub const ProofCertificate = proof.ProofCertificate;
pub const PresburgerNode = proof.PresburgerNode;
pub const CuttingPlaneStep = proof.CuttingPlaneStep;
pub const FarkasWeight = proof.FarkasWeight;
pub const Error = simplex.Error;
pub const Rat = simplex.Rat;

const OwnedLinear = simplex.OwnedLinear;
const SimplexTableau = simplex.SparseTableau;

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

/// Presburger / Linear Integer Arithmetic Feasibility & Implication Solver.
/// Combines Sparse Column-Indexed Rational Simplex (`SparseTableau`), Steepest-Edge Pricing,
/// Watch-Indexed FBBT, MIR / Chvatal-Gomory / Hermite Cuts, and Branch-and-Bound,
/// emitting verifiable `ProofCertificate`s on UNSAT.
pub const LiaSolver = struct {
    allocator: Allocator,
    ineqs: std.ArrayList(OwnedLinear) = .empty,
    divs: std.ArrayList(OwnedDiv) = .empty,
    max_pivots: u32 = 65536,
    max_branch_nodes: u32 = 4096,
    enable_cutting_planes: bool = true,
    enable_sparse_pricing: bool = true,
    enable_watch_fbbt: bool = true,
    enable_mir_cuts: bool = true,
    scope_marks: std.ArrayList(ScopeMark) = .empty,
    inc_rat: ?rat_simplex.RationalSimplex = null,
    inc_rat_synced_ineqs: usize = 0,

    const ScopeMark = struct {
        ineqs_len: usize,
        divs_len: usize,
        has_inc_rat: bool,
    };

    pub fn init(allocator: Allocator) LiaSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *LiaSolver) void {
        if (self.inc_rat) |*ir| ir.deinit();
        self.inc_rat = null;
        self.scope_marks.deinit(self.allocator);
        for (self.ineqs.items) |c| self.allocator.free(c.terms);
        self.ineqs.deinit(self.allocator);
        for (self.divs.items) |d| self.allocator.free(d.terms);
        self.divs.deinit(self.allocator);
    }

    pub fn reset(self: *LiaSolver) void {
        if (self.inc_rat) |*ir| ir.deinit();
        self.inc_rat = null;
        self.inc_rat_synced_ineqs = 0;
        self.scope_marks.clearRetainingCapacity();
        for (self.ineqs.items) |c| self.allocator.free(c.terms);
        self.ineqs.clearRetainingCapacity();
        for (self.divs.items) |d| self.allocator.free(d.terms);
        self.divs.clearRetainingCapacity();
    }

    /// Saves an incremental assertion scope (`push()`), preserving the warm exact-rational
    /// Dual Simplex basis across repeated `push`/`addLe`/`solveRationalIncremental`/`pop` cycles!
    pub fn push(self: *LiaSolver) Allocator.Error!void {
        if (self.inc_rat != null) {
            try self.syncIncRat();
            try self.inc_rat.?.push();
        }
        errdefer if (self.inc_rat) |*ir| ir.pop();
        try self.scope_marks.append(self.allocator, .{
            .ineqs_len = self.ineqs.items.len,
            .divs_len = self.divs.items.len,
            .has_inc_rat = self.inc_rat != null,
        });
    }

    /// Restores the most recent incremental scope (`pop()`), unwinding bounds & preserving the warm basis.
    pub fn pop(self: *LiaSolver) void {
        const mark = self.scope_marks.pop() orelse return;
        while (self.ineqs.items.len > mark.ineqs_len) {
            const c = self.ineqs.pop().?;
            self.allocator.free(c.terms);
        }
        while (self.divs.items.len > mark.divs_len) {
            const d = self.divs.pop().?;
            self.allocator.free(d.terms);
        }
        if (self.inc_rat) |*ir| {
            if (!mark.has_inc_rat) {
                ir.deinit();
                self.inc_rat = null;
                self.inc_rat_synced_ineqs = 0;
            } else {
                ir.pop();
                if (self.inc_rat_synced_ineqs > mark.ineqs_len) {
                    self.inc_rat_synced_ineqs = mark.ineqs_len;
                }
            }
        }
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
            var owns_pos = true;
            errdefer if (owns_pos) self.allocator.free(pos_terms);
            for (d.terms, 0..) |t, idx| {
                pos_terms[idx] = .{ .var_id = ext_to_compact.get(t.var_id).?, .coeff = t.coeff };
            }
            pos_terms[d.terms.len] = .{ .var_id = q_compact, .coeff = neg_d };
            try all_constraints.append(self.allocator, .{ .terms = pos_terms, .rhs = neg_c });
            owns_pos = false;

            const neg_terms = try self.allocator.alloc(Term, d.terms.len + 1);
            var owns_neg = true;
            errdefer if (owns_neg) self.allocator.free(neg_terms);
            for (d.terms, 0..) |t, idx| {
                const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
                neg_terms[idx] = .{ .var_id = ext_to_compact.get(t.var_id).?, .coeff = nc };
            }
            neg_terms[d.terms.len] = .{ .var_id = q_compact, .coeff = d.divisor };
            try all_constraints.append(self.allocator, .{ .terms = neg_terms, .rhs = d.constant });
            owns_neg = false;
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
                return self.wrapUnsat(base_count, eq_unsat_weights, &prelude_steps);
            }
        }

        // 5. Build initial Sparse Simplex tableau:
        //    First load unit bounds (`x <= ub` / `-x <= -lb`), run Watch-Indexed FBBT + Root Modular-Residual MIR
        //    BEFORE materializing tableau rows (`O(nnz)` zero-pivot root closure!), then load remaining rows!
        var tab = try SimplexTableau.init(self.allocator, n_total_orig);
        defer tab.deinit();
        tab.enable_col_index = self.enable_sparse_pricing;
        tab.enable_steepest_edge = self.enable_sparse_pricing;
        tab.enable_mir_multipliers = self.enable_mir_cuts;

        const init_row_limit = all_constraints.items.len;
        for (all_constraints.items[0..init_row_limit], 0..) |c, idx| {
            if (c.terms.len == 0) {
                if (c.rhs < 0) {
                    const w = try self.allocator.alloc(FarkasWeight, 1);
                    w[0] = .{ .constraint_idx = @intCast(idx), .weight = 1 };
                    return self.wrapUnsat(base_count, w, &prelude_steps);
                }
                continue;
            }
            if (self.enable_cutting_planes and c.terms.len == 1 and (c.terms[0].coeff == 1 or c.terms[0].coeff == -1)) {
                const v = c.terms[0].var_id;
                const is_upper = (c.terms[0].coeff == 1);
                const bval = if (is_upper) c.rhs else (expr.checkedSub(0, c.rhs) orelse return error.Overflow);
                if (try tab.pushBound(v, is_upper, bval, @intCast(idx))) |direct_farkas| {
                    return self.wrapUnsat(base_count, direct_farkas, &prelude_steps);
                }
            }
        }

        // 5a. Pre-tableau Root Modular-Residual MIR -> Watch-Indexed FBBT -> Post-FBBT Modular-Residual MIR!
        if (self.enable_cutting_planes and self.enable_watch_fbbt) {
            if (self.enable_mir_cuts) {
                const pre_mod = try self.deriveUnboundedGcdMirCuts(&tab, &all_constraints, &prelude_steps, false);
                if (pre_mod.unsat_weights) |uw| {
                    return self.wrapUnsat(base_count, uw, &prelude_steps);
                }
            }
            if (try self.tightenVarBoundsWithProof(&tab, &all_constraints, &prelude_steps, 16)) |bt_farkas| {
                return self.wrapUnsat(base_count, bt_farkas, &prelude_steps);
            }
            if (self.enable_mir_cuts) {
                const mod_cuts = try self.deriveUnboundedGcdMirCuts(&tab, &all_constraints, &prelude_steps, false);
                if (mod_cuts.unsat_weights) |uw| {
                    return self.wrapUnsat(base_count, uw, &prelude_steps);
                }
                if (mod_cuts.cuts_added > 0) {
                    if (try self.tightenVarBoundsWithProof(&tab, &all_constraints, &prelude_steps, 4)) |bt_farkas| {
                        return self.wrapUnsat(base_count, bt_farkas, &prelude_steps);
                    }
                }
            }
        }

        // 5b. Load all non-unit linear inequalities into SparseTableau CSR+CSC structures:
        for (all_constraints.items, 0..) |c, idx| {
            if (c.terms.len == 0) {
                if (c.rhs < 0) {
                    const w = try self.allocator.alloc(FarkasWeight, 1);
                    w[0] = .{ .constraint_idx = @intCast(idx), .weight = 1 };
                    return self.wrapUnsat(base_count, w, &prelude_steps);
                }
                continue;
            }
            if (self.enable_cutting_planes and c.terms.len == 1 and (c.terms[0].coeff == 1 or c.terms[0].coeff == -1)) {
                continue;
            }
            try tab.addRow(c.terms, c.rhs, @intCast(idx));
        }

        if (self.enable_cutting_planes and !self.enable_watch_fbbt) {
            if (try self.tightenVarBoundsWithProof(&tab, &all_constraints, &prelude_steps, 16)) |bt_farkas| {
                return self.wrapUnsat(base_count, bt_farkas, &prelude_steps);
            }
            if (self.enable_mir_cuts) {
                const mod_cuts = try self.deriveUnboundedGcdMirCuts(&tab, &all_constraints, &prelude_steps, true);
                if (mod_cuts.unsat_weights) |uw| {
                    return self.wrapUnsat(base_count, uw, &prelude_steps);
                }
            }
        }

        // 6. Multi-row MIR (`k`-MIR + `c-MIR`) & Gomory Mixed-Integer Cutting-Plane loop at root!
        const max_root_rounds: u32 = if (self.enable_cutting_planes) 32 else 0;
        var root_gomory: u32 = 0;
        while (root_gomory < max_root_rounds) : (root_gomory += 1) {
            switch (try tab.checkFeasible(self.max_pivots)) {
                .unsat => |weights| return self.wrapUnsat(base_count, weights, &prelude_steps),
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

            var total_cuts: u32 = 0;
            if (self.enable_mir_cuts) {
                const cmir = try self.deriveComplementedMirCuts(&tab, &all_constraints, &prelude_steps, 8);
                if (cmir.unsat_weights) |uw| {
                    return self.wrapUnsat(base_count, uw, &prelude_steps);
                }
                total_cuts += cmir.cuts_added;
            }

            const added = try self.emitGomoryCutBatch(&tab, &all_constraints, &prelude_steps, 4);
            if (added.unsat_weights) |uw| {
                return self.wrapUnsat(base_count, uw, &prelude_steps);
            }
            total_cuts += added.cuts_added;
            if (total_cuts == 0) break;

            if (try self.tightenVarBoundsWithProof(&tab, &all_constraints, &prelude_steps, 4)) |bt_farkas| {
                return self.wrapUnsat(base_count, bt_farkas, &prelude_steps);
            }
            if (self.enable_mir_cuts) {
                const mod_cuts = try self.deriveUnboundedGcdMirCuts(&tab, &all_constraints, &prelude_steps, true);
                if (mod_cuts.unsat_weights) |uw| {
                    return self.wrapUnsat(base_count, uw, &prelude_steps);
                }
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
    /// MIR / Chvátal–Gomory cuts into `all_constraints`, `steps`, and `tab`.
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

    /// Root Modular-Residual MIR Cut synthesizer:
    /// For rows containing unbounded variables with `d = gcd(|coeff(unbounded)|) >= 2`, complements
    /// ONLY residual terms (`a_j mod d != 0`) using tight bounds without citing divisible (`a_j mod d == 0`) variables!
    fn deriveUnboundedGcdMirCuts(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        add_rows_to_tab: bool,
    ) Error!struct { cuts_added: u32, unsat_weights: ?[]FarkasWeight } {
        var cuts_added: u32 = 0;
        const n_scan = all_constraints.items.len;
        var c_idx_usize: usize = 0;
        while (c_idx_usize < n_scan and cuts_added < 8) : (c_idx_usize += 1) {
            const c_idx: u32 = @intCast(c_idx_usize);
            const c = all_constraints.items[c_idx_usize];
            if (c.terms.len < 2 or c.terms.len > 128) continue;

            var g_unb: u128 = 0;
            var has_unb = false;
            var has_res = false;
            for (c.terms) |t| {
                if (tab.lo.items[t.var_id] == null or tab.hi.items[t.var_id] == null) {
                    has_unb = true;
                    g_unb = expr.gcdU128(g_unb, expr.absU128(t.coeff));
                }
            }
            if (!has_unb or g_unb < 2 or g_unb > 1_000_000_000) continue;
            const d: i128 = @intCast(g_unb);
            for (c.terms) |t| {
                if ((expr.floorMod(t.coeff, d) orelse 0) != 0) {
                    has_res = true;
                    break;
                }
            }
            if (!has_res) continue;

            var wmap: std.AutoHashMapUnmanaged(u32, i128) = .empty;
            defer wmap.deinit(self.allocator);
            try wmap.put(self.allocator, c_idx, 1);

            var comb_terms: std.AutoHashMapUnmanaged(u32, i128) = .empty;
            defer comb_terms.deinit(self.allocator);

            var comb_rhs: i128 = c.rhs;
            var valid = true;
            for (c.terms) |t| {
                const r_j = expr.floorMod(t.coeff, d) orelse {
                    valid = false;
                    break;
                };
                if (r_j == 0) {
                    try comb_terms.put(self.allocator, t.var_id, t.coeff);
                    continue;
                }
                // Prefer cancelling `t.coeff` directly (`lo` when `t.coeff > 0`, `hi` when `t.coeff < 0`):
                const hi_opt = tab.hi.items[t.var_id];
                const lo_opt = tab.lo.items[t.var_id];
                if (hi_opt == null and lo_opt == null) {
                    valid = false;
                    break;
                }
                const use_upper = if (t.coeff < 0) (hi_opt != null) else (lo_opt == null);
                if (use_upper) {
                    const ub = hi_opt.?;
                    const w_up = d - r_j;
                    const new_c = expr.checkedAdd(t.coeff, w_up) orelse {
                        valid = false;
                        break;
                    };
                    const rhs_add = expr.checkedMul(w_up, ub.val) orelse {
                        valid = false;
                        break;
                    };
                    comb_rhs = expr.checkedAdd(comb_rhs, rhs_add) orelse {
                        valid = false;
                        break;
                    };
                    try comb_terms.put(self.allocator, t.var_id, new_c);
                    const gop = try wmap.getOrPut(self.allocator, ub.constraint_idx);
                    if (!gop.found_existing) {
                        gop.value_ptr.* = w_up;
                    } else {
                        gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, w_up) orelse {
                            valid = false;
                            break;
                        };
                    }
                } else {
                    const lb = lo_opt.?;
                    const w_lo = r_j;
                    const new_c = expr.checkedSub(t.coeff, w_lo) orelse {
                        valid = false;
                        break;
                    };
                    const neg_lb = expr.checkedSub(0, lb.val) orelse {
                        valid = false;
                        break;
                    };
                    const rhs_add = expr.checkedMul(w_lo, neg_lb) orelse {
                        valid = false;
                        break;
                    };
                    comb_rhs = expr.checkedAdd(comb_rhs, rhs_add) orelse {
                        valid = false;
                        break;
                    };
                    try comb_terms.put(self.allocator, t.var_id, new_c);
                    const gop = try wmap.getOrPut(self.allocator, lb.constraint_idx);
                    if (!gop.found_existing) {
                        gop.value_ptr.* = w_lo;
                    } else {
                        gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, w_lo) orelse {
                            valid = false;
                            break;
                        };
                    }
                }
            }
            if (!valid) continue;
            if ((expr.floorMod(comb_rhs, d) orelse 0) == 0) continue;

            const rounded_rhs = expr.floorDiv(comb_rhs, d) orelse continue;
            var nz: usize = 0;
            var cit = comb_terms.iterator();
            while (cit.next()) |e| {
                if (e.value_ptr.* == 0) continue;
                if (@rem(e.value_ptr.*, d) != 0) {
                    valid = false;
                    break;
                }
                nz += 1;
            }
            if (!valid) continue;

            const rounded_terms = try self.allocator.alloc(Term, nz);
            var owns_rt = true;
            errdefer if (owns_rt) self.allocator.free(rounded_terms);
            var ti: usize = 0;
            var cit2 = comb_terms.iterator();
            while (cit2.next()) |e| {
                if (e.value_ptr.* != 0) {
                    rounded_terms[ti] = .{ .var_id = e.key_ptr.*, .coeff = @divExact(e.value_ptr.*, d) };
                    ti += 1;
                }
            }
            std.mem.sort(Term, rounded_terms, {}, struct {
                fn lt(_: void, a: Term, b: Term) bool {
                    return a.var_id < b.var_id;
                }
            }.lt);

            const fweights = try self.allocator.alloc(FarkasWeight, wmap.count());
            var owns_fw = true;
            errdefer if (owns_fw) self.allocator.free(fweights);
            var wi: usize = 0;
            var wit = wmap.iterator();
            while (wit.next()) |e| {
                fweights[wi] = .{ .constraint_idx = e.key_ptr.*, .weight = e.value_ptr.* };
                wi += 1;
            }
            std.mem.sort(FarkasWeight, fweights, {}, struct {
                fn lt(_: void, a: FarkasWeight, b: FarkasWeight) bool {
                    return a.constraint_idx < b.constraint_idx;
                }
            }.lt);

            const combine_idx: u32 = @intCast(all_constraints.items.len);
            const dummy_terms = try self.allocator.alloc(Term, 0);
            var owns_dm = true;
            errdefer if (owns_dm) self.allocator.free(dummy_terms);
            try all_constraints.append(self.allocator, .{ .terms = dummy_terms, .rhs = 0 });
            owns_dm = false;

            const rounded_idx: u32 = @intCast(all_constraints.items.len);
            try all_constraints.append(self.allocator, .{ .terms = rounded_terms, .rhs = rounded_rhs });
            owns_rt = false;

            try steps.append(self.allocator, .{ .farkas_combine = fweights });
            owns_fw = false;
            try steps.append(self.allocator, .{ .cg_round = .{ .source_idx = combine_idx, .divisor = d } });

            const r_terms = all_constraints.items[rounded_idx].terms;
            const r_rhs = all_constraints.items[rounded_idx].rhs;
            if (r_terms.len == 0 and r_rhs < 0) {
                const w = try self.allocator.alloc(FarkasWeight, 1);
                w[0] = .{ .constraint_idx = rounded_idx, .weight = 1 };
                return .{ .cuts_added = cuts_added + 1, .unsat_weights = w };
            }
            // Check direct opposite-row contradiction `r_terms + prev.terms == 0` with `r_rhs + prev.rhs < 0`!
            var opp_scan: usize = rounded_idx;
            while (opp_scan > 0) {
                opp_scan -= 1;
                const prev = all_constraints.items[opp_scan];
                if (prev.terms.len != r_terms.len) continue;
                const sum_rhs = expr.checkedAdd(r_rhs, prev.rhs) orelse continue;
                if (sum_rhs >= 0) continue;
                var is_opp = true;
                for (r_terms, prev.terms) |ta, tb| {
                    const sum_c = expr.checkedAdd(ta.coeff, tb.coeff) orelse {
                        is_opp = false;
                        break;
                    };
                    if (ta.var_id != tb.var_id or sum_c != 0) {
                        is_opp = false;
                        break;
                    }
                }
                if (is_opp) {
                    const w = try self.allocator.alloc(FarkasWeight, 2);
                    w[0] = .{ .constraint_idx = @intCast(opp_scan), .weight = 1 };
                    w[1] = .{ .constraint_idx = rounded_idx, .weight = 1 };
                    return .{ .cuts_added = cuts_added + 1, .unsat_weights = w };
                }
            }

            if (r_terms.len == 1 and (r_terms[0].coeff == 1 or r_terms[0].coeff == -1)) {
                const v = r_terms[0].var_id;
                const is_up = (r_terms[0].coeff == 1);
                const bval = if (is_up) r_rhs else (expr.checkedSub(0, r_rhs) orelse return error.Overflow);
                if (try tab.pushBound(v, is_up, bval, rounded_idx)) |direct_farkas| {
                    return .{ .cuts_added = cuts_added + 1, .unsat_weights = direct_farkas };
                }
            } else if (add_rows_to_tab) {
                try tab.addRow(r_terms, r_rhs, rounded_idx);
            }
            cuts_added += 1;
        }
        return .{ .cuts_added = cuts_added, .unsat_weights = null };
    }

    /// Marchand–Wolsey Bound-Complemented Mixed-Integer Rounding (`c-MIR`) cut synthesizer:
    /// complements residual variables `r_j = a_j mod d != 0` against whichever active variable bound
    /// (`lo[x_j]` vs `hi[x_j]`) minimizes LP slack at `tab.vals`, then rounds by `d` via `cg_round`.
    fn deriveComplementedMirCuts(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        max_cuts: u32,
    ) Error!struct { cuts_added: u32, unsat_weights: ?[]FarkasWeight } {
        var cuts_added: u32 = 0;
        const n_scan = all_constraints.items.len;
        var c_idx_usize: usize = 0;
        while (c_idx_usize < n_scan and cuts_added < max_cuts) : (c_idx_usize += 1) {
            const c_idx: u32 = @intCast(c_idx_usize);
            const c = all_constraints.items[c_idx_usize];
            if (c.terms.len < 2 or c.terms.len > 24) continue;

            for (c.terms, 0..) |piv_term, piv_k| {
                if (cuts_added >= max_cuts) break;
                const d_u = expr.absU128(piv_term.coeff);
                if (d_u < 2 or d_u > 1_000_000_000) continue;
                const d: i128 = @intCast(d_u);

                // Avoid testing duplicate `d` values within the same row.
                var dup_d = false;
                for (c.terms[0..piv_k]) |prev_t| {
                    if (expr.absU128(prev_t.coeff) == d_u) {
                        dup_d = true;
                        break;
                    }
                }
                if (dup_d) continue;

                var wmap: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                defer wmap.deinit(self.allocator);
                try wmap.put(self.allocator, c_idx, 1);

                var comb_terms: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                defer comb_terms.deinit(self.allocator);

                var comb_rhs: i128 = c.rhs;
                var valid = true;

                for (c.terms) |t| {
                    const r_j = expr.floorMod(t.coeff, d) orelse {
                        valid = false;
                        break;
                    };
                    if (r_j == 0) {
                        try comb_terms.put(self.allocator, t.var_id, t.coeff);
                        continue;
                    }
                    const w_up = d - r_j;
                    const w_lo = r_j;
                    const hi_opt = tab.hi.items[t.var_id];
                    const lo_opt = tab.lo.items[t.var_id];
                    if (hi_opt == null and lo_opt == null) {
                        valid = false;
                        break;
                    }

                    const cur_vf = tab.vals.items[t.var_id].toF64Approx();
                    const use_upper: bool = if (hi_opt != null and lo_opt != null) blk: {
                        const s_up = @as(f64, @floatFromInt(w_up)) * (@as(f64, @floatFromInt(hi_opt.?.val)) - cur_vf);
                        const s_lo = @as(f64, @floatFromInt(w_lo)) * (cur_vf - @as(f64, @floatFromInt(lo_opt.?.val)));
                        break :blk s_up <= s_lo;
                    } else (hi_opt != null);

                    if (use_upper) {
                        const ub = hi_opt.?;
                        const new_c = expr.checkedAdd(t.coeff, w_up) orelse {
                            valid = false;
                            break;
                        };
                        const rhs_add = expr.checkedMul(w_up, ub.val) orelse {
                            valid = false;
                            break;
                        };
                        comb_rhs = expr.checkedAdd(comb_rhs, rhs_add) orelse {
                            valid = false;
                            break;
                        };
                        try comb_terms.put(self.allocator, t.var_id, new_c);
                        const gop = try wmap.getOrPut(self.allocator, ub.constraint_idx);
                        if (!gop.found_existing) {
                            gop.value_ptr.* = w_up;
                        } else {
                            gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, w_up) orelse {
                                valid = false;
                                break;
                            };
                        }
                    } else {
                        const lb = lo_opt.?;
                        const new_c = expr.checkedSub(t.coeff, w_lo) orelse {
                            valid = false;
                            break;
                        };
                        const neg_lb = expr.checkedSub(0, lb.val) orelse {
                            valid = false;
                            break;
                        };
                        const rhs_add = expr.checkedMul(w_lo, neg_lb) orelse {
                            valid = false;
                            break;
                        };
                        comb_rhs = expr.checkedAdd(comb_rhs, rhs_add) orelse {
                            valid = false;
                            break;
                        };
                        try comb_terms.put(self.allocator, t.var_id, new_c);
                        const gop = try wmap.getOrPut(self.allocator, lb.constraint_idx);
                        if (!gop.found_existing) {
                            gop.value_ptr.* = w_lo;
                        } else {
                            gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, w_lo) orelse {
                                valid = false;
                                break;
                            };
                        }
                    }
                }
                if (!valid) continue;
                if ((expr.floorMod(comb_rhs, d) orelse 0) == 0) continue;

                const rounded_rhs = expr.floorDiv(comb_rhs, d) orelse continue;
                var nz: usize = 0;
                var lhs_f64: f64 = 0.0;
                var cit = comb_terms.iterator();
                while (cit.next()) |e| {
                    if (e.value_ptr.* == 0) continue;
                    if (@rem(e.value_ptr.*, d) != 0) {
                        valid = false;
                        break;
                    }
                    const q = @divExact(e.value_ptr.*, d);
                    lhs_f64 += @as(f64, @floatFromInt(q)) * tab.vals.items[e.key_ptr.*].toF64Approx();
                    nz += 1;
                }
                if (!valid) continue;

                const is_unsat_const = (nz == 0 and rounded_rhs < 0);
                const is_violated = lhs_f64 > @as(f64, @floatFromInt(rounded_rhs)) + 1.0e-7;
                if (!is_unsat_const and !is_violated) continue;

                const rounded_terms = try self.allocator.alloc(Term, nz);
                var owns_rt = true;
                errdefer if (owns_rt) self.allocator.free(rounded_terms);
                var ti: usize = 0;
                var cit2 = comb_terms.iterator();
                while (cit2.next()) |e| {
                    if (e.value_ptr.* != 0) {
                        rounded_terms[ti] = .{
                            .var_id = e.key_ptr.*,
                            .coeff = @divExact(e.value_ptr.*, d),
                        };
                        ti += 1;
                    }
                }
                std.mem.sort(Term, rounded_terms, {}, struct {
                    fn lt(_: void, a: Term, b: Term) bool {
                        return a.var_id < b.var_id;
                    }
                }.lt);

                const check_start = if (all_constraints.items.len > 32) all_constraints.items.len - 32 else 0;
                var is_dup = false;
                for (all_constraints.items[check_start..]) |prev_c| {
                    if (sameLinearRow(prev_c, .{ .terms = rounded_terms, .rhs = rounded_rhs })) {
                        is_dup = true;
                        break;
                    }
                }
                if (is_dup) {
                    self.allocator.free(rounded_terms);
                    owns_rt = false;
                    continue;
                }

                const fweights = try self.allocator.alloc(FarkasWeight, wmap.count());
                var owns_fw = true;
                errdefer if (owns_fw) self.allocator.free(fweights);
                var wi: usize = 0;
                var wit = wmap.iterator();
                while (wit.next()) |e| {
                    fweights[wi] = .{ .constraint_idx = e.key_ptr.*, .weight = e.value_ptr.* };
                    wi += 1;
                }
                std.mem.sort(FarkasWeight, fweights, {}, struct {
                    fn lt(_: void, a: FarkasWeight, b: FarkasWeight) bool {
                        return a.constraint_idx < b.constraint_idx;
                    }
                }.lt);

                const combine_idx: u32 = @intCast(all_constraints.items.len);
                const dummy_terms = try self.allocator.alloc(Term, 0);
                var owns_dm = true;
                errdefer if (owns_dm) self.allocator.free(dummy_terms);
                try all_constraints.append(self.allocator, .{ .terms = dummy_terms, .rhs = 0 });
                owns_dm = false;

                const rounded_idx: u32 = @intCast(all_constraints.items.len);
                try all_constraints.append(self.allocator, .{ .terms = rounded_terms, .rhs = rounded_rhs });
                owns_rt = false;

                try steps.append(self.allocator, .{ .farkas_combine = fweights });
                owns_fw = false;
                try steps.append(self.allocator, .{
                    .cg_round = .{ .source_idx = combine_idx, .divisor = d },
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
        }
        return .{ .cuts_added = cuts_added, .unsat_weights = null };
    }

    /// Watch-Indexed Incremental 2-Infinity FBBT (`a_i x_i <= rhs - sum_{j!=i} a_j bound(x_j)`),
    /// propagating implied integer bounds in `O(nnz)` along arbitrary-depth DAG schedules while
    /// emitting exact `farkas_combine` + `cg_round` steps into `all_constraints` & `steps`!
    fn tightenVarBoundsWithProof(
        self: *const LiaSolver,
        tab: *SimplexTableau,
        all_constraints: *std.ArrayList(OwnedLinear),
        steps: *std.ArrayList(CuttingPlaneStep),
        max_passes: u32,
    ) Error!?[]FarkasWeight {
        if (max_passes == 0 or tab.num_orig_vars == 0) return null;
        const n_init = all_constraints.items.len;
        if (n_init == 0) return null;

        var var_watches = try self.allocator.alloc(std.ArrayList(u32), tab.num_orig_vars);
        @memset(var_watches, .empty);
        defer {
            for (var_watches) |*vw| vw.deinit(self.allocator);
            self.allocator.free(var_watches);
        }

        var var_updates = try self.allocator.alloc(u8, tab.num_orig_vars);
        defer self.allocator.free(var_updates);
        @memset(var_updates, 0);

        var in_queue = try self.allocator.alloc(bool, n_init);
        defer self.allocator.free(in_queue);
        @memset(in_queue, false);

        var queue: std.ArrayList(u32) = .empty;
        defer queue.deinit(self.allocator);
        try queue.ensureTotalCapacity(self.allocator, n_init);

        const max_row_len: usize = if (self.enable_watch_fbbt) 64 else 16;
        for (0..n_init) |c_idx_usize| {
            const c = all_constraints.items[c_idx_usize];
            if (c.terms.len < 2 or c.terms.len > max_row_len) continue;
            const c_idx: u32 = @intCast(c_idx_usize);
            if (self.enable_watch_fbbt) {
                for (c.terms) |t| {
                    if (t.var_id < tab.num_orig_vars) {
                        try var_watches[t.var_id].append(self.allocator, c_idx);
                    }
                }
            }
            in_queue[c_idx_usize] = true;
            queue.appendAssumeCapacity(c_idx);
        }

        var contribs: [64]i128 = undefined;
        const max_visits: usize = if (self.enable_watch_fbbt)
            @min(@as(usize, 32768), @max(@as(usize, 256), n_init * @as(usize, max_passes) * 4))
        else
            n_init * 4;
        var q_head: usize = 0;
        var visits: usize = 0;

        while (q_head < queue.items.len and visits < max_visits) : ({
            q_head += 1;
            visits += 1;
        }) {
            const c_idx = queue.items[q_head];
            in_queue[c_idx] = false;
            const c = all_constraints.items[c_idx];
            const len = c.terms.len;
            if (len < 2 or len > 64) continue;

            // O(len) 2-infinity lower-activity scan:
            var sum_min: i128 = 0;
            var missing_count: u32 = 0;
            var missing_k: usize = 0;
            var sum_overflow = false;

            for (c.terms, 0..) |t, k| {
                if (t.coeff > 0) {
                    if (tab.lo.items[t.var_id]) |lb| {
                        if (expr.checkedMul(t.coeff, lb.val)) |prod| {
                            contribs[k] = prod;
                            if (expr.checkedAdd(sum_min, prod)) |ns| {
                                sum_min = ns;
                            } else {
                                sum_overflow = true;
                            }
                        } else {
                            missing_count += 1;
                            missing_k = k;
                        }
                    } else {
                        missing_count += 1;
                        missing_k = k;
                    }
                } else if (t.coeff < 0) {
                    if (tab.hi.items[t.var_id]) |ub| {
                        if (expr.checkedMul(t.coeff, ub.val)) |prod| {
                            contribs[k] = prod;
                            if (expr.checkedAdd(sum_min, prod)) |ns| {
                                sum_min = ns;
                            } else {
                                sum_overflow = true;
                            }
                        } else {
                            missing_count += 1;
                            missing_k = k;
                        }
                    } else {
                        missing_count += 1;
                        missing_k = k;
                    }
                } else {
                    contribs[k] = 0;
                }
                if (missing_count >= 2) break;
            }
            if (missing_count >= 2) continue;

            const start_k: usize = if (missing_count == 1) missing_k else 0;
            const end_k: usize = if (missing_count == 1) missing_k + 1 else len;

            for (start_k..end_k) |target_k| {
                const target = c.terms[target_k];
                const a_i = target.coeff;
                if (a_i == 0) continue;

                var adj_rhs: i128 = c.rhs;
                if (!sum_overflow) {
                    const other_sum = if (missing_count == 1)
                        sum_min
                    else
                        (expr.checkedSub(sum_min, contribs[target_k]) orelse continue);
                    adj_rhs = expr.checkedSub(c.rhs, other_sum) orelse continue;
                } else {
                    var can_bound = true;
                    for (c.terms, 0..) |other, j| {
                        if (j == target_k) continue;
                        const bval = if (other.coeff > 0)
                            (tab.lo.items[other.var_id] orelse {
                                can_bound = false;
                                break;
                            }).val
                        else
                            (tab.hi.items[other.var_id] orelse {
                                can_bound = false;
                                break;
                            }).val;
                        const prod = expr.checkedMul(other.coeff, bval) orelse {
                            can_bound = false;
                            break;
                        };
                        adj_rhs = expr.checkedSub(adj_rhs, prod) orelse {
                            can_bound = false;
                            break;
                        };
                    }
                    if (!can_bound) continue;
                }

                const abs_ai_u = expr.absU128(a_i);
                if (abs_ai_u == 0 or abs_ai_u > @as(u128, @intCast(std.math.maxInt(i128)))) continue;
                const abs_ai: i128 = @intCast(abs_ai_u);
                const rounded_rhs = expr.floorDiv(adj_rhs, abs_ai) orelse continue;

                if (target.var_id >= tab.num_orig_vars or var_updates[target.var_id] >= 6) continue;
                const is_upper = (a_i > 0);
                const new_bound_val: i128 = if (is_upper)
                    rounded_rhs
                else
                    (expr.checkedSub(0, rounded_rhs) orelse continue);
                if (new_bound_val < std.math.minInt(i64) or new_bound_val > std.math.maxInt(i64)) continue;

                if (is_upper) {
                    if (tab.hi.items[target.var_id]) |cur_ub| {
                        if (new_bound_val >= cur_ub.val) continue;
                    }
                } else {
                    if (tab.lo.items[target.var_id]) |cur_lb| {
                        if (new_bound_val <= cur_lb.val) continue;
                    }
                }

                var stack_fw: [65]FarkasWeight = undefined;
                stack_fw[0] = .{ .constraint_idx = c_idx, .weight = 1 };
                var fw_len: usize = 1;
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
                    var merged_existing = false;
                    for (stack_fw[0..fw_len]) |*existing_fw| {
                        if (existing_fw.constraint_idx == b_cidx) {
                            existing_fw.weight = expr.checkedAdd(existing_fw.weight, w_j) orelse {
                                weight_overflow = true;
                                break;
                            };
                            merged_existing = true;
                            break;
                        }
                    }
                    if (weight_overflow) break;
                    if (!merged_existing) {
                        stack_fw[fw_len] = .{ .constraint_idx = b_cidx, .weight = w_j };
                        fw_len += 1;
                    }
                }
                if (weight_overflow) continue;

                const fweights = try self.allocator.dupe(FarkasWeight, stack_fw[0..fw_len]);
                var owns_fw = true;
                errdefer if (owns_fw) self.allocator.free(fweights);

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

                var_updates[target.var_id] += 1;

                // Update our cached `sum_min` if `target` itself gained a tighter lower-activity bound,
                // and enqueue all watched rows on `target.var_id`!
                if (!sum_overflow and missing_count == 0) {
                    const new_contrib_opt: ?i128 = if (a_i > 0)
                        (if (tab.lo.items[target.var_id]) |lb| expr.checkedMul(a_i, lb.val) else null)
                    else
                        (if (tab.hi.items[target.var_id]) |ub| expr.checkedMul(a_i, ub.val) else null);
                    if (new_contrib_opt) |nc| {
                        if (expr.checkedSub(sum_min, contribs[target_k])) |base_s| {
                            if (expr.checkedAdd(base_s, nc)) |ns| {
                                contribs[target_k] = nc;
                                sum_min = ns;
                            } else sum_overflow = true;
                        } else sum_overflow = true;
                    }
                }
                if (target.var_id < tab.num_orig_vars) {
                    for (var_watches[target.var_id].items) |wc| {
                        if (!in_queue[wc]) {
                            try queue.append(self.allocator, wc);
                            in_queue[wc] = true;
                        }
                    }
                }
            }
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

    fn wrapUnsat(self: *const LiaSolver, base_count: usize, weights: []FarkasWeight, prelude_steps: *std.ArrayList(CuttingPlaneStep)) Error!Result {
        if (prelude_steps.items.len == 0) {
            return .{ .unsat = .{ .farkas = .{ .multipliers = weights } } };
        }
        errdefer self.allocator.free(weights);

        // Backward-cone slice `prelude_steps` from `weights` so unused FBBT/MIR derivations are pruned!
        if (self.enable_watch_fbbt or self.enable_mir_cuts) {
            const step_len = prelude_steps.items.len;
            var used = try self.allocator.alloc(bool, step_len);
            defer self.allocator.free(used);
            @memset(used, false);

            var remap = try self.allocator.alloc(u32, base_count + step_len);
            defer self.allocator.free(remap);

            for (weights) |fw| {
                if (fw.constraint_idx >= base_count and fw.constraint_idx < base_count + step_len) {
                    used[fw.constraint_idx - base_count] = true;
                }
            }
            var rev = step_len;
            while (rev > 0) {
                rev -= 1;
                if (!used[rev]) continue;
                switch (prelude_steps.items[rev]) {
                    .farkas_combine => |fws| {
                        for (fws) |fw| {
                            if (fw.constraint_idx >= base_count and fw.constraint_idx < base_count + step_len) {
                                used[fw.constraint_idx - base_count] = true;
                            }
                        }
                    },
                    .cg_round => |cg| {
                        if (cg.source_idx >= base_count and cg.source_idx < base_count + step_len) {
                            used[cg.source_idx - base_count] = true;
                        }
                    },
                }
            }

            for (0..base_count) |bi| remap[bi] = @intCast(bi);
            var write_k: usize = 0;
            for (0..step_len) |k| {
                if (used[k]) {
                    remap[base_count + k] = @intCast(base_count + write_k);
                    switch (prelude_steps.items[k]) {
                        .farkas_combine => |fws| {
                            for (@constCast(fws)) |*fw| fw.constraint_idx = remap[fw.constraint_idx];
                        },
                        .cg_round => |*cg| {
                            cg.source_idx = remap[cg.source_idx];
                        },
                    }
                    prelude_steps.items[write_k] = prelude_steps.items[k];
                    write_k += 1;
                } else {
                    if (prelude_steps.items[k] == .farkas_combine) {
                        self.allocator.free(prelude_steps.items[k].farkas_combine);
                    }
                }
            }
            prelude_steps.shrinkRetainingCapacity(write_k);
            for (weights) |*fw| fw.constraint_idx = remap[fw.constraint_idx];

            if (write_k == 0) {
                return .{ .unsat = .{ .farkas = .{ .multipliers = weights } } };
            }
        }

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
        tab.enable_steepest_edge = self.enable_sparse_pricing;

        for (self.ineqs.items, 0..) |c, idx| {
            if (c.terms.len == 0) continue;
            const remapped = try remapTerms(self.allocator, c.terms, &ext_to_compact);
            defer self.allocator.free(remapped);
            try tab.addRow(remapped, c.rhs, @intCast(idx));
        }
        const feas = tab.checkFeasible(self.max_pivots) catch |err| switch (err) {
            error.Overflow => {
                // Automatic arbitrary-precision fallback via `rational_simplex.RationalSimplex` (`v1.8.0`):
                var rs_res = try self.solveRationalExact();
                defer rs_res.deinit(self.allocator);
                return switch (rs_res) {
                    .unsat => null,
                    .unknown => error.Overflow,
                    .sat => |w| blk: {
                        const out = try self.allocator.alloc(Rat, num_out_vars);
                        errdefer self.allocator.free(out);
                        for (0..num_out_vars) |i| {
                            if (i < w.values.len) {
                                const br = w.values[i];
                                if (br.num == .small and br.den == .small) {
                                    out[i] = Rat.make(br.num.small, br.den.small) catch return error.Overflow;
                                } else {
                                    return error.Overflow;
                                }
                            } else {
                                out[i] = Rat.zero;
                            }
                        }
                        break :blk out;
                    },
                };
            },
            else => return err,
        };
        switch (feas) {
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

    /// Arbitrary-precision exact rational Simplex feasibility solver (`v1.8.0`) — ZERO `Overflow` bailout!
    pub fn solveRationalExact(self: *const LiaSolver) Allocator.Error!rat_simplex.SolveResult {
        var rs_engine = rat_simplex.RationalSimplex.init(self.allocator);
        defer rs_engine.deinit();
        rs_engine.max_pivots = self.max_pivots;
        for (self.ineqs.items) |c| {
            const terms = try self.allocator.alloc(rat_simplex.Term, c.terms.len);
            var built: usize = 0;
            defer {
                for (terms[0..built]) |*t| t.deinit();
                if (terms.len > 0) self.allocator.free(terms);
            }
            for (c.terms, 0..) |t, i| {
                terms[i] = .{ .var_id = t.var_id, .coeff = try rat_simplex.BigRat.fromInt(self.allocator, t.coeff) };
                built = i + 1;
            }
            var rhs = try rat_simplex.BigRat.fromInt(self.allocator, c.rhs);
            defer rhs.deinit();
            try rs_engine.addLe(terms, &rhs);
        }
        return rs_engine.solve();
    }

    fn syncIncRat(self: *LiaSolver) Allocator.Error!void {
        if (self.inc_rat == null) {
            self.inc_rat = rat_simplex.RationalSimplex.init(self.allocator);
            self.inc_rat.?.max_pivots = self.max_pivots;
            self.inc_rat_synced_ineqs = 0;
        }
        const rs_engine = &self.inc_rat.?;
        rs_engine.max_pivots = self.max_pivots;
        while (self.inc_rat_synced_ineqs < self.ineqs.items.len) : (self.inc_rat_synced_ineqs += 1) {
            const c = self.ineqs.items[self.inc_rat_synced_ineqs];
            const terms = try self.allocator.alloc(rat_simplex.Term, c.terms.len);
            var built: usize = 0;
            defer {
                for (terms[0..built]) |*t| t.deinit();
                if (terms.len > 0) self.allocator.free(terms);
            }
            for (c.terms, 0..) |t, i| {
                terms[i] = .{ .var_id = t.var_id, .coeff = try rat_simplex.BigRat.fromInt(self.allocator, t.coeff) };
                built = i + 1;
            }
            var rhs = try rat_simplex.BigRat.fromInt(self.allocator, c.rhs);
            defer rhs.deinit();
            try rs_engine.addLe(terms, &rhs);
        }
    }

    /// Incremental overflow-free exact-rational Dual Simplex relaxation over `self.ineqs`,
    /// preserving the warm tableau basis across `push()` / `pop()` scopes!
    pub fn solveRationalIncremental(self: *LiaSolver) Allocator.Error!rat_simplex.SolveResult {
        try self.syncIncRat();
        return self.inc_rat.?.checkIncremental();
    }

    /// Overflow-free incremental integer feasibility. Reuses the exact warm basis and
    /// restores all temporary GMI/split cuts before returning. Core indices refer to
    /// `ineqs`; with divisibility atoms, appended pairs refer to their auxiliary equations.
    /// Unlike `solve()`, this API returns arbitrary-precision witnesses/support cores,
    /// not a legacy i128 `ProofCertificate` (the trusted proof kernel is unchanged).
    pub fn solveIntegerIncremental(self: *LiaSolver, cfg: rat_simplex.MixedConfig) Allocator.Error!rat_simplex.MixedDetailedResult {
        try self.syncIncRat();
        const rs_engine = &self.inc_rat.?;
        try rs_engine.push();
        defer rs_engine.pop();
        rs_engine.ensureVars(self.auxVarBase());
        for (self.divs.items) |d| {
            const qv = rs_engine.addVar();
            const terms = try self.allocator.alloc(rat_simplex.Term, d.terms.len + 1);
            var built: usize = 0;
            defer {
                for (terms[0..built]) |*t| t.deinit();
                self.allocator.free(terms);
            }
            for (d.terms, 0..) |t, i| {
                terms[i] = .{ .var_id = t.var_id, .coeff = try rat_simplex.BigRat.fromInt(self.allocator, t.coeff) };
                built = i + 1;
            }
            var divisor = try rat_simplex.BigInt.fromInt(self.allocator, d.divisor);
            defer divisor.deinit();
            terms[built] = .{
                .var_id = qv,
                .coeff = .{ .num = try divisor.neg(self.allocator), .den = rat_simplex.BigInt.one },
            };
            built += 1;
            var constant = try rat_simplex.BigInt.fromInt(self.allocator, d.constant);
            defer constant.deinit();
            var rhs: rat_simplex.BigRat = .{ .num = try constant.neg(self.allocator), .den = rat_simplex.BigInt.one };
            defer rhs.deinit();
            try rs_engine.addEq(terms, &rhs);
        }
        const is_int = try self.allocator.alloc(bool, rs_engine.num_vars);
        defer self.allocator.free(is_int);
        @memset(is_int, true);
        return rs_engine.solveMixedIntegerIncremental(is_int, cfg);
    }

    /// Exact-rational bound-tightening theory propagation over `self.ineqs`.
    pub fn propagateRationalBounds(self: *LiaSolver, max_rounds: u32) Allocator.Error!rat_simplex.PropagateResult {
        try self.syncIncRat();
        return self.inc_rat.?.propagateBounds(max_rounds);
    }

    /// Extracts a verified inclusion-minimal (IIS) exact `BigRat` Farkas UNSAT core over `self.ineqs`.
    pub fn extractMinimalFarkasConflict(self: *LiaSolver) Allocator.Error!?rat_simplex.FarkasCertificate {
        try self.syncIncRat();
        return self.inc_rat.?.extractMinimalFarkasConflict();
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
