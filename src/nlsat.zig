const std = @import("std");
const Allocator = std.mem.Allocator;
const nia = @import("nia.zig");
pub const poly_mod = @import("poly.zig");
const rat_simplex = @import("rational_simplex.zig");
const alg_real = @import("algebraic_real.zig");

pub const max_vars: usize = poly_mod.max_vars;
pub const VarId = poly_mod.VarId;
pub const Monomial = poly_mod.Monomial;
pub const MultiPoly = poly_mod.MultiPoly;
pub const MonomialOrder = poly_mod.MonomialOrder;
pub const BuchbergerConfig = poly_mod.BuchbergerConfig;

pub const AtomId = u32;
pub const AtomLit = u32;

pub inline fn posAtom(id: AtomId) AtomLit {
    return id << 1;
}

pub inline fn negAtom(id: AtomId) AtomLit {
    return (id << 1) | 1;
}

pub inline fn atomOf(lit: AtomLit) AtomId {
    return lit >> 1;
}

pub inline fn isNegAtom(lit: AtomLit) bool {
    return (lit & 1) == 1;
}

pub inline fn flipAtomLit(lit: AtomLit) AtomLit {
    return lit ^ 1;
}

pub const SignKind = enum(u8) {
    eq, // p(x) == 0
    ne, // p(x) != 0
    lt, // p(x) <  0
    le, // p(x) <= 0
    gt, // p(x) >  0
    ge, // p(x) >= 0

    pub fn negate(self: SignKind) SignKind {
        return switch (self) {
            .eq => .ne,
            .ne => .eq,
            .lt => .ge,
            .ge => .lt,
            .le => .gt,
            .gt => .le,
        };
    }
};

// ===========================================================================
// McCallum / Brown CAD Projection Operators: Resultant & Discriminant
// ===========================================================================

/// Polynomial pseudo-remainder `prem(p, q, v)` in `R[x_{!= v}][x_v]` (`deg_v(p) >= deg_v(q) >= 1`).
pub fn pseudoRemainderInVar(allocator: Allocator, p_in: MultiPoly, q: MultiPoly, v: VarId) Allocator.Error!MultiPoly {
    const dq = q.degreeIn(v);
    if (dq == 0) return MultiPoly.zero();

    var rem = try p_in.clone(allocator);
    errdefer rem.deinit(allocator);

    var lcq = try q.coeffInVar(allocator, v, dq);
    defer lcq.deinit(allocator);

    var guard: usize = 0;
    while (!rem.isZero() and rem.degreeIn(v) >= dq and guard < 16) : (guard += 1) {
        const dr = rem.degreeIn(v);
        const shift: u8 = @intCast(dr - dq);

        var lcr = try rem.coeffInVar(allocator, v, dr);
        defer lcr.deinit(allocator);

        var scaled_rem = try MultiPoly.mul(allocator, lcq, rem);
        defer scaled_rem.deinit(allocator);

        var x_pow = try MultiPoly.constant(allocator, 1.0);
        if (shift > 0) {
            x_pow.terms[0].exp[v] = shift;
        }
        defer x_pow.deinit(allocator);

        var lcr_x = try MultiPoly.mul(allocator, lcr, x_pow);
        defer lcr_x.deinit(allocator);

        var sub_term = try MultiPoly.mul(allocator, lcr_x, q);
        defer sub_term.deinit(allocator);

        var next_rem = try MultiPoly.sub(allocator, scaled_rem, sub_term);
        errdefer next_rem.deinit(allocator);

        const norm_rem = try next_rem.normalizeUnit(allocator);
        next_rem.deinit(allocator);

        rem.deinit(allocator);
        rem = norm_rem;
    }
    return rem;
}

/// Computes the resultant `res_{x_v}(p, q)` in `R[x_{!= v}]` using exact closed-form Sylvester / Bezout
/// determinants for degrees `<= 2` and Euclidean pseudo-remainder elimination for higher degrees.
pub fn resultantInVar(allocator: Allocator, p: MultiPoly, q: MultiPoly, v: VarId) Allocator.Error!MultiPoly {
    const dp = p.degreeIn(v);
    const dq = q.degreeIn(v);
    if (dp == 0 or dq == 0) return MultiPoly.zero();

    if (dp == 1 and dq == 1) {
        var a1 = try p.coeffInVar(allocator, v, 1);
        defer a1.deinit(allocator);
        var a0 = try p.coeffInVar(allocator, v, 0);
        defer a0.deinit(allocator);
        var b1 = try q.coeffInVar(allocator, v, 1);
        defer b1.deinit(allocator);
        var b0 = try q.coeffInVar(allocator, v, 0);
        defer b0.deinit(allocator);

        var t1 = try MultiPoly.mul(allocator, a1, b0);
        defer t1.deinit(allocator);
        var t2 = try MultiPoly.mul(allocator, a0, b1);
        defer t2.deinit(allocator);
        return MultiPoly.sub(allocator, t1, t2);
    }

    if ((dp == 2 and dq == 1) or (dp == 1 and dq == 2)) {
        const quad = if (dp == 2) p else q;
        const lin = if (dp == 2) q else p;
        var a2 = try quad.coeffInVar(allocator, v, 2);
        defer a2.deinit(allocator);
        var a1 = try quad.coeffInVar(allocator, v, 1);
        defer a1.deinit(allocator);
        var a0 = try quad.coeffInVar(allocator, v, 0);
        defer a0.deinit(allocator);
        var b1 = try lin.coeffInVar(allocator, v, 1);
        defer b1.deinit(allocator);
        var b0 = try lin.coeffInVar(allocator, v, 0);
        defer b0.deinit(allocator);

        var b0_sq = try MultiPoly.mul(allocator, b0, b0);
        defer b0_sq.deinit(allocator);
        var b1_sq = try MultiPoly.mul(allocator, b1, b1);
        defer b1_sq.deinit(allocator);
        var b0_b1 = try MultiPoly.mul(allocator, b0, b1);
        defer b0_b1.deinit(allocator);

        var p1 = try MultiPoly.mul(allocator, a2, b0_sq);
        defer p1.deinit(allocator);
        var p2 = try MultiPoly.mul(allocator, a1, b0_b1);
        defer p2.deinit(allocator);
        var p3 = try MultiPoly.mul(allocator, a0, b1_sq);
        defer p3.deinit(allocator);

        var diff = try MultiPoly.sub(allocator, p1, p2);
        defer diff.deinit(allocator);
        return MultiPoly.add(allocator, diff, p3);
    }

    if (dp == 2 and dq == 2) {
        var a2 = try p.coeffInVar(allocator, v, 2);
        defer a2.deinit(allocator);
        var a1 = try p.coeffInVar(allocator, v, 1);
        defer a1.deinit(allocator);
        var a0 = try p.coeffInVar(allocator, v, 0);
        defer a0.deinit(allocator);
        var b2 = try q.coeffInVar(allocator, v, 2);
        defer b2.deinit(allocator);
        var b1 = try q.coeffInVar(allocator, v, 1);
        defer b1.deinit(allocator);
        var b0 = try q.coeffInVar(allocator, v, 0);
        defer b0.deinit(allocator);

        var a2b0 = try MultiPoly.mul(allocator, a2, b0);
        defer a2b0.deinit(allocator);
        var a0b2 = try MultiPoly.mul(allocator, a0, b2);
        defer a0b2.deinit(allocator);
        var d20 = try MultiPoly.sub(allocator, a2b0, a0b2);
        defer d20.deinit(allocator);

        var a2b1 = try MultiPoly.mul(allocator, a2, b1);
        defer a2b1.deinit(allocator);
        var a1b2 = try MultiPoly.mul(allocator, a1, b2);
        defer a1b2.deinit(allocator);
        var d21 = try MultiPoly.sub(allocator, a2b1, a1b2);
        defer d21.deinit(allocator);

        var a1b0 = try MultiPoly.mul(allocator, a1, b0);
        defer a1b0.deinit(allocator);
        var a0b1 = try MultiPoly.mul(allocator, a0, b1);
        defer a0b1.deinit(allocator);
        var d10 = try MultiPoly.sub(allocator, a1b0, a0b1);
        defer d10.deinit(allocator);

        var d20_sq = try MultiPoly.mul(allocator, d20, d20);
        defer d20_sq.deinit(allocator);
        var cross = try MultiPoly.mul(allocator, d21, d10);
        defer cross.deinit(allocator);
        return MultiPoly.sub(allocator, d20_sq, cross);
    }

    // This legacy MultiPoly API is a binary64 heuristic. Do not round an exact
    // PRS back into it (or silently drop overflowing/underflowing coefficients).
    // Certified projection stays in ExactMultiPoly through solveExactCad.

    var f = if (dp >= dq) try p.clone(allocator) else try q.clone(allocator);
    defer f.deinit(allocator);
    var g = if (dp >= dq) try q.clone(allocator) else try p.clone(allocator);
    defer g.deinit(allocator);

    var steps: usize = 0;
    while (!g.isZero() and g.degreeIn(v) > 0 and steps < 12) : (steps += 1) {
        const r = try pseudoRemainderInVar(allocator, f, g, v);
        f.deinit(allocator);
        f = g;
        g = r;
    }
    return g.clone(allocator);
}

/// Computes the discriminant `disc_{x_v}(p)` in `R[x_{!= v}]`.
pub fn discriminantInVar(allocator: Allocator, p: MultiPoly, v: VarId) Allocator.Error!MultiPoly {
    const dp = p.degreeIn(v);
    if (dp <= 1) return MultiPoly.zero();

    if (dp == 2) {
        var a = try p.coeffInVar(allocator, v, 2);
        defer a.deinit(allocator);
        var b = try p.coeffInVar(allocator, v, 1);
        defer b.deinit(allocator);
        var c = try p.coeffInVar(allocator, v, 0);
        defer c.deinit(allocator);

        var b_sq = try MultiPoly.mul(allocator, b, b);
        defer b_sq.deinit(allocator);
        var ac = try MultiPoly.mul(allocator, a, c);
        defer ac.deinit(allocator);
        var four_ac = try ac.scale(allocator, 4.0);
        defer four_ac.deinit(allocator);
        return MultiPoly.sub(allocator, b_sq, four_ac);
    }

    var dp_poly = try p.derivative(allocator, v);
    defer dp_poly.deinit(allocator);
    return resultantInVar(allocator, p, dp_poly, v);
}

fn appendUniqueNormalized(
    allocator: Allocator,
    out: *std.ArrayList(MultiPoly),
    cand_in: MultiPoly,
) Allocator.Error!void {
    if (cand_in.isZero() or cand_in.isConstant() != null) return;
    if (cand_in.terms.len > 128) return;
    var norm = try cand_in.normalizeUnit(allocator);
    errdefer norm.deinit(allocator);
    if (norm.isZero() or norm.isConstant() != null) {
        norm.deinit(allocator);
        return;
    }
    for (out.items) |existing| {
        if (MultiPoly.approxEqualUpToSign(existing, norm)) {
            norm.deinit(allocator);
            return;
        }
    }
    try out.append(allocator, norm);
}

/// McCallum / Brown CAD projection of `stage_polys` eliminating `main_var`.
pub fn projectMcCallum(
    allocator: Allocator,
    stage_polys: []const MultiPoly,
    main_var: VarId,
) Allocator.Error![]MultiPoly {
    var out: std.ArrayList(MultiPoly) = .empty;
    errdefer {
        for (out.items) |*mp| mp.deinit(allocator);
        out.deinit(allocator);
    }

    for (stage_polys) |p| {
        const dp = p.degreeIn(main_var);
        if (dp == 0) continue;

        var d_cur: usize = dp + 1;
        while (d_cur > 0) {
            d_cur -= 1;
            var cf = try p.coeffInVar(allocator, main_var, d_cur);
            defer cf.deinit(allocator);
            if (cf.isZero()) continue;
            if (cf.isConstant() != null) break;
            try appendUniqueNormalized(allocator, &out, cf);
        }

        if (dp >= 2) {
            var disc = try discriminantInVar(allocator, p, main_var);
            defer disc.deinit(allocator);
            try appendUniqueNormalized(allocator, &out, disc);
        }
    }

    for (0..stage_polys.len) |i| {
        if (stage_polys[i].degreeIn(main_var) == 0) continue;
        for (i + 1..stage_polys.len) |j| {
            if (stage_polys[j].degreeIn(main_var) == 0) continue;
            var res = try resultantInVar(allocator, stage_polys[i], stage_polys[j], main_var);
            defer res.deinit(allocator);
            try appendUniqueNormalized(allocator, &out, res);
        }
    }

    return out.toOwnedSlice(allocator);
}

/// Isolates ALL real roots of `u(t) = sum_k coeffs[k] * t^k` across `(-inf, +inf)`.
pub fn isolateAllRealRoots(allocator: Allocator, coeffs: []const f64) Allocator.Error![]f64 {
    var deg = coeffs.len;
    while (deg > 0 and @abs(coeffs[deg - 1]) <= 1e-13) {
        deg -= 1;
    }
    if (deg <= 1) return allocator.alloc(f64, 0);

    if (deg == 2) {
        const r = try allocator.alloc(f64, 1);
        r[0] = -coeffs[0] / coeffs[1];
        return r;
    }
    if (deg == 3) {
        const c2 = coeffs[2];
        const c1 = coeffs[1];
        const c0 = coeffs[0];
        const disc = c1 * c1 - 4.0 * c2 * c0;
        const scale_ref = @max(1.0, @abs(c1 * c1) + @abs(4.0 * c2 * c0));
        if (disc < -1e-12 * scale_ref) {
            return allocator.alloc(f64, 0);
        }
        if (disc <= 1e-12 * scale_ref) {
            const r = try allocator.alloc(f64, 1);
            r[0] = -c1 / (2.0 * c2);
            return r;
        }
        const sq = @sqrt(@max(0.0, disc));
        const q = if (c1 >= 0.0) -0.5 * (c1 + sq) else -0.5 * (c1 - sq);
        var r1 = q / c2;
        var r2 = if (@abs(q) > 1e-30) c0 / q else (-c1 + sq) / (2.0 * c2);
        if (r1 > r2) std.mem.swap(f64, &r1, &r2);
        const out = try allocator.alloc(f64, 2);
        out[0] = r1;
        out[1] = r2;
        return out;
    }

    const lc = @abs(coeffs[deg - 1]);
    var max_ratio: f64 = 0.0;
    for (0..deg - 1) |j| {
        max_ratio = @max(max_ratio, @abs(coeffs[j]) / lc);
    }
    const radius = @min(1e9, 1.0 + max_ratio + 0.5);
    return nia.SturmCad.isolateRoots(allocator, coeffs[0..deg], -radius, radius);
}

pub inline fn evalSignCondition(val: f64, kind: SignKind, tol: f64) bool {
    return switch (kind) {
        .eq => @abs(val) <= tol,
        .ne => @abs(val) > tol,
        .lt => val < -tol,
        .le => val <= tol,
        .gt => val > tol,
        .ge => val >= -tol,
    };
}

pub const NlsatAtom = struct {
    poly: MultiPoly,
    kind: SignKind,
    max_var: ?VarId,
};

pub const NlsatResult = union(enum) {
    sat: []f64,
    unsat,
    unknown,

    pub fn deinit(self: *NlsatResult, allocator: Allocator) void {
        if (self.* == .sat and self.sat.len > 0) {
            allocator.free(self.sat);
        }
    }
};

/// Certified infeasible hyper-rectangle `lo[0..stage] x ... x hi[0..stage]` learned from a CAD conflict!
pub const SubBoxConflict = struct {
    scope_lvl: u32,
    stage: u8,
    bt_stage: u8,
    lo: [max_vars]f64 = .{0.0} ** max_vars,
    hi: [max_vars]f64 = .{0.0} ** max_vars,
};

/// Z3-class Model-Constructing CDCL + Cylindrical Algebraic Decomposition (`NLSAT`) Solver
/// for Multivariate Non-Linear Real Polynomial Arithmetic (`QF_NRA` / `QF_NIA`).
///
/// Upgraded in `v1.2.0` with:
/// - Bounded Buchberger / S-polynomial Gröbner ideal reduction (`src/poly.zig`),
/// - Isolated pure-square real existential elimination (`c*x^2 + r == 0 <=> r/c <= 0`),
/// - Incremental `push()` / `pop()` / `solveAssuming()` scopes, and
/// - Scoped learned-lemma retention + Conflict-Driven Sub-Box Caching (`SubBoxConflict`).
pub const NlsatSolver = struct {
    pub const Stats = struct {
        stages_entered: u64 = 0,
        cad_conflicts: u64 = 0,
        learned_clauses: u64 = 0,
        projected_polys: u64 = 0,
        eliminated_vars: u64 = 0,
        even_reduced_vars: u64 = 0,
        groebner_spolys: u64 = 0,
        groebner_reductions: u64 = 0,
        subbox_hits: u64 = 0,
    };

    allocator: Allocator,
    num_vars: u8 = 0,
    enable_preprocessing: bool = true,
    enable_groebner: bool = true,
    unsat_at_root: bool = false,
    scope_depth: u32 = 0,
    atoms: std.ArrayList(NlsatAtom) = .empty,
    clauses: std.ArrayList([]AtomLit) = .empty,
    clause_scopes: std.ArrayList(u32) = .empty,
    clause_is_learned: std.ArrayList(bool) = .empty,
    conflict_boxes: std.ArrayList(SubBoxConflict) = .empty,
    stats: Stats = .{},

    pub fn init(allocator: Allocator) NlsatSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *NlsatSolver) void {
        for (self.atoms.items) |*at| at.poly.deinit(self.allocator);
        self.atoms.deinit(self.allocator);
        for (self.clauses.items) |cl| self.allocator.free(cl);
        self.clauses.deinit(self.allocator);
        self.clause_scopes.deinit(self.allocator);
        self.clause_is_learned.deinit(self.allocator);
        self.conflict_boxes.deinit(self.allocator);
    }

    pub fn scopeDepth(self: *const NlsatSolver) u32 {
        return self.scope_depth;
    }

    pub fn push(self: *NlsatSolver) void {
        self.scope_depth += 1;
    }

    /// Pops `levels` incremental scopes while retaining all learned CAD clauses & conflict sub-boxes
    /// whose premise scope level is `<= new_scope_depth`!
    pub fn pop(self: *NlsatSolver, levels: u32) void {
        if (levels == 0) return;
        const target_depth: u32 = if (levels >= self.scope_depth) 0 else self.scope_depth - levels;
        self.scope_depth = target_depth;

        var w: usize = 0;
        for (0..self.clauses.items.len) |idx| {
            if (self.clause_scopes.items[idx] <= target_depth) {
                self.clauses.items[w] = self.clauses.items[idx];
                self.clause_scopes.items[w] = self.clause_scopes.items[idx];
                self.clause_is_learned.items[w] = self.clause_is_learned.items[idx];
                w += 1;
            } else {
                self.allocator.free(self.clauses.items[idx]);
            }
        }
        self.clauses.shrinkRetainingCapacity(w);
        self.clause_scopes.shrinkRetainingCapacity(w);
        self.clause_is_learned.shrinkRetainingCapacity(w);

        var bw: usize = 0;
        for (self.conflict_boxes.items) |bx| {
            if (bx.scope_lvl <= target_depth) {
                self.conflict_boxes.items[bw] = bx;
                bw += 1;
            }
        }
        self.conflict_boxes.shrinkRetainingCapacity(bw);
    }

    pub fn newVar(self: *NlsatSolver) (Allocator.Error || error{TooManyVars})!VarId {
        if (self.num_vars >= max_vars) return error.TooManyVars;
        const v = self.num_vars;
        self.num_vars += 1;
        return v;
    }

    pub fn addAtom(self: *NlsatSolver, poly_in: MultiPoly, kind: SignKind) Allocator.Error!AtomId {
        var cloned = try poly_in.clone(self.allocator);
        errdefer cloned.deinit(self.allocator);
        const mv = cloned.maxVar();
        if (mv) |v| {
            if (v + 1 > self.num_vars) self.num_vars = v + 1;
        }
        for (self.atoms.items, 0..) |existing, idx| {
            if (existing.kind == kind and existing.poly.terms.len == cloned.terms.len) {
                var exact = true;
                for (existing.poly.terms, cloned.terms) |ma, mb| {
                    if (!Monomial.sameExponents(ma, mb) or @abs(ma.coeff - mb.coeff) > 1e-12) {
                        exact = false;
                        break;
                    }
                }
                if (exact) {
                    cloned.deinit(self.allocator);
                    return @intCast(idx);
                }
            }
        }
        const id: AtomId = @intCast(self.atoms.items.len);
        try self.atoms.append(self.allocator, .{
            .poly = cloned,
            .kind = kind,
            .max_var = mv,
        });
        return id;
    }

    pub fn addClauseScoped(self: *NlsatSolver, lits: []const AtomLit, scope_lvl: u32, is_learned: bool) Allocator.Error!void {
        const copy = try self.allocator.dupe(AtomLit, lits);
        errdefer self.allocator.free(copy);
        try self.clauses.append(self.allocator, copy);
        errdefer _ = self.clauses.pop();
        try self.clause_scopes.append(self.allocator, scope_lvl);
        errdefer _ = self.clause_scopes.pop();
        try self.clause_is_learned.append(self.allocator, is_learned);
    }

    pub fn addClause(self: *NlsatSolver, lits: []const AtomLit) Allocator.Error!void {
        return self.addClauseScoped(lits, self.scope_depth, false);
    }

    pub fn assertPoly(self: *NlsatSolver, poly_in: MultiPoly, kind: SignKind) Allocator.Error!void {
        const aid = try self.addAtom(poly_in, kind);
        try self.addClause(&.{posAtom(aid)});
    }

    pub fn solveAssuming(self: *NlsatSolver, assumptions: []const AtomLit) Allocator.Error!NlsatResult {
        self.push();
        defer self.pop(1);
        for (assumptions) |alit| {
            try self.addClause(&.{alit});
        }
        return self.solve();
    }

    fn effectiveKind(self: *const NlsatSolver, lit: AtomLit) SignKind {
        const base = self.atoms.items[atomOf(lit)].kind;
        return if (isNegAtom(lit)) base.negate() else base;
    }

    fn evalLitAt(self: *const NlsatSolver, lit: AtomLit, vals: []const f64, tol: f64) bool {
        const at = self.atoms.items[atomOf(lit)];
        const v = at.poly.evalFull(vals);
        return evalSignCondition(v, self.effectiveKind(lit), tol);
    }

    fn clauseSatisfiedBeforeStage(self: *const NlsatSolver, cl: []const AtomLit, stage: u8, vals: []const f64) bool {
        for (cl) |lit| {
            const mv = self.atoms.items[atomOf(lit)].max_var;
            if (mv == null or mv.? < stage) {
                if (self.evalLitAt(lit, vals[0..stage], 1e-9)) return true;
            }
        }
        return false;
    }

    fn clauseMaxUnassignedStage(self: *const NlsatSolver, cl: []const AtomLit, stage: u8) ?u8 {
        var hi: ?u8 = null;
        for (cl) |lit| {
            const mv = self.atoms.items[atomOf(lit)].max_var;
            if (mv != null and mv.? >= stage) {
                if (hi == null or mv.? > hi.?) hi = mv.?;
            }
        }
        return hi;
    }

    fn findStageSampleOrRoots(
        self: *NlsatSolver,
        stage: u8,
        partial: []const f64,
        stage_clause_indices: []const usize,
        out_samples: *std.ArrayList(f64),
        out_is_open: *std.ArrayList(bool),
    ) Allocator.Error!?f64 {
        var all_roots: std.ArrayList(f64) = .empty;
        defer all_roots.deinit(self.allocator);

        var seen_atoms: std.AutoHashMapUnmanaged(AtomId, void) = .empty;
        defer seen_atoms.deinit(self.allocator);

        for (stage_clause_indices) |cidx| {
            for (self.clauses.items[cidx]) |lit| {
                const aid = atomOf(lit);
                const at = self.atoms.items[aid];
                if (at.max_var == null or at.max_var.? != stage) continue;
                const gop = try seen_atoms.getOrPut(self.allocator, aid);
                if (gop.found_existing) continue;

                const uni = try at.poly.evalToUnivariate(self.allocator, stage, partial);
                defer self.allocator.free(uni);
                const rts = try isolateAllRealRoots(self.allocator, uni);
                defer self.allocator.free(rts);
                try all_roots.appendSlice(self.allocator, rts);
            }
        }

        std.mem.sort(f64, all_roots.items, {}, std.sort.asc(f64));
        var uniq_len: usize = 0;
        for (all_roots.items) |r| {
            if (uniq_len == 0 or @abs(r - all_roots.items[uniq_len - 1]) > 1e-9) {
                all_roots.items[uniq_len] = r;
                uniq_len += 1;
            }
        }
        const roots = all_roots.items[0..uniq_len];

        out_samples.clearRetainingCapacity();
        out_is_open.clearRetainingCapacity();

        if (roots.len == 0) {
            try out_samples.append(self.allocator, 0.0);
            try out_is_open.append(self.allocator, true);
        } else {
            try out_samples.append(self.allocator, roots[0] - 1.0);
            try out_is_open.append(self.allocator, true);
            for (0..roots.len - 1) |i| {
                try out_samples.append(self.allocator, 0.5 * (roots[i] + roots[i + 1]));
                try out_is_open.append(self.allocator, true);
            }
            try out_samples.append(self.allocator, roots[roots.len - 1] + 1.0);
            try out_is_open.append(self.allocator, true);
            for (roots) |r| {
                try out_samples.append(self.allocator, r);
                try out_is_open.append(self.allocator, false);
            }
        }

        var trial = try self.allocator.alloc(f64, stage + 1);
        defer self.allocator.free(trial);
        @memcpy(trial[0..stage], partial);

        for (out_samples.items, out_is_open.items) |s_val, is_open| {
            trial[stage] = s_val;
            const tol: f64 = if (is_open) 1e-10 else 1e-8;
            var all_ok = true;
            for (stage_clause_indices) |cidx| {
                const cl = self.clauses.items[cidx];
                var cl_ok = false;
                for (cl) |lit| {
                    const mv = self.atoms.items[atomOf(lit)].max_var;
                    if (mv == null or mv.? < stage) continue;
                    if (mv.? == stage) {
                        const pval = self.atoms.items[atomOf(lit)].poly.evalFull(trial);
                        const ek = self.effectiveKind(lit);
                        const strict_tol: f64 = if (ek == .eq or ek == .le or ek == .ge) tol else 1e-10;
                        if (evalSignCondition(pval, ek, strict_tol)) {
                            cl_ok = true;
                            break;
                        }
                    }
                }
                if (!cl_ok) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) return s_val;
        }
        return null;
    }

    fn subsetHasSatisfyingSample(
        self: *const NlsatSolver,
        stage: u8,
        partial: []const f64,
        subset: []const usize,
        samples: []const f64,
        is_open_flags: []const bool,
        trial: []f64,
    ) bool {
        @memcpy(trial[0..stage], partial);
        for (samples, is_open_flags) |s_val, is_open| {
            trial[stage] = s_val;
            const tol: f64 = if (is_open) 1e-10 else 1e-8;
            var all_ok = true;
            for (subset) |cidx| {
                var cl_ok = false;
                for (self.clauses.items[cidx]) |lit| {
                    const mv = self.atoms.items[atomOf(lit)].max_var;
                    if (mv != null and mv.? == stage) {
                        const pval = self.atoms.items[atomOf(lit)].poly.evalFull(trial);
                        const ek = self.effectiveKind(lit);
                        const strict_tol: f64 = if (ek == .eq or ek == .le or ek == .ge) tol else 1e-10;
                        if (evalSignCondition(pval, ek, strict_tol)) {
                            cl_ok = true;
                            break;
                        }
                    }
                }
                if (!cl_ok) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) return true;
        }
        return false;
    }

    fn clauseFalsifiedOnBox(
        self: *const NlsatSolver,
        lits: []const AtomLit,
        var_lo: *const [max_vars]f64,
        var_hi: *const [max_vars]f64,
    ) bool {
        for (lits) |lit| {
            const aid = atomOf(lit);
            const ek = self.effectiveKind(lit);
            const iv = evalPolyInterval(self.atoms.items[aid].poly, var_lo, var_hi) orelse return false;
            const margin: f64 = 1e-8 * (1.0 + @max(@abs(iv.lo), @abs(iv.hi)));
            const lit_definitely_false = switch (ek) {
                .lt => iv.lo >= margin,
                .le => iv.lo > margin,
                .gt => iv.hi <= -margin,
                .ge => iv.hi < -margin,
                .eq => iv.lo > margin or iv.hi < -margin,
                .ne => false,
            };
            if (!lit_definitely_false) return false;
        }
        return true;
    }

    fn tryRecordConflictSubBox(
        self: *NlsatSolver,
        scope_lvl: u32,
        stage: u8,
        bt_stage: u8,
        partial: []const f64,
        lemma_lits: []const AtomLit,
    ) Allocator.Error!void {
        if (stage == 0 or self.conflict_boxes.items.len >= 256) return;
        for (lemma_lits) |lit| {
            if (self.effectiveKind(lit) == .ne) return;
        }

        var lo: [max_vars]f64 = .{0.0} ** max_vars;
        var hi: [max_vars]f64 = .{0.0} ** max_vars;
        for (0..stage) |k| {
            lo[k] = partial[k];
            hi[k] = partial[k];
        }
        if (!self.clauseFalsifiedOnBox(lemma_lits, &lo, &hi)) return;

        // Coordinate-wise binary interval widening while `lemma_lits` stays strictly falsified!
        const candidate_radii = [_]f64{ 4.0, 1.0, 0.25, 0.0625, 0.015625, 0.001 };
        for (0..stage) |k| {
            for (candidate_radii) |rad| {
                const save_lo = lo[k];
                const save_hi = hi[k];
                lo[k] = partial[k] - rad;
                hi[k] = partial[k] + rad;
                if (self.clauseFalsifiedOnBox(lemma_lits, &lo, &hi)) break;
                lo[k] = save_lo;
                hi[k] = save_hi;
            }
        }

        try self.conflict_boxes.append(self.allocator, .{
            .scope_lvl = scope_lvl,
            .stage = stage,
            .bt_stage = bt_stage,
            .lo = lo,
            .hi = hi,
        });
    }

    fn findMatchingConflictSubBox(self: *const NlsatSolver, stage: u8, partial: []const f64) ?u8 {
        if (stage == 0) return null;
        for (self.conflict_boxes.items) |*bx| {
            if (bx.stage != stage) continue;
            var inside = true;
            for (0..stage) |k| {
                if (partial[k] < bx.lo[k] or partial[k] > bx.hi[k]) {
                    inside = false;
                    break;
                }
            }
            if (inside) return bx.bt_stage;
        }
        return null;
    }

    fn learnStageConflictClause(
        self: *NlsatSolver,
        stage: u8,
        partial: []const f64,
        stage_clause_indices: []const usize,
        samples: []const f64,
        is_open_flags: []const bool,
    ) Allocator.Error!bool {
        var core: std.ArrayList(usize) = .empty;
        defer core.deinit(self.allocator);
        try core.appendSlice(self.allocator, stage_clause_indices);

        const trial = try self.allocator.alloc(f64, stage + 1);
        defer self.allocator.free(trial);

        var i: usize = core.items.len;
        while (i > 0 and core.items.len > 1) {
            i -= 1;
            const removed = core.orderedRemove(i);
            if (self.subsetHasSatisfyingSample(stage, partial, core.items, samples, is_open_flags, trial)) {
                try core.insert(self.allocator, i, removed);
            }
        }

        var learned_scope: u32 = 0;
        var lemma_lits: std.ArrayList(AtomLit) = .empty;
        defer lemma_lits.deinit(self.allocator);

        var core_polys: std.ArrayList(MultiPoly) = .empty;
        defer core_polys.deinit(self.allocator);

        for (core.items) |cidx| {
            if (self.clause_scopes.items[cidx] > learned_scope) {
                learned_scope = self.clause_scopes.items[cidx];
            }
            for (self.clauses.items[cidx]) |lit| {
                const aid = atomOf(lit);
                const mv = self.atoms.items[aid].max_var;
                if (mv == null) continue;
                if (mv.? < stage) {
                    var dup = false;
                    for (lemma_lits.items) |el| if (el == lit) {
                        dup = true;
                        break;
                    };
                    if (!dup) try lemma_lits.append(self.allocator, lit);
                } else if (mv.? == stage) {
                    var seen_p = false;
                    for (core_polys.items) |cp| {
                        if (MultiPoly.approxEqualUpToSign(cp, self.atoms.items[aid].poly)) {
                            seen_p = true;
                            break;
                        }
                    }
                    if (!seen_p) try core_polys.append(self.allocator, self.atoms.items[aid].poly);
                }
            }
        }

        const projected = try projectMcCallum(self.allocator, core_polys.items, stage);
        defer {
            for (projected) |*mp| mp.deinit(self.allocator);
            self.allocator.free(projected);
        }
        self.stats.projected_polys += projected.len;

        for (projected) |proj_p| {
            const pval = proj_p.evalFull(partial);
            const escape_kind: SignKind = if (@abs(pval) <= 1e-9)
                .ne
            else if (pval > 0.0)
                .le
            else
                .ge;
            const aid = try self.addAtom(proj_p, escape_kind);
            const esc_lit = posAtom(aid);
            var dup = false;
            for (lemma_lits.items) |el| if (el == esc_lit) {
                dup = true;
                break;
            };
            if (!dup) try lemma_lits.append(self.allocator, esc_lit);
        }

        if (lemma_lits.items.len == 0) {
            if (learned_scope == 0) self.unsat_at_root = true;
            return false;
        }

        var bt_stage: u8 = 0;
        for (lemma_lits.items) |lit| {
            if (self.atoms.items[atomOf(lit)].max_var) |mv| {
                if (mv > bt_stage) bt_stage = mv;
            }
        }
        bt_stage = @min(stage - 1, bt_stage);

        try self.addClauseScoped(lemma_lits.items, learned_scope, true);
        self.stats.learned_clauses += 1;
        try self.tryRecordConflictSubBox(learned_scope, stage, bt_stage, partial, lemma_lits.items);
        return true;
    }

    fn polishModel(self: *const NlsatSolver, vals: []f64) void {
        if (vals.len == 0) return;
        for (0..16) |_| {
            var max_eq_err: f64 = 0.0;
            for (self.clauses.items) |cl| {
                if (cl.len != 1) continue;
                const lit = cl[0];
                if (self.effectiveKind(lit) != .eq) continue;
                const p = self.atoms.items[atomOf(lit)].poly;
                const fval = p.evalFull(vals);
                max_eq_err = @max(max_eq_err, @abs(fval));
                if (@abs(fval) <= 1e-13) continue;

                var grad: [max_vars]f64 = .{0.0} ** max_vars;
                var norm_sq: f64 = 0.0;
                for (0..vals.len) |v| {
                    var g_v: f64 = 0.0;
                    for (p.terms) |m| {
                        const ev = m.exp[v];
                        if (ev == 0) continue;
                        var prod: f64 = m.coeff * @as(f64, @floatFromInt(ev));
                        for (0..vals.len) |u| {
                            const eu: u8 = if (u == v) ev - 1 else m.exp[u];
                            for (0..eu) |_| prod *= vals[u];
                        }
                        g_v += prod;
                    }
                    grad[v] = g_v;
                    norm_sq += g_v * g_v;
                }
                if (norm_sq <= 1e-24) continue;
                var backup: [max_vars]f64 = .{0.0} ** max_vars;
                @memcpy(backup[0..vals.len], vals);
                for (0..vals.len) |v| {
                    vals[v] -= (fval / norm_sq) * grad[v];
                }
                for (self.clauses.items) |chk_cl| {
                    var sat_c = false;
                    for (chk_cl) |chk_l| {
                        if (self.evalLitAt(chk_l, vals, 1e-9)) {
                            sat_c = true;
                            break;
                        }
                    }
                    if (!sat_c) {
                        @memcpy(vals, backup[0..vals.len]);
                        break;
                    }
                }
            }
            if (max_eq_err <= 1e-13) break;
        }
    }

    pub fn solve(self: *NlsatSolver) Allocator.Error!NlsatResult {
        return self.solveWithBudget(2048);
    }

    const ElimKind = enum {
        exact_poly,
        sqrt_nonneg,
    };

    const ElimStep = struct {
        var_id: VarId,
        kind: ElimKind = .exact_poly,
        poly: MultiPoly,
    };

    fn allClausesSatisfied(self: *const NlsatSolver, vals: []const f64, eps: f64) bool {
        for (self.clauses.items) |cl| {
            var sat_cl = false;
            for (cl) |lit| {
                if (self.evalLitAt(lit, vals, eps)) {
                    sat_cl = true;
                    break;
                }
            }
            if (!sat_cl) return false;
        }
        return true;
    }

    fn evalPowerInterval(lo: f64, hi: f64, exp_e: u8) struct { lo: f64, hi: f64 } {
        if (exp_e == 0) return .{ .lo = 1.0, .hi = 1.0 };
        if ((exp_e & 1) == 0) {
            const a = @abs(lo);
            const b = @abs(hi);
            const max_mag = @max(a, b);
            const min_mag = if (lo <= 0.0 and hi >= 0.0) 0.0 else @min(a, b);
            var plo: f64 = 1.0;
            var phi: f64 = 1.0;
            for (0..exp_e) |_| {
                plo *= min_mag;
                phi *= max_mag;
            }
            return .{ .lo = plo, .hi = phi };
        }
        var plo: f64 = 1.0;
        var phi: f64 = 1.0;
        for (0..exp_e) |_| {
            plo *= lo;
            phi *= hi;
        }
        return .{ .lo = @min(plo, phi), .hi = @max(plo, phi) };
    }

    pub fn evalPolyInterval(poly: MultiPoly, var_lo: *const [max_vars]f64, var_hi: *const [max_vars]f64) ?struct { lo: f64, hi: f64 } {
        var sum_lo: f64 = 0.0;
        var sum_hi: f64 = 0.0;
        for (poly.terms) |m| {
            var m_lo: f64 = 1.0;
            var m_hi: f64 = 1.0;
            for (0..max_vars) |v| {
                const e = m.exp[v];
                if (e == 0) continue;
                if (std.math.isInf(var_lo[v]) and std.math.isInf(var_hi[v]) and (e & 1) == 1) return null;
                if ((e & 1) == 0) {
                    const crosses_zero = var_lo[v] <= 0.0 and var_hi[v] >= 0.0;
                    const min_mag = if (crosses_zero) 0.0 else @min(@abs(var_lo[v]), @abs(var_hi[v]));
                    var f_lo: f64 = 1.0;
                    for (0..e) |_| f_lo *= min_mag;
                    var f_hi: f64 = std.math.inf(f64);
                    if (!std.math.isInf(var_lo[v]) and !std.math.isInf(var_hi[v])) {
                        const max_mag = @max(@abs(var_lo[v]), @abs(var_hi[v]));
                        f_hi = 1.0;
                        for (0..e) |_| f_hi *= max_mag;
                    }
                    m_lo *= f_lo;
                    m_hi = if (std.math.isInf(m_hi) or std.math.isInf(f_hi)) std.math.inf(f64) else m_hi * f_hi;
                } else {
                    if (std.math.isInf(var_lo[v]) or std.math.isInf(var_hi[v])) return null;
                    const piv = evalPowerInterval(var_lo[v], var_hi[v], e);
                    const p1 = m_lo * piv.lo;
                    const p2 = m_lo * piv.hi;
                    const p3 = m_hi * piv.lo;
                    const p4 = m_hi * piv.hi;
                    m_lo = @min(@min(p1, p2), @min(p3, p4));
                    m_hi = @max(@max(p1, p2), @max(p3, p4));
                }
            }
            if (m.coeff >= 0.0) {
                sum_lo = if (std.math.isInf(sum_lo) and sum_lo < 0.0) sum_lo else sum_lo + m.coeff * m_lo;
                sum_hi = if (std.math.isInf(m_hi)) std.math.inf(f64) else sum_hi + m.coeff * m_hi;
            } else {
                sum_lo = if (std.math.isInf(m_hi)) -std.math.inf(f64) else sum_lo + m.coeff * m_hi;
                sum_hi = if (std.math.isInf(sum_hi) and sum_hi > 0.0) sum_hi else sum_hi + m.coeff * m_lo;
            }
        }
        if (std.math.isNan(sum_lo) or std.math.isNan(sum_hi)) return null;
        return .{ .lo = sum_lo, .hi = sum_hi };
    }

    fn tryExtractLinearElimVar(
        allocator: Allocator,
        poly: MultiPoly,
        num_vars: u8,
        eliminated: *const [max_vars]bool,
    ) Allocator.Error!?struct { var_id: VarId, repl: MultiPoly } {
        var best_v: ?VarId = null;
        var best_deg_rem: u16 = std.math.maxInt(u16);
        for (0..num_vars) |vv| {
            const v: VarId = @intCast(vv);
            if (eliminated[v]) continue;
            if (poly.degreeIn(v) != 1) continue;

            var c1 = try poly.coeffInVar(allocator, v, 1);
            defer c1.deinit(allocator);
            const c_val = c1.constantValue() orelse continue;
            if (@abs(c_val) <= 1e-9) continue;

            var c0 = try poly.coeffInVar(allocator, v, 0);
            defer c0.deinit(allocator);
            const rem_deg = c0.maxTotalDegree();
            if (rem_deg > 2 or c0.terms.len > 8) continue;
            if (rem_deg < best_deg_rem) {
                best_deg_rem = rem_deg;
                best_v = v;
            }
        }
        const v = best_v orelse return null;
        var c1 = try poly.coeffInVar(allocator, v, 1);
        defer c1.deinit(allocator);
        const c_val = c1.constantValue().?;
        var c0 = try poly.coeffInVar(allocator, v, 0);
        defer c0.deinit(allocator);
        const repl = try c0.scale(allocator, -1.0 / c_val);
        return .{ .var_id = v, .repl = repl };
    }

    pub fn solveWithBudget(self: *NlsatSolver, max_conflicts: u64) Allocator.Error!NlsatResult {
        if (self.unsat_at_root) return .unsat;
        if (!self.enable_preprocessing or self.num_vars == 0 or self.atoms.items.len == 0) {
            return self.solveRawWithBudget(max_conflicts);
        }

        for (self.clauses.items) |cl| {
            if (cl.len == 0) return .unsat;
        }

        const n_atoms = self.atoms.items.len;
        const work_polys = try self.allocator.alloc(MultiPoly, n_atoms);
        var built_wp: usize = 0;
        defer {
            for (work_polys[0..built_wp]) |*p| p.deinit(self.allocator);
            self.allocator.free(work_polys);
        }
        const work_kinds = try self.allocator.alloc(SignKind, n_atoms);
        defer self.allocator.free(work_kinds);

        for (self.atoms.items, 0..) |at, idx| {
            work_polys[idx] = try at.poly.clone(self.allocator);
            work_kinds[idx] = at.kind;
            built_wp = idx + 1;
        }

        var eliminated: [max_vars]bool = .{false} ** max_vars;
        var elim_steps: std.ArrayList(ElimStep) = .empty;
        defer {
            for (elim_steps.items) |*es| es.poly.deinit(self.allocator);
            elim_steps.deinit(self.allocator);
        }

        // Extra equalities/inequalities synthesized by Buchberger S-polynomials (`g_k == 0`):
        var extra_eqs: std.ArrayList(MultiPoly) = .empty;
        defer {
            for (extra_eqs.items) |*ep| ep.deinit(self.allocator);
            extra_eqs.deinit(self.allocator);
        }

        const gb_cfg: BuchbergerConfig = .{
            .max_spolys = 48,
            .max_basis = 24,
            .max_degree = 4,
            .max_terms = 24,
            .max_reduction_steps = 32,
        };

        // Pass 1: Coupled Linear Substitution + Bounded Buchberger Gröbner Ideal Reduction
        // + Isolated Pure-Square Real Existential Projection (`c*x^2 + r == 0 <=> r/c <= 0`)!
        var outer_round: usize = 0;
        var outer_progress = true;
        while (outer_progress and outer_round < 6) : (outer_round += 1) {
            outer_progress = false;

            // 1a. Iterative unit linear & compact-quadratic substitution across both unit clauses & `extra_eqs`:
            var lin_progress = true;
            while (lin_progress) {
                lin_progress = false;
                for (self.clauses.items) |cl| {
                    if (cl.len != 1) continue;
                    const lit = cl[0];
                    const aidx = atomOf(lit);
                    const base_k = work_kinds[aidx];
                    const eff_k = if (isNegAtom(lit)) base_k.negate() else base_k;
                    if (eff_k != .eq) continue;

                    const poly = work_polys[aidx];
                    if (poly.terms.len == 0) continue;
                    if (try tryExtractLinearElimVar(self.allocator, poly, self.num_vars, &eliminated)) |step| {
                        var repl = step.repl;
                        errdefer repl.deinit(self.allocator);
                        for (0..n_atoms) |i| {
                            if (work_polys[i].degreeIn(step.var_id) > 0) {
                                const next_p = try work_polys[i].substituteVar(self.allocator, step.var_id, repl);
                                work_polys[i].deinit(self.allocator);
                                work_polys[i] = next_p;
                            }
                        }
                        for (extra_eqs.items) |*ep| {
                            if (ep.degreeIn(step.var_id) > 0) {
                                const next_p = try ep.substituteVar(self.allocator, step.var_id, repl);
                                ep.deinit(self.allocator);
                                ep.* = next_p;
                            }
                        }
                        eliminated[step.var_id] = true;
                        try elim_steps.append(self.allocator, .{ .var_id = step.var_id, .kind = .exact_poly, .poly = repl });
                        self.stats.eliminated_vars += 1;
                        lin_progress = true;
                        outer_progress = true;
                        break;
                    }
                }
                if (lin_progress) continue;

                for (extra_eqs.items) |ep| {
                    if (ep.terms.len == 0) continue;
                    if (try tryExtractLinearElimVar(self.allocator, ep, self.num_vars, &eliminated)) |step| {
                        var repl = step.repl;
                        errdefer repl.deinit(self.allocator);
                        for (0..n_atoms) |i| {
                            if (work_polys[i].degreeIn(step.var_id) > 0) {
                                const next_p = try work_polys[i].substituteVar(self.allocator, step.var_id, repl);
                                work_polys[i].deinit(self.allocator);
                                work_polys[i] = next_p;
                            }
                        }
                        for (extra_eqs.items) |*dep| {
                            if (dep.degreeIn(step.var_id) > 0) {
                                const next_p = try dep.substituteVar(self.allocator, step.var_id, repl);
                                dep.deinit(self.allocator);
                                dep.* = next_p;
                            }
                        }
                        eliminated[step.var_id] = true;
                        try elim_steps.append(self.allocator, .{ .var_id = step.var_id, .kind = .exact_poly, .poly = repl });
                        self.stats.eliminated_vars += 1;
                        lin_progress = true;
                        outer_progress = true;
                        break;
                    }
                }
            }

            // 1b. Bounded Buchberger Gröbner Basis & Normal-Form Ideal Reduction:
            if (self.enable_groebner) {
                var eq_inputs: std.ArrayList(MultiPoly) = .empty;
                defer eq_inputs.deinit(self.allocator);
                var is_unit_eq_atom = try self.allocator.alloc(bool, n_atoms);
                defer self.allocator.free(is_unit_eq_atom);
                @memset(is_unit_eq_atom, false);

                for (self.clauses.items) |cl| {
                    if (cl.len != 1) continue;
                    const lit = cl[0];
                    const aidx = atomOf(lit);
                    const eff_k = if (isNegAtom(lit)) work_kinds[aidx].negate() else work_kinds[aidx];
                    if (eff_k == .eq) {
                        is_unit_eq_atom[aidx] = true;
                        if (!work_polys[aidx].isZero()) {
                            try eq_inputs.append(self.allocator, work_polys[aidx]);
                        }
                    }
                }
                for (extra_eqs.items) |ep| {
                    if (!ep.isZero()) try eq_inputs.append(self.allocator, ep);
                }

                if (eq_inputs.items.len > 0) {
                    var gres = try poly_mod.computeBoundedGroebnerBasis(self.allocator, eq_inputs.items, .grlex, gb_cfg);
                    defer gres.deinit(self.allocator);
                    switch (gres) {
                        .inconsistent => return .unsat,
                        .basis => |gb| {
                            self.stats.groebner_spolys += gb.spolys_computed;
                            self.stats.groebner_reductions += gb.reductions;

                            // Retain any newly derived linear / quadratic basis equalities in `extra_eqs`:
                            for (gb.polys) |gp| {
                                var already_known = false;
                                for (eq_inputs.items) |orig_ep| {
                                    if (MultiPoly.approxEqualUpToSign(orig_ep, gp)) {
                                        already_known = true;
                                        break;
                                    }
                                }
                                if (!already_known and gp.maxTotalDegree() <= 2) {
                                    var cp = try gp.clone(self.allocator);
                                    errdefer cp.deinit(self.allocator);
                                    try extra_eqs.append(self.allocator, cp);
                                    outer_progress = true;
                                }
                            }

                            // Reduce all non-equality atoms modulo `gb.polys`!
                            // (Keeping unit equality atoms intact unless reduced modulo OTHER basis elements
                            // preserves exact system equivalence while collapsing inequalities!)
                            for (0..n_atoms) |i| {
                                if (is_unit_eq_atom[i] or work_polys[i].isZero()) continue;
                                var red = try poly_mod.reduceModuloBasis(self.allocator, work_polys[i], gb.polys, .grlex, gb_cfg);
                                if (red.steps > 0) {
                                    self.stats.groebner_reductions += red.steps;
                                    work_polys[i].deinit(self.allocator);
                                    work_polys[i] = red.poly;
                                    outer_progress = true;
                                } else {
                                    red.poly.deinit(self.allocator);
                                }
                            }
                        },
                    }
                }
            }

            // 1c. Isolated Pure-Square Real Existential Projection:
            // If `x_v` occurs ONLY in a single unit equality `c_2 * x_v^2 + r(x_{-v}) == 0` (`c_2 != 0`)
            // and has degree 0 in all other `work_polys`, then over `R`:
            //   `exists x_v in R: c_2 * x_v^2 + r == 0`  <=>  `(r / c_2) <= 0`
            // with witness `x_v = sqrt(max(0, -r / c_2))`!
            sq_scan: for (0..self.num_vars) |vv| {
                const v: VarId = @intCast(vv);
                if (eliminated[v]) continue;

                var owner_atom: ?usize = null;
                for (0..n_atoms) |i| {
                    if (work_polys[i].degreeIn(v) > 0) {
                        if (owner_atom != null) continue :sq_scan;
                        owner_atom = i;
                    }
                }
                const aidx = owner_atom orelse continue;

                // Ensure `aidx` is asserted as a positive unit `.eq` clause and not referenced elsewhere:
                var unit_pos_eq = false;
                for (self.clauses.items) |cl| {
                    if (cl.len == 1 and atomOf(cl[0]) == aidx) {
                        const eff_k = if (isNegAtom(cl[0])) work_kinds[aidx].negate() else work_kinds[aidx];
                        if (eff_k == .eq and !isNegAtom(cl[0]) and work_kinds[aidx] == .eq) {
                            unit_pos_eq = true;
                        } else {
                            continue :sq_scan;
                        }
                    } else {
                        for (cl) |lit| {
                            if (atomOf(lit) == aidx) continue :sq_scan;
                        }
                    }
                }
                if (!unit_pos_eq) continue;

                const poly = work_polys[aidx];
                if (poly.degreeIn(v) != 2) continue;
                var c1 = try poly.coeffInVar(self.allocator, v, 1);
                const c1_zero = c1.isZero();
                c1.deinit(self.allocator);
                if (!c1_zero) continue;

                var c2 = try poly.coeffInVar(self.allocator, v, 2);
                defer c2.deinit(self.allocator);
                const c2_val = c2.constantValue() orelse continue;
                if (@abs(c2_val) <= 1e-9) continue;

                var c0 = try poly.coeffInVar(self.allocator, v, 0);
                defer c0.deinit(self.allocator);

                // `x_v^2 == -c0 / c2_val` requires `(c0 / c2_val) <= 0`!
                var ineq_p = try c0.scale(self.allocator, 1.0 / c2_val);
                {
                    errdefer ineq_p.deinit(self.allocator);
                    var witness_radicand = try c0.scale(self.allocator, -1.0 / c2_val);
                    errdefer witness_radicand.deinit(self.allocator);
                    try elim_steps.append(self.allocator, .{
                        .var_id = v,
                        .kind = .sqrt_nonneg,
                        .poly = witness_radicand,
                    });
                }

                // Clean `v` from `extra_eqs` if present (it came from `poly` itself):
                for (extra_eqs.items) |*ep| {
                    if (ep.degreeIn(v) > 0) {
                        ep.deinit(self.allocator);
                        ep.* = MultiPoly.zero();
                    }
                }

                work_polys[aidx].deinit(self.allocator);
                work_polys[aidx] = ineq_p;
                work_kinds[aidx] = .le;
                eliminated[v] = true;
                self.stats.eliminated_vars += 1;
                outer_progress = true;
                break :sq_scan;
            }
        }

        // Pass 2: Unit-clause interval propagation + sum-of-even-powers definiteness contradiction pruning.
        var var_lo: [max_vars]f64 = .{-std.math.inf(f64)} ** max_vars;
        var var_hi: [max_vars]f64 = .{std.math.inf(f64)} ** max_vars;

        var bound_pass: usize = 0;
        while (bound_pass < 3) : (bound_pass += 1) {
            for (self.clauses.items) |cl| {
                if (cl.len != 1) continue;
                const lit = cl[0];
                const aidx = atomOf(lit);
                const base_k = work_kinds[aidx];
                const eff_k = if (isNegAtom(lit)) base_k.negate() else base_k;
                const poly = work_polys[aidx];

                var single_v: ?VarId = null;
                var multi_v = false;
                for (poly.terms) |m| {
                    for (0..self.num_vars) |vv| {
                        if (m.exp[vv] > 0) {
                            const vid: VarId = @intCast(vv);
                            if (single_v == null) single_v = vid else if (single_v.? != vid) multi_v = true;
                        }
                    }
                }
                if (!multi_v) {
                    if (single_v) |sv| {
                        if (poly.degreeIn(sv) == 1) {
                            var a_c: f64 = 0.0;
                            var b_c: f64 = 0.0;
                            for (poly.terms) |m| {
                                if (m.exp[sv] == 1) a_c += m.coeff else b_c += m.coeff;
                            }
                            if (@abs(a_c) > 1e-12) {
                                const root = -b_c / a_c;
                                switch (eff_k) {
                                    .eq => {
                                        var_lo[sv] = @max(var_lo[sv], root - 1e-12);
                                        var_hi[sv] = @min(var_hi[sv], root + 1e-12);
                                    },
                                    .le, .lt => {
                                        if (a_c > 0.0) var_hi[sv] = @min(var_hi[sv], root) else var_lo[sv] = @max(var_lo[sv], root);
                                    },
                                    .ge, .gt => {
                                        if (a_c > 0.0) var_lo[sv] = @max(var_lo[sv], root) else var_hi[sv] = @min(var_hi[sv], root);
                                    },
                                    .ne => {},
                                }
                            }
                        }
                    }
                }

                if (eff_k == .le or eff_k == .lt or eff_k == .eq) {
                    var all_pos_even = poly.terms.len > 0;
                    var c0_val: f64 = 0.0;
                    for (poly.terms) |m| {
                        if (m.totalDegree() == 0) {
                            c0_val += m.coeff;
                        } else {
                            if (m.coeff < 0.0) all_pos_even = false;
                            for (m.exp) |e| if ((e & 1) != 0) {
                                all_pos_even = false;
                            };
                        }
                    }
                    if (all_pos_even) {
                        if ((eff_k == .lt and c0_val >= 0.0) or ((eff_k == .le or eff_k == .eq) and c0_val > 1e-12)) {
                            return .unsat;
                        }
                        if (c0_val < 0.0) {
                            for (poly.terms) |m| {
                                if (m.totalDegree() == 2 and m.coeff > 1e-12) {
                                    for (0..self.num_vars) |vv| {
                                        if (m.exp[vv] == 2) {
                                            const rad = @sqrt((-c0_val) / m.coeff) + 1e-9;
                                            var_lo[vv] = @max(var_lo[vv], -rad);
                                            var_hi[vv] = @min(var_hi[vv], rad);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                for (0..self.num_vars) |vv| {
                    if (var_lo[vv] > var_hi[vv] + 1e-10) return .unsat;
                }
            }
        }

        for (self.clauses.items) |cl| {
            if (cl.len != 1) continue;
            const lit = cl[0];
            const aidx = atomOf(lit);
            const base_k = work_kinds[aidx];
            const eff_k = if (isNegAtom(lit)) base_k.negate() else base_k;
            if (evalPolyInterval(work_polys[aidx], &var_lo, &var_hi)) |iv| {
                const margin: f64 = 1e-9 * (1.0 + @max(@abs(iv.lo), @abs(iv.hi)));
                switch (eff_k) {
                    .lt => if (iv.lo >= margin) return .unsat,
                    .le => if (iv.lo > margin) return .unsat,
                    .gt => if (iv.hi <= -margin) return .unsat,
                    .ge => if (iv.hi < -margin) return .unsat,
                    .eq => if (iv.lo > margin or iv.hi < -margin) return .unsat,
                    .ne => if (@abs(iv.lo) == 0.0 and @abs(iv.hi) == 0.0 and work_polys[aidx].terms.len == 0) return .unsat,
                }
            }
        }

        // Pass 3: Even-power quadratic symmetry reduction (`x_v^{2k} -> u_v^k` with `u_v >= 0`).
        var even_reduced: [max_vars]bool = .{false} ** max_vars;
        for (0..self.num_vars) |vv| {
            const v: VarId = @intCast(vv);
            if (eliminated[v]) continue;
            var has_pos_deg = false;
            var all_even = true;
            for (0..n_atoms) |i| {
                for (work_polys[i].terms) |m| {
                    const e = m.exp[v];
                    if (e > 0) {
                        has_pos_deg = true;
                        if ((e & 1) != 0) {
                            all_even = false;
                            break;
                        }
                    }
                }
                if (!all_even) break;
            }
            if (all_even) {
                for (extra_eqs.items) |ep| {
                    for (ep.terms) |m| {
                        const e = m.exp[v];
                        if (e > 0) {
                            has_pos_deg = true;
                            if ((e & 1) != 0) {
                                all_even = false;
                                break;
                            }
                        }
                    }
                    if (!all_even) break;
                }
            }
            if (has_pos_deg and all_even) {
                for (0..n_atoms) |i| {
                    if (work_polys[i].degreeIn(v) > 0) {
                        const hp = try work_polys[i].halveVarExponent(self.allocator, v);
                        work_polys[i].deinit(self.allocator);
                        work_polys[i] = hp;
                    }
                }
                for (extra_eqs.items) |*ep| {
                    if (ep.degreeIn(v) > 0) {
                        const hp = try ep.halveVarExponent(self.allocator, v);
                        ep.deinit(self.allocator);
                        ep.* = hp;
                    }
                }
                even_reduced[v] = true;
                self.stats.even_reduced_vars += 1;
            }
        }

        // Pass 4: Active variable compaction + Brown/McCallum degree-aware variable ordering.
        var active_vars: [max_vars]VarId = .{0} ** max_vars;
        var max_deg_v: [max_vars]usize = .{0} ** max_vars;
        var sum_tdeg_v: [max_vars]usize = .{0} ** max_vars;
        var occ_v: [max_vars]usize = .{0} ** max_vars;

        for (0..n_atoms) |i| {
            for (work_polys[i].terms) |m| {
                const td: usize = m.totalDegree();
                for (0..self.num_vars) |vv| {
                    const e = m.exp[vv];
                    if (e > 0) {
                        if (e > max_deg_v[vv]) max_deg_v[vv] = e;
                        sum_tdeg_v[vv] += td;
                        occ_v[vv] += 1;
                    }
                }
            }
        }
        for (extra_eqs.items) |ep| {
            for (ep.terms) |m| {
                const td: usize = m.totalDegree();
                for (0..self.num_vars) |vv| {
                    const e = m.exp[vv];
                    if (e > 0) {
                        if (e > max_deg_v[vv]) max_deg_v[vv] = e;
                        sum_tdeg_v[vv] += td;
                        occ_v[vv] += 1;
                    }
                }
            }
        }

        var active_cnt: u8 = 0;
        for (0..self.num_vars) |vv| {
            const v: VarId = @intCast(vv);
            if (!eliminated[v] and (max_deg_v[vv] > 0 or even_reduced[vv])) {
                active_vars[active_cnt] = v;
                active_cnt += 1;
            }
        }

        var si: usize = 1;
        while (si < active_cnt) : (si += 1) {
            const cur = active_vars[si];
            var sj: usize = si;
            while (sj > 0) {
                const prev = active_vars[sj - 1];
                const cur_heavier = if (max_deg_v[cur] != max_deg_v[prev])
                    max_deg_v[cur] > max_deg_v[prev]
                else if (sum_tdeg_v[cur] != sum_tdeg_v[prev])
                    sum_tdeg_v[cur] > sum_tdeg_v[prev]
                else
                    occ_v[cur] > occ_v[prev];
                if (!cur_heavier) break;
                active_vars[sj] = prev;
                sj -= 1;
            }
            active_vars[sj] = cur;
        }

        var old_to_new: [max_vars]u8 = .{0} ** max_vars;
        for (0..active_cnt) |nidx| {
            old_to_new[active_vars[nidx]] = @intCast(nidx);
        }

        var sub = NlsatSolver.init(self.allocator);
        sub.enable_preprocessing = false;
        sub.enable_groebner = false;
        sub.num_vars = active_cnt;
        defer sub.deinit();

        const atom_map = try self.allocator.alloc(AtomId, n_atoms);
        defer self.allocator.free(atom_map);
        for (0..n_atoms) |i| {
            var perm_p = try work_polys[i].permuteVars(self.allocator, &old_to_new);
            defer perm_p.deinit(self.allocator);
            atom_map[i] = try sub.addAtom(perm_p, work_kinds[i]);
        }

        var tmp_lits: std.ArrayList(AtomLit) = .empty;
        defer tmp_lits.deinit(self.allocator);
        for (self.clauses.items, self.clause_scopes.items) |cl, cl_scope| {
            tmp_lits.clearRetainingCapacity();
            for (cl) |lit| {
                const mapped_aid = atom_map[atomOf(lit)];
                try tmp_lits.append(self.allocator, if (isNegAtom(lit)) negAtom(mapped_aid) else posAtom(mapped_aid));
            }
            try sub.addClauseScoped(tmp_lits.items, cl_scope, false);
        }

        for (extra_eqs.items) |ep| {
            if (ep.isZero()) continue;
            var perm_ep = try ep.permuteVars(self.allocator, &old_to_new);
            defer perm_ep.deinit(self.allocator);
            const eq_aid = try sub.addAtom(perm_ep, .eq);
            // Extra Gröbner equalities depend on active unit clauses -> tag with `self.scope_depth`:
            try sub.addClauseScoped(&.{posAtom(eq_aid)}, self.scope_depth, false);
        }

        for (0..active_cnt) |nidx| {
            const ov = active_vars[nidx];
            if (even_reduced[ov]) {
                var vp = try MultiPoly.variable(self.allocator, @intCast(nidx));
                defer vp.deinit(self.allocator);
                var neg_vp = try vp.neg(self.allocator);
                defer neg_vp.deinit(self.allocator);
                const ge0_aid = try sub.addAtom(neg_vp, .le);
                try sub.addClauseScoped(&.{posAtom(ge0_aid)}, 0, false);
            }
        }

        var sub_res = try sub.solveRawWithBudget(max_conflicts);
        self.stats.stages_entered += sub.stats.stages_entered;
        self.stats.cad_conflicts += sub.stats.cad_conflicts;
        self.stats.learned_clauses += sub.stats.learned_clauses;
        self.stats.projected_polys += sub.stats.projected_polys;
        self.stats.subbox_hits += sub.stats.subbox_hits;

        // Lift any persistent (`cl_scope <= self.scope_depth`) learned CAD lemmas over non-even-reduced
        // variables back into `self` so subsequent incremental `push`/`pop`/`solveAssuming` queries reuse them!
        if (elim_steps.items.len == 0) {
            errdefer sub_res.deinit(self.allocator);
            var any_even = false;
            for (even_reduced) |er| if (er) {
                any_even = true;
            };
            if (!any_even) {
                for (sub.clauses.items, sub.clause_scopes.items, sub.clause_is_learned.items) |scl, s_scope, is_lrn| {
                    if (!is_lrn or s_scope > self.scope_depth) continue;
                    tmp_lits.clearRetainingCapacity();
                    for (scl) |slit| {
                        const satom = sub.atoms.items[atomOf(slit)];
                        var inv_p = try satom.poly.permuteVars(self.allocator, &active_vars);
                        defer inv_p.deinit(self.allocator);
                        const self_aid = try self.addAtom(inv_p, satom.kind);
                        try tmp_lits.append(self.allocator, if (isNegAtom(slit)) negAtom(self_aid) else posAtom(self_aid));
                    }
                    // Deduplicate before caching on `self`:
                    var dup_cl = false;
                    for (self.clauses.items) |ecl| {
                        if (std.mem.eql(AtomLit, ecl, tmp_lits.items)) {
                            dup_cl = true;
                            break;
                        }
                    }
                    if (!dup_cl) {
                        try self.addClauseScoped(tmp_lits.items, s_scope, true);
                    }
                }
            }
        }

        switch (sub_res) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => |sub_vals| {
                defer self.allocator.free(sub_vals);
                const full_vals = try self.allocator.alloc(f64, self.num_vars);
                errdefer self.allocator.free(full_vals);
                @memset(full_vals, 0.0);

                for (0..active_cnt) |nidx| {
                    const ov = active_vars[nidx];
                    const raw_v = sub_vals[nidx];
                    full_vals[ov] = if (even_reduced[ov]) @sqrt(@max(0.0, raw_v)) else raw_v;
                }

                var es_idx = elim_steps.items.len;
                while (es_idx > 0) {
                    es_idx -= 1;
                    const step = elim_steps.items[es_idx];
                    const pv = step.poly.evalFull(full_vals);
                    full_vals[step.var_id] = switch (step.kind) {
                        .exact_poly => pv,
                        .sqrt_nonneg => @sqrt(@max(0.0, pv)),
                    };
                }

                self.polishModel(full_vals);
                if (self.allClausesSatisfied(full_vals, 1e-6)) {
                    return .{ .sat = full_vals };
                }
                self.allocator.free(full_vals);
                return self.solveRawWithBudget(max_conflicts);
            },
        }
    }

    pub fn solveRawWithBudget(self: *NlsatSolver, max_conflicts: u64) Allocator.Error!NlsatResult {
        if (self.unsat_at_root) return .unsat;

        for (self.clauses.items) |cl| {
            if (cl.len == 0) return .unsat;
            var has_var = false;
            var const_sat = false;
            for (cl) |lit| {
                if (self.atoms.items[atomOf(lit)].max_var != null) {
                    has_var = true;
                } else if (self.evalLitAt(lit, &.{}, 1e-12)) {
                    const_sat = true;
                    break;
                }
            }
            if (!has_var and !const_sat) return .unsat;
        }

        if (self.num_vars == 0) {
            return .{ .sat = try self.allocator.alloc(f64, 0) };
        }

        // Fast Stage-0 Sum-of-Squares (SOS) & Non-Negative Orthant Cone Definiteness Refutation:
        {
            var nonneg_var = [_]bool{false} ** max_vars;
            for (self.clauses.items) |cl| {
                if (cl.len != 1) continue;
                const lit = cl[0];
                const atom = self.atoms.items[atomOf(lit)];
                if (atom.poly.terms.len != 1) continue;
                const m = atom.poly.terms[0];
                var single_v: ?u8 = null;
                var total_deg: u16 = 0;
                for (0..self.num_vars) |v| {
                    if (m.exp[v] != 0) {
                        if (single_v != null) {
                            single_v = null;
                            total_deg = 99;
                            break;
                        }
                        single_v = @intCast(v);
                        total_deg = m.exp[v];
                    }
                }
                if (single_v != null and total_deg == 1) {
                    const neg = isNegAtom(lit);
                    const eff_ge = (!neg and (atom.kind == .ge or atom.kind == .gt)) or
                        (neg and (atom.kind == .lt or atom.kind == .le));
                    const eff_le = (!neg and (atom.kind == .le or atom.kind == .lt)) or
                        (neg and (atom.kind == .gt or atom.kind == .ge));
                    if ((m.coeff > 0.0 and eff_ge) or (m.coeff < 0.0 and eff_le)) {
                        nonneg_var[single_v.?] = true;
                    }
                }
            }

            for (self.clauses.items) |cl| {
                var any_possible = false;
                for (cl) |lit| {
                    const atom = self.atoms.items[atomOf(lit)];
                    var const_c: f64 = 0.0;
                    var all_ge = true;
                    var all_le = true;
                    for (atom.poly.terms) |m| {
                        var is_const = true;
                        var odd_nonneg = true;
                        for (0..self.num_vars) |v| {
                            if (m.exp[v] != 0) {
                                is_const = false;
                                if ((m.exp[v] & 1) == 1 and !nonneg_var[v]) {
                                    odd_nonneg = false;
                                }
                            }
                        }
                        if (is_const) {
                            const_c += m.coeff;
                        } else if (!odd_nonneg) {
                            all_ge = false;
                            all_le = false;
                            break;
                        } else if (m.coeff > 0.0) {
                            all_le = false;
                        } else if (m.coeff < 0.0) {
                            all_ge = false;
                        }
                    }

                    const neg = isNegAtom(lit);
                    var impossible = false;
                    if (all_ge) {
                        impossible = switch (atom.kind) {
                            .lt => if (!neg) const_c >= -1e-14 else false,
                            .le => if (!neg) const_c > 1e-12 else false,
                            .eq => if (!neg) const_c > 1e-12 else false,
                            .ge => if (neg) const_c >= -1e-14 else false,
                            .gt => if (neg) const_c > 1e-12 else false,
                            .ne => false,
                        };
                    }
                    if (!impossible and all_le) {
                        impossible = switch (atom.kind) {
                            .gt => if (!neg) const_c <= 1e-14 else false,
                            .ge => if (!neg) const_c < -1e-12 else false,
                            .eq => if (!neg) const_c < -1e-12 else false,
                            .le => if (neg) const_c <= 1e-14 else false,
                            .lt => if (neg) const_c < -1e-12 else false,
                            .ne => false,
                        };
                    }
                    if (!impossible) {
                        any_possible = true;
                        break;
                    }
                }
                if (!any_possible) return .unsat;
            }
        }

        const vals = try self.allocator.alloc(f64, self.num_vars);
        errdefer self.allocator.free(vals);
        @memset(vals, 0.0);

        var stage_clauses: std.ArrayList(usize) = .empty;
        defer stage_clauses.deinit(self.allocator);
        var samples: std.ArrayList(f64) = .empty;
        defer samples.deinit(self.allocator);
        var is_open: std.ArrayList(bool) = .empty;
        defer is_open.deinit(self.allocator);

        var stage: u8 = 0;
        var conflicts: u64 = 0;

        stage_loop: while (stage < self.num_vars) {
            if (conflicts >= max_conflicts) {
                self.allocator.free(vals);
                return .unknown;
            }
            self.stats.stages_entered += 1;

            // Fast O(1) Conflict-Driven Sub-Box Check:
            if (self.findMatchingConflictSubBox(stage, vals[0..stage])) |bt| {
                self.stats.subbox_hits += 1;
                stage = bt;
                continue :stage_loop;
            }

            stage_clauses.clearRetainingCapacity();
            for (self.clauses.items, 0..) |cl, cidx| {
                if (self.clauseSatisfiedBeforeStage(cl, stage, vals)) continue;
                const hi = self.clauseMaxUnassignedStage(cl, stage);
                if (hi == null) {
                    if (stage == 0) {
                        self.allocator.free(vals);
                        return .unsat;
                    }
                    stage -= 1;
                    continue :stage_loop;
                }
                if (hi.? == stage) {
                    try stage_clauses.append(self.allocator, cidx);
                }
            }

            if (stage_clauses.items.len == 0) {
                vals[stage] = 0.0;
                stage += 1;
                continue;
            }

            if (try self.findStageSampleOrRoots(stage, vals[0..stage], stage_clauses.items, &samples, &is_open)) |witness_v| {
                vals[stage] = witness_v;
                stage += 1;
                continue;
            }

            self.stats.cad_conflicts += 1;
            conflicts += 1;
            if (stage == 0) {
                self.allocator.free(vals);
                return .unsat;
            }

            const learned_ok = try self.learnStageConflictClause(
                stage,
                vals[0..stage],
                stage_clauses.items,
                samples.items,
                is_open.items,
            );
            if (!learned_ok) {
                self.allocator.free(vals);
                return .unsat;
            }

            const newest_cl = self.clauses.items[self.clauses.items.len - 1];
            var bt_stage: u8 = 0;
            for (newest_cl) |lit| {
                if (self.atoms.items[atomOf(lit)].max_var) |mv| {
                    if (mv > bt_stage) bt_stage = mv;
                }
            }
            stage = @min(stage - 1, bt_stage);
        }

        self.polishModel(vals);
        return .{ .sat = vals };
    }

    /// Exact Subresultant-PRS + Sturm CAD solver over `NlsatSolver`'s unit polynomial constraints (1D–4D).
    /// Certifies every `.sat` witness with 100% exact `BigRat` / `AlgebraicReal` arithmetic (never `f64`-only)!
    pub fn solveExactCad(
        self: *const NlsatSolver,
        allocator: Allocator,
        cfg: alg_real.CadConfig,
    ) Allocator.Error!alg_real.MultiSolveResult {
        var cons: std.ArrayList(alg_real.MultiConstraint) = .empty;
        defer {
            for (cons.items) |*c| c.deinit(allocator);
            cons.deinit(allocator);
        }
        for (self.clauses.items) |cl| {
            if (cl.len != 1) return .unknown;
            const lit = cl[0];
            const atom = self.atoms.items[atomOf(lit)];
            const raw_kind = if (isNegAtom(lit)) atom.kind.negate() else atom.kind;
            const ekind: alg_real.SignKind = switch (raw_kind) {
                .eq => .eq,
                .ne => .ne,
                .lt => .lt,
                .le => .le,
                .gt => .gt,
                .ge => .ge,
            };
            const ep = (try multiPolyToExact(allocator, atom.poly)) orelse return .unknown;
            errdefer {
                var tmp = ep;
                tmp.deinit(allocator);
            }
            try cons.append(allocator, .{ .poly = ep, .kind = ekind });
        }
        return alg_real.solveMultivariateAlgebraicSystem(allocator, self.num_vars, cons.items, cfg);
    }
};

fn multiPolyToExact(allocator: Allocator, p: MultiPoly) Allocator.Error!?alg_real.ExactMultiPoly {
    var out: alg_real.ExactMultiPoly = .zero;
    errdefer out.deinit(allocator);
    var pows: [max_vars]alg_real.MonoPower = undefined;
    for (p.terms) |t| {
        if (!std.math.isFinite(t.coeff)) {
            out.deinit(allocator);
            return null;
        }
        var c = rat_simplex.BigRat.fromF64Exact(allocator, t.coeff) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.NonFinite => {
                out.deinit(allocator);
                return null;
            },
        };
        defer c.deinit();
        var pn: usize = 0;
        for (0..max_vars) |vi| {
            if (t.exp[vi] > 0) {
                pows[pn] = .{ .var_id = @intCast(vi), .exp = t.exp[vi] };
                pn += 1;
            }
        }
        try out.addTerm(allocator, &c, pows[0..pn]);
    }
    return out;
}
