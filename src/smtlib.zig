const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const lia_mod = @import("lia.zig");
const bv_mod = @import("bv.zig");
const bv_prop_mod = @import("bv_prop.zig");
const fp_mod = @import("fp.zig");
const fp_mixed_mod = @import("fp_mixed.zig");
const smt_mod = @import("smt.zig");
const expr = @import("expr.zig");
const quant_mod = @import("quant.zig");
const arrays_mod = @import("arrays.zig");
const abv_memory_mod = @import("abv_memory.zig");
const omt_mod = @import("omt.zig");
const dt_mod = @import("datatypes.zig");
const str_mod = @import("strings.zig");
const mbqi_mod = @import("mbqi.zig");
const nia_mod = @import("nia.zig");
const nlsat_mod = @import("nlsat.zig");
const proof_mod = @import("proof.zig");
const proof_io = @import("proof_io.zig");
const portfolio_mod = @import("portfolio.zig");
const qe_mod = @import("qe.zig");
const chc_mod = @import("chc.zig");
const simplex_mod = @import("simplex.zig");
const trans_mod = @import("transcendental.zig");
const rat_simplex = @import("rational_simplex.zig");
const alg_real = @import("algebraic_real.zig");
const bv_simp_mod = @import("bv_simplify.zig");
const model_eval_mod = @import("model_eval.zig");

pub const SmtLibError = smt_mod.Error || fp_mod.FpError || error{
    ParseError,
    UnknownSymbol,
    TypeMismatch,
    UnsupportedCommand,
    UnsupportedTerm,
    ArityMismatch,
    NonLinearInt,
    NoModelAvailable,
    ProofUnavailable,
    ScopeUnderflow,
    DuplicateSymbol,
};

pub const Sort = union(enum) {
    bool_,
    int,
    bv: u8,
    fp: fp_mod.FpFormat,
    rounding_mode,
    uninterpreted: u32,
    array: arrays_mod.ArraySortId,
    datatype: dt_mod.DatatypeId,
    string,
    reglan,
    real,

    pub fn eql(a: Sort, b: Sort) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .bool_, .int, .string, .reglan, .real, .rounding_mode => true,
            .bv => |w| w == b.bv,
            .fp => |f| f == b.fp,
            .uninterpreted => |id| id == b.uninterpreted,
            .array => |id| id == b.array,
            .datatype => |id| id == b.datatype,
        };
    }
};

const LinearInt = struct {
    terms: std.ArrayList(lia_mod.Term) = .empty,
    constant: i128 = 0,
    euf_term: ?euf_mod.TermId = null, // non-null if directly represented as a single EUF term
    def_lit: ?sat.Lit = null,

    fn deinit(self: *LinearInt, allocator: Allocator) void {
        self.terms.deinit(allocator);
    }

    fn clone(self: *const LinearInt, allocator: Allocator) Allocator.Error!LinearInt {
        var copy: LinearInt = .{ .constant = self.constant, .euf_term = self.euf_term, .def_lit = self.def_lit };
        errdefer copy.deinit(allocator);
        try copy.terms.appendSlice(allocator, self.terms.items);
        return copy;
    }

    fn addScaled(self: *LinearInt, allocator: Allocator, other: *const LinearInt, scale: i128) SmtLibError!void {
        const c_scaled = expr.checkedMul(other.constant, scale) orelse return error.Overflow;
        self.constant = expr.checkedAdd(self.constant, c_scaled) orelse return error.Overflow;
        for (other.terms.items) |t| {
            const sc = expr.checkedMul(t.coeff, scale) orelse return error.Overflow;
            if (sc == 0) continue;
            var found = false;
            for (self.terms.items) |*dst| {
                if (dst.var_id == t.var_id) {
                    dst.coeff = expr.checkedAdd(dst.coeff, sc) orelse return error.Overflow;
                    found = true;
                    break;
                }
            }
            if (!found) {
                try self.terms.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
            }
        }
        self.euf_term = null;
    }

    fn isConst(self: *const LinearInt) ?i128 {
        for (self.terms.items) |t| if (t.coeff != 0) return null;
        return self.constant;
    }
};

const EvalVal = union(enum) {
    bool_: sat.Lit,
    int: LinearInt,
    bv: struct { val: bv_mod.BvVal, simp_id: ?bv_simp_mod.BvExprId = null, def_lit: ?sat.Lit = null },
    bv_wide: struct { width: u8, node: bv_prop_mod.NodeId, simp_id: ?bv_simp_mod.BvExprId = null, def_lit: ?sat.Lit = null },
    fp: struct { fmt: fp_mod.FpFormat, node: fp_mod.FpNodeId, def_lit: ?sat.Lit = null },
    rounding_mode: struct { id: fp_mod.FpRmId, def_lit: ?sat.Lit = null },
    uf: struct { sort_id: u32, term: euf_mod.TermId, def_lit: ?sat.Lit = null },
    array: struct { sort_id: arrays_mod.ArraySortId, term: ?euf_mod.TermId, word_arr: ?u32 = null, def_lit: ?sat.Lit = null },
    datatype: struct { sort_id: dt_mod.DatatypeId, term: euf_mod.TermId, def_lit: ?sat.Lit = null },
    string: struct { term: euf_mod.TermId, def_lit: ?sat.Lit = null },
    reglan: struct { id: str_mod.RegexId, def_lit: ?sat.Lit = null },
    real: LinearReal,

    fn deinit(self: *EvalVal, allocator: Allocator) void {
        if (self.* == .int) self.int.deinit(allocator);
        if (self.* == .real) self.real.deinit(allocator);
    }

    fn clone(self: *const EvalVal, allocator: Allocator) Allocator.Error!EvalVal {
        return switch (self.*) {
            .bool_ => |l| .{ .bool_ = l },
            .int => |*li| .{ .int = try li.clone(allocator) },
            .real => |*lr| .{ .real = try lr.clone(allocator) },
            .bv => |b| .{ .bv = b },
            .bv_wide => |bw| .{ .bv_wide = bw },
            .fp => |f| .{ .fp = f },
            .rounding_mode => |rm| .{ .rounding_mode = rm },
            .uf => |u| .{ .uf = u },
            .array => |a| .{ .array = a },
            .datatype => |d| .{ .datatype = d },
            .string => |s| .{ .string = s },
            .reglan => |r| .{ .reglan = r },
        };
    }

    fn defLit(self: *const EvalVal) ?sat.Lit {
        return switch (self.*) {
            .bool_ => null,
            .int => |*li| li.def_lit,
            .real => |*lr| lr.def_lit,
            .bv => |b| b.def_lit,
            .bv_wide => |bw| bw.def_lit,
            .fp => |f| f.def_lit,
            .rounding_mode => |rm| rm.def_lit,
            .uf => |u| u.def_lit,
            .array => |a| a.def_lit,
            .datatype => |d| d.def_lit,
            .string => |s| s.def_lit,
            .reglan => |r| r.def_lit,
        };
    }

    fn sortOf(self: *const EvalVal) Sort {
        return switch (self.*) {
            .bool_ => .bool_,
            .int => .int,
            .real => .real,
            .bv => |b| .{ .bv = b.val.width },
            .bv_wide => |bw| .{ .bv = bw.width },
            .fp => |f| .{ .fp = f.fmt },
            .rounding_mode => .rounding_mode,
            .uf => |u| .{ .uninterpreted = u.sort_id },
            .array => |a| .{ .array = a.sort_id },
            .datatype => |d| .{ .datatype = d.sort_id },
            .string => .string,
            .reglan => .reglan,
        };
    }
};

const LinearReal = struct {
    terms: std.ArrayList(nia_mod.NraSolver.Term) = .empty,
    constant: f64 = 0.0,
    rat_terms: std.ArrayList(rat_simplex.Term) = .empty,
    rat_const: rat_simplex.BigRat = rat_simplex.BigRat.zero,
    has_exact_rat: bool = true,
    def_lit: ?sat.Lit = null,

    fn deinit(self: *LinearReal, allocator: Allocator) void {
        self.terms.deinit(allocator);
        for (self.rat_terms.items) |*t| t.deinit();
        self.rat_terms.deinit(allocator);
        self.rat_const.deinit();
    }

    fn clone(self: *const LinearReal, allocator: Allocator) Allocator.Error!LinearReal {
        var copy: LinearReal = .{
            .constant = self.constant,
            .has_exact_rat = self.has_exact_rat,
            .def_lit = self.def_lit,
        };
        errdefer copy.deinit(allocator);
        try copy.terms.appendSlice(allocator, self.terms.items);
        if (self.has_exact_rat) {
            copy.rat_const = try self.rat_const.clone(allocator);
            for (self.rat_terms.items) |*t| {
                var tc = try t.clone(allocator);
                errdefer tc.deinit();
                try copy.rat_terms.append(allocator, tc);
            }
        }
        return copy;
    }

    fn appendRatTerm(self: *LinearReal, allocator: Allocator, var_id: u32, coeff: *const rat_simplex.BigRat) Allocator.Error!void {
        if (!self.has_exact_rat or coeff.isZero()) return;
        for (self.rat_terms.items, 0..) |*dst, idx| {
            if (dst.var_id == var_id) {
                const sum = try rat_simplex.BigRat.add(allocator, &dst.coeff, coeff);
                dst.coeff.deinit();
                if (sum.isZero()) {
                    _ = self.rat_terms.orderedRemove(idx);
                } else {
                    dst.coeff = sum;
                }
                return;
            }
        }
        var cc = try coeff.clone(allocator);
        errdefer cc.deinit();
        try self.rat_terms.append(allocator, .{ .var_id = var_id, .coeff = cc });
    }

    fn appendVar(self: *LinearReal, allocator: Allocator, var_id: u32, coeff: f64, rat_coeff: *const rat_simplex.BigRat) Allocator.Error!void {
        if (coeff != 0.0) {
            var found = false;
            for (self.terms.items, 0..) |*dst, idx| {
                if (dst.var_id == var_id) {
                    dst.coeff += coeff;
                    if (dst.coeff == 0.0) _ = self.terms.orderedRemove(idx);
                    found = true;
                    break;
                }
            }
            if (!found) try self.terms.append(allocator, .{ .var_id = var_id, .coeff = coeff });
        }
        try self.appendRatTerm(allocator, var_id, rat_coeff);
    }

    fn appendUnitVar(self: *LinearReal, allocator: Allocator, var_id: u32) Allocator.Error!void {
        try self.appendVar(allocator, var_id, 1.0, &rat_simplex.BigRat.one);
    }

    fn syncF64FromExactRat(self: *LinearReal, allocator: Allocator) Allocator.Error!void {
        if (!self.has_exact_rat) return;
        self.constant = self.rat_const.toF64Approx();
        self.terms.clearRetainingCapacity();
        for (self.rat_terms.items) |*rt| {
            const cf = rt.coeff.toF64Approx();
            if (cf != 0.0) {
                try self.terms.append(allocator, .{ .var_id = rt.var_id, .coeff = cf });
            }
        }
    }

    fn bigRatMatchesF64Exact(allocator: Allocator, r: *const rat_simplex.BigRat, f: f64) Allocator.Error!bool {
        if (!std.math.isFinite(f)) return false;
        var fr = rat_simplex.BigRat.fromF64Exact(allocator, f) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.NonFinite => return false,
        };
        defer fr.deinit();
        return rat_simplex.BigRat.eql(&fr, r);
    }

    fn linearFormsMatchF64Exact(
        allocator: Allocator,
        f64_terms: []const nia_mod.NraSolver.Term,
        f64_const: f64,
        rat_terms: []const rat_simplex.Term,
        rat_const: *const rat_simplex.BigRat,
    ) Allocator.Error!bool {
        if (!(try bigRatMatchesF64Exact(allocator, rat_const, f64_const))) return false;
        var nz_f: usize = 0;
        for (f64_terms) |ft| {
            if (!std.math.isFinite(ft.coeff)) return false;
            if (ft.coeff != 0.0) nz_f += 1;
        }
        var nz_r: usize = 0;
        for (rat_terms) |*rt| {
            if (!rt.coeff.isZero()) nz_r += 1;
        }
        if (nz_f != nz_r) return false;
        for (rat_terms) |*rt| {
            if (rt.coeff.isZero()) continue;
            var matched_cnt: usize = 0;
            for (f64_terms) |ft| {
                if (ft.var_id == rt.var_id and ft.coeff != 0.0) {
                    if (!(try bigRatMatchesF64Exact(allocator, &rt.coeff, ft.coeff))) return false;
                    matched_cnt += 1;
                }
            }
            if (matched_cnt != 1) return false;
        }
        return true;
    }

    fn matchesF64Exact(self: *const LinearReal, allocator: Allocator) Allocator.Error!bool {
        if (!self.has_exact_rat) return true;
        return linearFormsMatchF64Exact(allocator, self.terms.items, self.constant, self.rat_terms.items, &self.rat_const);
    }

    fn addScaledWithRat(
        self: *LinearReal,
        allocator: Allocator,
        other: *const LinearReal,
        scale: f64,
        rat_scale_opt: ?*const rat_simplex.BigRat,
    ) Allocator.Error!void {
        if (self.has_exact_rat and other.has_exact_rat and rat_scale_opt != null) {
            const rs_val = rat_scale_opt.?;
            if (rs_val.isZero()) return;
            var cprod = try rat_simplex.BigRat.mul(allocator, &other.rat_const, rs_val);
            defer cprod.deinit();
            const nc = try rat_simplex.BigRat.add(allocator, &self.rat_const, &cprod);
            self.rat_const.deinit();
            self.rat_const = nc;
            for (other.rat_terms.items) |*t| {
                var sc = try rat_simplex.BigRat.mul(allocator, &t.coeff, rs_val);
                defer sc.deinit();
                try self.appendRatTerm(allocator, t.var_id, &sc);
            }
            // Always recompute `f64` fields from exact `BigRat` so rounded scales (e.g. `1 + 10^-17`),
            // `+inf - +inf`, underflowed scales, and exact cancellations never leave stale/drifted `f64`!
            try self.syncF64FromExactRat(allocator);
            return;
        }
        self.has_exact_rat = false;
        if (scale != 0.0) {
            self.constant += other.constant * scale;
            for (other.terms.items) |t| {
                const sc = t.coeff * scale;
                if (sc == 0.0) continue;
                var found = false;
                for (self.terms.items, 0..) |*dst, idx| {
                    if (dst.var_id == t.var_id) {
                        dst.coeff += sc;
                        if (dst.coeff == 0.0) {
                            _ = self.terms.orderedRemove(idx);
                        }
                        found = true;
                        break;
                    }
                }
                if (!found) try self.terms.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
            }
        }
    }

    fn addScaled(self: *LinearReal, allocator: Allocator, other: *const LinearReal, scale: f64) Allocator.Error!void {
        if (scale == 1.0) return self.addScaledWithRat(allocator, other, 1.0, &rat_simplex.BigRat.one);
        if (scale == -1.0) return self.addScaledWithRat(allocator, other, -1.0, &rat_simplex.BigRat.neg_one);
        if (scale == 0.0) return;
        var rs_val = rat_simplex.BigRat.fromF64Exact(allocator, scale) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.NonFinite => return self.addScaledWithRat(allocator, other, scale, null),
        };
        defer rs_val.deinit();
        return self.addScaledWithRat(allocator, other, scale, &rs_val);
    }

    fn isConstRat(self: *const LinearReal) ?*const rat_simplex.BigRat {
        if (!self.has_exact_rat) return null;
        for (self.rat_terms.items) |*t| if (!t.coeff.isZero()) return null;
        return &self.rat_const;
    }

    fn isExactF64Mul(a: f64, b: f64) bool {
        if (!std.math.isFinite(a) or !std.math.isFinite(b)) return false;
        if (a == 0.0 or b == 0.0) return true;
        const p = a * b;
        // Require `|p| >= 2^-968` so `e_a + e_b >= -1074` (`floatTrueMin(f64)`), guaranteeing
        // any nonzero FMA residual `a * b - p` is an exact multiple of `2^-1074` and can NEVER
        // underflow to `0.0` inside `@mulAdd(f64, a, b, -p)`!
        if (!std.math.isFinite(p) or @abs(p) < 0x1.0p-968) return false;
        return @mulAdd(f64, a, b, -p) == 0.0;
    }

    fn isExactF64Add(a: f64, b: f64) bool {
        const s = a + b;
        if (!std.math.isFinite(s)) return false;
        const bp = s - a;
        const ap = s - bp;
        if (!std.math.isFinite(bp) or !std.math.isFinite(ap)) return false;
        const err = (a - ap) + (b - bp);
        return err == 0.0;
    }

    fn canAddScaledExact(self: *const LinearReal, other: *const LinearReal, scale: f64) bool {
        if (scale == 0.0) return true;
        if (!isExactF64Mul(other.constant, scale)) return false;
        if (!isExactF64Add(self.constant, other.constant * scale)) return false;
        for (other.terms.items) |t| {
            if (!isExactF64Mul(t.coeff, scale)) return false;
            const sc = t.coeff * scale;
            for (self.terms.items) |dst| {
                if (dst.var_id == t.var_id) {
                    if (!isExactF64Add(dst.coeff, sc)) return false;
                    break;
                }
            }
        }
        return true;
    }

    fn isConst(self: *const LinearReal) ?f64 {
        for (self.terms.items) |t| if (t.coeff != 0.0) return null;
        if (self.has_exact_rat) {
            for (self.rat_terms.items) |*t| if (!t.coeff.isZero()) return null;
        }
        return self.constant;
    }
};

const DtRole = union(enum) {
    none,
    ctor: struct { dt_id: dt_mod.DatatypeId, ctor_idx: u32 },
    selector: struct { dt_id: dt_mod.DatatypeId, ctor_idx: u32, field_idx: u32 },
    tester: struct { dt_id: dt_mod.DatatypeId, ctor_idx: u32 },
};

const FunDecl = struct {
    name: []u8,
    arg_sorts: []Sort,
    ret_sort: Sort,
    func_id: u32,
    dt_role: DtRole = .none,
    // For 0-arity constants:
    const_bool: ?sat.Lit = null,
    const_int_var: ?u32 = null,
    const_euf_term: ?euf_mod.TermId = null,
    const_bv: ?bv_mod.BvVal = null,
    const_bv_wide: ?struct { width: u8, node: bv_prop_mod.NodeId, var_ord: u32 } = null,
    const_fp_node: ?fp_mod.FpNodeId = null,
    const_rm_id: ?fp_mod.FpRmId = null,
    const_real_var: ?u32 = null,
};

const OwnedSExpr = union(enum) {
    atom: []u8,
    str_lit: []u8,
    list: []OwnedSExpr,

    fn fromBorrowed(allocator: Allocator, s: SExpr) Allocator.Error!OwnedSExpr {
        return switch (s) {
            .atom => |a| .{ .atom = try allocator.dupe(u8, a) },
            .str_lit => |st| .{ .str_lit = try allocator.dupe(u8, st) },
            .list => |items| blk: {
                const out = try allocator.alloc(OwnedSExpr, items.len);
                var n: usize = 0;
                errdefer {
                    for (out[0..n]) |*e| e.deinit(allocator);
                    allocator.free(out);
                }
                for (items, 0..) |it, i| {
                    out[i] = try fromBorrowed(allocator, it);
                    n = i + 1;
                }
                break :blk .{ .list = out };
            },
        };
    }

    fn toBorrowed(self: OwnedSExpr, allocator: Allocator) Allocator.Error!SExpr {
        return switch (self) {
            .atom => |a| .{ .atom = a },
            .str_lit => |st| .{ .str_lit = try allocator.dupe(u8, st) },
            .list => |items| blk: {
                const out = try allocator.alloc(SExpr, items.len);
                var n: usize = 0;
                errdefer {
                    for (out[0..n]) |*e| e.deinit(allocator);
                    allocator.free(out);
                }
                for (items, 0..) |it, i| {
                    out[i] = try it.toBorrowed(allocator);
                    n = i + 1;
                }
                break :blk .{ .list = out };
            },
        };
    }

    fn deinit(self: *OwnedSExpr, allocator: Allocator) void {
        switch (self.*) {
            .atom => |a| allocator.free(a),
            .str_lit => |s| allocator.free(s),
            .list => |items| {
                for (items) |*it| it.deinit(allocator);
                allocator.free(items);
            },
        }
    }
};

const DefinedFun = struct {
    name: []u8,
    params: [][]u8,
    param_sorts: []Sort,
    ret_sort: Sort,
    body: OwnedSExpr,
    cached_val: ?EvalVal = null,
    cached_nra_atoms_len: usize = 0,
    cached_nra_vars_len: usize = 0,

    fn deinit(self: *DefinedFun, allocator: Allocator) void {
        if (self.cached_val) |*cv| cv.deinit(allocator);
        allocator.free(self.name);
        for (self.params) |p| allocator.free(p);
        allocator.free(self.params);
        allocator.free(self.param_sorts);
        self.body.deinit(allocator);
    }
};

const NamedAssertion = struct {
    name: []u8,
    lit: sat.Lit,
    scope_depth: usize,
    tracked_in_core: bool,
};

const ReplayEntry = struct {
    scope_depth: usize,
    is_assert: bool,
    named_label: ?[]u8 = null,
    text: []u8,

    fn deinit(self: *ReplayEntry, allocator: Allocator) void {
        if (self.named_label) |nl| allocator.free(nl);
        allocator.free(self.text);
    }
};

const NraAtom = struct {
    pos_lit: sat.Lit,
    terms: []nia_mod.NraSolver.Term,
    rhs: f64,
    strict_pos: bool,
    strict_neg: bool,
    req_vars: []u32 = &.{},
    branch_guards: []sat.Lit = &.{},
    rat_terms: []rat_simplex.Term = &.{},
    rat_rhs: rat_simplex.BigRat = rat_simplex.BigRat.zero,
    has_exact_rat: bool = false,

    fn matchesF64Exact(self: *const NraAtom, allocator: Allocator) Allocator.Error!bool {
        if (!self.has_exact_rat) return true;
        return LinearReal.linearFormsMatchF64Exact(allocator, self.terms, self.rhs, self.rat_terms, &self.rat_rhs);
    }

    fn deinit(self: *NraAtom, allocator: Allocator) void {
        allocator.free(self.terms);
        if (self.req_vars.len > 0) allocator.free(self.req_vars);
        if (self.branch_guards.len > 0) allocator.free(self.branch_guards);
        for (self.rat_terms) |*t| t.deinit();
        if (self.rat_terms.len > 0) allocator.free(self.rat_terms);
        self.rat_rhs.deinit();
    }
};

const ExactLinearEq = struct {
    owner_var: u32,
    aux_prod_var: ?u32 = null,
    terms: []rat_simplex.Term,
    rhs: rat_simplex.BigRat,

    fn isExactF64(self: *const ExactLinearEq, allocator: Allocator) Allocator.Error!bool {
        if (!(try LinearReal.bigRatMatchesF64Exact(allocator, &self.rhs, self.rhs.toF64Approx()))) return false;
        for (self.terms) |*t| {
            if (!(try LinearReal.bigRatMatchesF64Exact(allocator, &t.coeff, t.coeff.toF64Approx()))) return false;
        }
        return true;
    }

    fn deinit(self: *ExactLinearEq, allocator: Allocator) void {
        for (self.terms) |*t| t.deinit();
        if (self.terms.len > 0) allocator.free(self.terms);
        self.rhs.deinit();
    }
};

const NlsatCache = struct {
    cad: nlsat_mod.NlsatSolver,
    var_polys: []nlsat_mod.MultiPoly,
    synced_vars: usize,
    synced_ineqs: usize,
    synced_prods: usize,

    fn deinit(self: *NlsatCache, allocator: Allocator) void {
        self.cad.deinit();
        for (self.var_polys) |*mp| mp.deinit(allocator);
        allocator.free(self.var_polys);
    }
};

const SExpr = union(enum) {
    atom: []const u8,
    str_lit: []u8,
    list: []SExpr,

    fn deinit(self: *const SExpr, allocator: Allocator) void {
        switch (self.*) {
            .atom => {},
            .str_lit => |s| allocator.free(s),
            .list => |items| {
                for (items) |*item| item.deinit(allocator);
                allocator.free(items);
            },
        }
    }
};

const Parser = struct {
    src: []const u8,
    pos: usize = 0,

    fn skipWs(self: *Parser) void {
        while (self.pos < self.src.len) {
            const c = self.src[self.pos];
            if (c == ';') {
                while (self.pos < self.src.len and self.src[self.pos] != '\n') self.pos += 1;
            } else if (c == ' ' or c == '\t' or c == '\r' or c == '\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parseNext(self: *Parser, allocator: Allocator) (Allocator.Error || error{ParseError})!?SExpr {
        self.skipWs();
        if (self.pos >= self.src.len) return null;
        return try self.parseOne(allocator);
    }

    fn parseOne(self: *Parser, allocator: Allocator) (Allocator.Error || error{ParseError})!SExpr {
        self.skipWs();
        if (self.pos >= self.src.len) return error.ParseError;
        const c = self.src[self.pos];
        if (c == '(') {
            self.pos += 1;
            var items: std.ArrayList(SExpr) = .empty;
            errdefer {
                for (items.items) |*it| it.deinit(allocator);
                items.deinit(allocator);
            }
            while (true) {
                self.skipWs();
                if (self.pos >= self.src.len) return error.ParseError;
                if (self.src[self.pos] == ')') {
                    self.pos += 1;
                    break;
                }
                const elem = try self.parseOne(allocator);
                errdefer elem.deinit(allocator);
                try items.append(allocator, elem);
            }
            return .{ .list = try items.toOwnedSlice(allocator) };
        }
        if (c == ')') return error.ParseError;

        if (c == '|') {
            self.pos += 1;
            const start = self.pos;
            while (self.pos < self.src.len and self.src[self.pos] != '|') self.pos += 1;
            if (self.pos >= self.src.len) return error.ParseError;
            const tok = self.src[start..self.pos];
            self.pos += 1;
            return .{ .atom = tok };
        }

        if (c == '"') {
            self.pos += 1;
            var buf: std.ArrayList(u8) = .empty;
            errdefer buf.deinit(allocator);
            while (self.pos < self.src.len) {
                const ch = self.src[self.pos];
                if (ch == '"') {
                    self.pos += 1;
                    // SMT-LIB 2.6 `""` inside a string literal escapes a single `"`!
                    if (self.pos < self.src.len and self.src[self.pos] == '"') {
                        try buf.append(allocator, '"');
                        self.pos += 1;
                        continue;
                    }
                    return .{ .str_lit = try buf.toOwnedSlice(allocator) };
                }
                if (ch == '\\' and self.pos + 3 < self.src.len and self.src[self.pos + 1] == 'u') {
                    if (self.src[self.pos + 2] == '{') {
                        var end_brace = self.pos + 3;
                        while (end_brace < self.src.len and self.src[end_brace] != '}') end_brace += 1;
                        if (end_brace < self.src.len) {
                            const code = std.fmt.parseInt(u32, self.src[self.pos + 3 .. end_brace], 16) catch return error.ParseError;
                            try buf.append(allocator, @truncate(code));
                            self.pos = end_brace + 1;
                            continue;
                        }
                    }
                }
                try buf.append(allocator, ch);
                self.pos += 1;
            }
            return error.ParseError;
        }

        const start = self.pos;
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == '(' or ch == ')' or ch == ';' or ch == ' ' or ch == '\t' or ch == '\r' or ch == '\n') break;
            self.pos += 1;
        }
        return .{ .atom = self.src[start..self.pos] };
    }
};

/// Minimal Zero-Dependency SMT-LIB2 Parser & Runner supporting
/// `QF_UF`, `QF_LIA`, `QF_BV`, and `QF_UFLIA`.
pub const SmtLibRunner = struct {
    allocator: Allocator,
    smt: smt_mod.SmtSolver,
    sorts: std.StringHashMapUnmanaged(u32) = .empty,
    sort_names: std.ArrayList([]u8) = .empty,
    dt_sorts: std.StringHashMapUnmanaged(dt_mod.DatatypeId) = .empty,
    dt_names: std.ArrayList([]u8) = .empty,
    funs: std.StringHashMapUnmanaged(usize) = .empty,
    fun_list: std.ArrayList(FunDecl) = .empty,
    let_env: std.ArrayList(struct { name: []const u8, val: EvalVal }) = .empty,
    last_result: ?smt_mod.SolveResult = null,
    true_lit: sat.Lit = 0,
    bool_true_euf: euf_mod.TermId = 0,
    int_const_euf: std.AutoHashMapUnmanaged(i128, euf_mod.TermId) = .empty,
    // OMT / MaxSMT state (`minimize`, `maximize`, `assert-soft`, `get-objectives`)
    soft_clauses: std.ArrayList(omt_mod.SoftClause) = .empty,
    objectives: std.ArrayList(omt_mod.LinearObjective) = .empty,
    last_obj_outcomes: std.ArrayList(omt_mod.ObjectiveOutcome) = .empty,
    last_maxsmt_cost: ?u64 = null,

    // Phase 7: Options, `define-fun`, `:named` UNSAT cores, `check-sat-assuming`, `Real`/`QF_NRA`, and Portfolio
    opt_produce_models: bool = true,
    opt_produce_proofs: bool = false,
    opt_produce_unsat_cores: bool = false,
    opt_print_success: bool = false,
    opt_bv_word_prop: bool = false,
    opt_bv_word_prop_explicit: bool = false,
    aig_bit_to_lia_var: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    proof_format: proof_io.ProofFormat = .text,
    portfolio_threads: u32 = 1,
    last_portfolio_proof: ?proof_io.OwnedProofBundle = null,

    defined_funs: std.StringHashMapUnmanaged(usize) = .empty,
    defined_fun_list: std.ArrayList(DefinedFun) = .empty,
    named_assertions: std.ArrayList(NamedAssertion) = .empty,
    last_unsat_core_names: std.ArrayList([]u8) = .empty,
    replay_log: std.ArrayList(ReplayEntry) = .empty,
    last_assuming_core_texts: std.ArrayList([]u8) = .empty,
    in_core_replay: bool = false,

    nra_solver: nia_mod.NraSolver,
    nra_atoms: std.ArrayList(NraAtom) = .empty,
    nra_prod_cache: std.AutoHashMapUnmanaged(u64, u32) = .empty,
    last_nra_model: ?[]f64 = null,
    last_exact_real_model: ?[]rat_simplex.BigRat = null,
    last_exact_int_model: std.AutoHashMapUnmanaged(u32, rat_simplex.BigInt) = .empty,
    exact_nra_eqs: std.ArrayList(ExactLinearEq) = .empty,
    exact_nra_valid: bool = true,
    int_to_real_var: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    real_var_is_int: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    nlsat_cache: ?NlsatCache = null,
    inc_lra: ?IncLraCache = null,
    enable_inc_lra: bool = true,
    enable_inc_gmi_bnb: bool = true,
    enable_exact_cad: bool = true,
    bv_simp: bv_simp_mod.BvSimplifier,
    enable_bv_simplify: bool = true,
    bv_simp_leaves: std.ArrayList(BvSimpLeaf) = .empty,
    bv_simp_prop_leaf_map: std.AutoHashMapUnmanaged(u64, bv_simp_mod.BvExprId) = .empty,
    bv_simp_aig_cache: std.AutoHashMapUnmanaged(bv_simp_mod.BvExprId, bv_mod.BvVal) = .empty,
    bv_simp_prop_cache: std.AutoHashMapUnmanaged(bv_simp_mod.BvExprId, bv_prop_mod.NodeId) = .empty,
    word_arrays: std.ArrayList(WordArrayNode) = .empty,

    fp_engine: fp_mod.FpTheoryEngine,
    last_fp_node_vals: ?[]u64 = null,
    last_fp_rm_vals: ?[]fp_mod.RoundingMode = null,
    last_fp_from_softfloat: bool = false,
    has_shared_euf_fp: bool = false,

    // Phase 16 & 17 (`v1.6.0`–`v1.7.0`): `HORN` / `SPACER` CHC state, `QF_NRA_TRANS` defs, & `OMT_TRANS` objectives
    is_horn_mode: bool = false,
    is_trans_logic: bool = false,
    had_inexact_real_split: bool = false,
    has_horn_spacer_cmds: bool = false,
    has_horn_rel_or_assert: bool = false,
    has_non_horn_cmds: bool = false,
    last_solve_kind: SolveOriginKind = .standard_smt,
    chc_script_buf: std.ArrayList(u8) = .empty,
    last_chc_model_str: ?[]u8 = null,
    trans_defs: std.ArrayList(TransVarDef) = .empty,
    div_defs: std.ArrayList(DivVarDef) = .empty,
    nra_branch_guards: std.ArrayList(sat.Lit) = .empty,
    retired_assumption_guards: std.ArrayList(sat.Lit) = .empty,
    pending_assumption_nra_snap: ?NraScopeSnap = null,
    nra_scope_stack: std.ArrayList(NraScopeSnap) = .empty,
    trans_objectives: std.ArrayList(TransObjectiveSpec) = .empty,
    last_trans_obj_bounds: std.ArrayList(trans_mod.RealInterval) = .empty,
    last_trans_obj_statuses: std.ArrayList(trans_mod.OptStatus) = .empty,
    parallel_pool: ?*ParallelGuardPool = null,

    const BvSimpLeaf = union(enum) {
        aig: bv_mod.BvVal,
        prop: struct { width: u8, node: bv_prop_mod.NodeId },
    };

    const WordArrayId = u32;
    const WordArrayOp = union(enum) {
        euf_term: euf_mod.TermId,
        const_bv: struct {
            val_simp: bv_simp_mod.BvExprId,
            euf_term: ?euf_mod.TermId = null,
        },
        store_bv: struct {
            base: WordArrayId,
            idx_simp: bv_simp_mod.BvExprId,
            val_simp: bv_simp_mod.BvExprId,
            euf_term: ?euf_mod.TermId = null,
        },
    };
    const WordArrayNode = struct {
        sort_id: arrays_mod.ArraySortId,
        op: WordArrayOp,
    };

    const IncLraBaseEntry = struct {
        atom_idx: usize,
        is_pos: bool,
    };

    const IncLraCache = struct {
        rs: rat_simplex.RationalSimplex,
        base_entries: std.ArrayList(IncLraBaseEntry) = .empty,
        base_map: std.AutoHashMapUnmanaged(u64, usize) = .empty,
        max_base_atom_idx: usize = 0,
        base_num_vars: usize = 0,

        fn init(allocator: Allocator) IncLraCache {
            return .{ .rs = rat_simplex.RationalSimplex.init(allocator) };
        }

        fn deinit(self: *IncLraCache, allocator: Allocator) void {
            self.rs.deinit();
            self.base_entries.deinit(allocator);
            self.base_map.deinit(allocator);
        }
    };

    pub const SolveOriginKind = enum(u8) {
        standard_smt,
        horn_chc,
        trans_omt,
    };

    const TransObjectiveSpec = struct {
        direction: trans_mod.OptDirection,
        expr_text: []u8,

        fn deinit(self: *TransObjectiveSpec, allocator: Allocator) void {
            if (self.expr_text.len > 0) allocator.free(self.expr_text);
        }
    };

    pub fn init(allocator: Allocator) Allocator.Error!SmtLibRunner {
        return initInternal(allocator, false);
    }

    pub fn initWithProofLog(allocator: Allocator) Allocator.Error!SmtLibRunner {
        return initInternal(allocator, true);
    }

    fn initInternal(allocator: Allocator, log_proof: bool) Allocator.Error!SmtLibRunner {
        var r: SmtLibRunner = .{
            .allocator = allocator,
            .smt = if (log_proof) try smt_mod.SmtSolver.initWithProofLog(allocator) else try smt_mod.SmtSolver.init(allocator),
            .opt_produce_proofs = log_proof,
            .nra_solver = nia_mod.NraSolver.init(allocator),
            .bv_simp = bv_simp_mod.BvSimplifier.init(allocator),
            .fp_engine = fp_mod.FpTheoryEngine.init(allocator),
        };
        errdefer r.deinit();
        r.true_lit = try r.smt.newBoolVar();
        r.smt.assertLit(r.true_lit) catch return error.OutOfMemory;
        const true_sym = r.smt.newFuncSymbol();
        r.bool_true_euf = try r.smt.mkEufConst(true_sym);
        return r;
    }

    const TransVarDef = struct {
        out_var: u32,
        op: trans_mod.UnaryOp,
        arg_terms: []nia_mod.NraSolver.Term,
        arg_const: f64,
        arg_rat_terms: []rat_simplex.Term = &.{},
        arg_rat_const: rat_simplex.BigRat = rat_simplex.BigRat.zero,
        has_exact_rat: bool = false,

        fn deinit(self: *TransVarDef, allocator: Allocator) void {
            if (self.arg_terms.len > 0) allocator.free(self.arg_terms);
            for (self.arg_rat_terms) |*t| t.deinit();
            if (self.arg_rat_terms.len > 0) allocator.free(self.arg_rat_terms);
            self.arg_rat_const.deinit();
        }
    };

    const DivVarDef = struct {
        out_var: u32,
        eq_iq_idx: usize,
        prod_var: u32,
        num_terms: []nia_mod.NraSolver.Term,
        num_const: f64,
        den_terms: []nia_mod.NraSolver.Term,
        den_const: f64,
        num_rat_terms: []rat_simplex.Term = &.{},
        num_rat_const: rat_simplex.BigRat = rat_simplex.BigRat.zero,
        den_rat_terms: []rat_simplex.Term = &.{},
        den_rat_const: rat_simplex.BigRat = rat_simplex.BigRat.zero,
        has_exact_rat: bool = false,

        fn deinit(self: *DivVarDef, allocator: Allocator) void {
            if (self.num_terms.len > 0) allocator.free(self.num_terms);
            if (self.den_terms.len > 0) allocator.free(self.den_terms);
            for (self.num_rat_terms) |*t| t.deinit();
            if (self.num_rat_terms.len > 0) allocator.free(self.num_rat_terms);
            self.num_rat_const.deinit();
            for (self.den_rat_terms) |*t| t.deinit();
            if (self.den_rat_terms.len > 0) allocator.free(self.den_rat_terms);
            self.den_rat_const.deinit();
        }
    };

    const NraScopeSnap = struct {
        nra_vars_len: usize,
        nra_ineqs_len: usize,
        nra_prods_len: usize,
        nra_atoms_len: usize,
        trans_defs_len: usize,
        div_defs_len: usize,
        exact_nra_eqs_len: usize,
        exact_nra_valid: bool,
        had_inexact_real_split: bool,
        fun_list_len: usize,
        defined_fun_list_len: usize,
        sort_names_len: usize,
        dt_names_len: usize,
        trans_objectives_len: usize,
        objectives_len: usize,
        soft_clauses_len: usize,
    };

    fn clearExactIntModel(self: *SmtLibRunner) void {
        var it = self.last_exact_int_model.valueIterator();
        while (it.next()) |vp| vp.deinit();
        self.last_exact_int_model.clearRetainingCapacity();
    }

    pub fn deinit(self: *SmtLibRunner) void {
        if (self.parallel_pool) |pp| {
            pp.destroy(self.allocator);
            self.parallel_pool = null;
        }
        self.last_trans_obj_statuses.deinit(self.allocator);
        self.last_trans_obj_bounds.deinit(self.allocator);
        for (self.trans_objectives.items) |*to| to.deinit(self.allocator);
        self.trans_objectives.deinit(self.allocator);
        self.nra_scope_stack.deinit(self.allocator);
        self.retired_assumption_guards.deinit(self.allocator);
        self.nra_branch_guards.deinit(self.allocator);
        for (self.div_defs.items) |*dd| dd.deinit(self.allocator);
        self.div_defs.deinit(self.allocator);
        for (self.trans_defs.items) |*td| td.deinit(self.allocator);
        self.trans_defs.deinit(self.allocator);
        if (self.last_chc_model_str) |cm| if (cm.len > 0) self.allocator.free(cm);
        self.chc_script_buf.deinit(self.allocator);
        if (self.last_fp_node_vals) |fv| self.allocator.free(fv);
        if (self.last_fp_rm_vals) |rv| self.allocator.free(rv);
        self.fp_engine.deinit();
        self.word_arrays.deinit(self.allocator);
        self.bv_simp_prop_cache.deinit(self.allocator);
        self.bv_simp_aig_cache.deinit(self.allocator);
        self.bv_simp_prop_leaf_map.deinit(self.allocator);
        self.bv_simp_leaves.deinit(self.allocator);
        self.bv_simp.deinit();
        if (self.inc_lra) |*il| il.deinit(self.allocator);
        if (self.nlsat_cache) |*nc| nc.deinit(self.allocator);
        if (self.last_nra_model) |m| self.allocator.free(m);
        if (self.last_exact_real_model) |em| {
            for (em) |*v| v.deinit();
            if (em.len > 0) self.allocator.free(em);
        }
        self.clearExactIntModel();
        self.last_exact_int_model.deinit(self.allocator);
        for (self.exact_nra_eqs.items) |*eq| eq.deinit(self.allocator);
        self.exact_nra_eqs.deinit(self.allocator);
        self.int_to_real_var.deinit(self.allocator);
        self.real_var_is_int.deinit(self.allocator);
        for (self.nra_atoms.items) |*na| na.deinit(self.allocator);
        self.nra_atoms.deinit(self.allocator);
        self.nra_prod_cache.deinit(self.allocator);
        self.nra_solver.deinit();
        for (self.last_assuming_core_texts.items) |at| self.allocator.free(at);
        self.last_assuming_core_texts.deinit(self.allocator);
        for (self.replay_log.items) |*re| re.deinit(self.allocator);
        self.replay_log.deinit(self.allocator);
        for (self.last_unsat_core_names.items) |nm| self.allocator.free(nm);
        self.last_unsat_core_names.deinit(self.allocator);
        for (self.named_assertions.items) |na| self.allocator.free(na.name);
        self.named_assertions.deinit(self.allocator);
        self.defined_funs.deinit(self.allocator);
        for (self.defined_fun_list.items) |*df| df.deinit(self.allocator);
        self.defined_fun_list.deinit(self.allocator);
        for (self.let_env.items) |*e| e.val.deinit(self.allocator);
        self.let_env.deinit(self.allocator);
        self.funs.deinit(self.allocator);
        for (self.fun_list.items) |f| {
            self.allocator.free(f.name);
            self.allocator.free(f.arg_sorts);
        }
        self.fun_list.deinit(self.allocator);
        self.dt_sorts.deinit(self.allocator);
        for (self.dt_names.items) |dn| self.allocator.free(dn);
        self.dt_names.deinit(self.allocator);
        self.sorts.deinit(self.allocator);
        for (self.sort_names.items) |sn| self.allocator.free(sn);
        self.sort_names.deinit(self.allocator);
        self.soft_clauses.deinit(self.allocator);
        for (self.objectives.items) |obj| self.allocator.free(obj.terms);
        self.objectives.deinit(self.allocator);
        if (self.last_portfolio_proof) |*pb| pb.deinit();
        self.last_obj_outcomes.deinit(self.allocator);
        self.aig_bit_to_lia_var.deinit(self.allocator);
        self.int_const_euf.deinit(self.allocator);
        self.smt.deinit();
    }

    pub fn reset(self: *SmtLibRunner) Allocator.Error!void {
        return self.resetState();
    }

    fn resetState(self: *SmtLibRunner) Allocator.Error!void {
        const alloc = self.allocator;
        const keep_models = self.opt_produce_models;
        const keep_proofs = self.opt_produce_proofs or self.smt.enable_proof_log;
        const keep_cores = self.opt_produce_unsat_cores;
        const keep_succ = self.opt_print_success;
        const keep_bv_wp = self.opt_bv_word_prop;
        const keep_bv_wp_exp = self.opt_bv_word_prop_explicit;
        const keep_pfmt = self.proof_format;
        const keep_pf = self.portfolio_threads;
        const keep_cf = self.smt.sat.cancel_flag;
        const keep_inc_lra = self.enable_inc_lra;
        const keep_inc_gmi_bnb = self.enable_inc_gmi_bnb;
        const keep_exact_cad = self.enable_exact_cad;
        const keep_bv_simp = self.enable_bv_simplify;

        var fresh = try initInternal(alloc, keep_proofs);
        fresh.enable_inc_lra = keep_inc_lra;
        fresh.enable_inc_gmi_bnb = keep_inc_gmi_bnb;
        fresh.smt.enable_exact_gmi_bnb = keep_inc_gmi_bnb;
        fresh.enable_exact_cad = keep_exact_cad;
        fresh.enable_bv_simplify = keep_bv_simp;
        fresh.opt_produce_models = keep_models;
        fresh.opt_produce_unsat_cores = keep_cores;
        fresh.opt_print_success = keep_succ;
        fresh.opt_bv_word_prop = if (keep_bv_wp_exp) keep_bv_wp else false;
        fresh.opt_bv_word_prop_explicit = keep_bv_wp_exp;
        fresh.proof_format = keep_pfmt;
        fresh.portfolio_threads = keep_pf;
        fresh.smt.sat.cancel_flag = keep_cf;

        self.deinit();
        self.* = fresh;
    }

    pub fn lastResult(self: *const SmtLibRunner) ?smt_mod.SolveResult {
        return self.last_result;
    }

    pub fn runToString(allocator: Allocator, script: []const u8) SmtLibError![]u8 {
        var runner = try SmtLibRunner.init(allocator);
        defer runner.deinit();
        return runner.execToString(script);
    }

    pub fn execToString(self: *SmtLibRunner, script: []const u8) SmtLibError![]u8 {
        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(self.allocator);
        var buf_writer = ListWriter{ .allocator = self.allocator, .list = &out };
        try self.run(script, &buf_writer);
        return out.toOwnedSlice(self.allocator);
    }

    fn isTopCommandKeyword(op: []const u8) bool {
        return std.mem.eql(u8, op, "set-logic") or
            std.mem.eql(u8, op, "set-info") or
            std.mem.eql(u8, op, "set-option") or
            std.mem.eql(u8, op, "declare-sort") or
            std.mem.eql(u8, op, "declare-datatype") or
            std.mem.eql(u8, op, "declare-datatypes") or
            std.mem.eql(u8, op, "declare-const") or
            std.mem.eql(u8, op, "declare-fun") or
            std.mem.eql(u8, op, "define-fun") or
            std.mem.eql(u8, op, "define-fun-rec") or
            std.mem.eql(u8, op, "define-funs-rec") or
            std.mem.eql(u8, op, "assert") or
            std.mem.eql(u8, op, "assert-soft") or
            std.mem.eql(u8, op, "minimize") or
            std.mem.eql(u8, op, "maximize") or
            std.mem.eql(u8, op, "push") or
            std.mem.eql(u8, op, "pop") or
            std.mem.eql(u8, op, "declare-rel") or
            std.mem.eql(u8, op, "declare-var") or
            std.mem.eql(u8, op, "rule") or
            std.mem.eql(u8, op, "query") or
            std.mem.eql(u8, op, "reset") or
            std.mem.eql(u8, op, "reset-assertions");
    }

    /// Incremental stateful push of `levels` assertion scopes (`O(1)` per scope, zero re-parsing).
    pub fn push(self: *SmtLibRunner) SmtLibError!void {
        return self.pushScopes(1);
    }

    pub fn pop(self: *SmtLibRunner) SmtLibError!void {
        return self.popScopes(1);
    }

    pub fn checkSat(self: *SmtLibRunner) SmtLibError!smt_mod.SolveResult {
        return self.checkSatDirect();
    }

    pub fn checkSatAssuming(self: *SmtLibRunner, assumption_strs: []const []const u8) SmtLibError!smt_mod.SolveResult {
        return self.checkSatAssumingStrings(assumption_strs);
    }

    pub fn unsatCore(self: *const SmtLibRunner) []const []const u8 {
        return self.last_unsat_core_names.items;
    }

    pub fn unsatCoreCount(self: *const SmtLibRunner) usize {
        return self.last_unsat_core_names.items.len;
    }

    fn captureNraScopeSnap(self: *const SmtLibRunner) NraScopeSnap {
        return .{
            .nra_vars_len = self.nra_solver.vars.items.len,
            .nra_ineqs_len = self.nra_solver.ineqs.items.len,
            .nra_prods_len = self.nra_solver.prods.items.len,
            .nra_atoms_len = self.nra_atoms.items.len,
            .trans_defs_len = self.trans_defs.items.len,
            .div_defs_len = self.div_defs.items.len,
            .exact_nra_eqs_len = self.exact_nra_eqs.items.len,
            .exact_nra_valid = self.exact_nra_valid,
            .had_inexact_real_split = self.had_inexact_real_split,
            .fun_list_len = self.fun_list.items.len,
            .defined_fun_list_len = self.defined_fun_list.items.len,
            .sort_names_len = self.sort_names.items.len,
            .dt_names_len = self.dt_names.items.len,
            .trans_objectives_len = self.trans_objectives.items.len,
            .objectives_len = self.objectives.items.len,
            .soft_clauses_len = self.soft_clauses.items.len,
        };
    }

    /// Zero-allocation undo of SMT-LIB2 scoped declarations (declare-const, declare-fun,
    /// define-fun, declare-sort, declare-datatype) added inside popped (push ...) scopes.
    fn popScopedDecls(self: *SmtLibRunner, snap: NraScopeSnap) void {
        while (self.fun_list.items.len > snap.fun_list_len) {
            const popped_idx = self.fun_list.items.len - 1;
            const popped = self.fun_list.pop().?;
            if (self.funs.getEntry(popped.name)) |entry| {
                if (entry.value_ptr.* == popped_idx) {
                    var restored = false;
                    var j = self.fun_list.items.len;
                    while (j > 0) {
                        j -= 1;
                        if (std.mem.eql(u8, self.fun_list.items[j].name, popped.name)) {
                            entry.key_ptr.* = self.fun_list.items[j].name;
                            entry.value_ptr.* = j;
                            restored = true;
                            break;
                        }
                    }
                    if (!restored) {
                        _ = self.funs.remove(popped.name);
                    }
                }
            }
            self.allocator.free(popped.name);
            self.allocator.free(popped.arg_sorts);
        }
        while (self.defined_fun_list.items.len > snap.defined_fun_list_len) {
            const popped_idx = self.defined_fun_list.items.len - 1;
            var popped = self.defined_fun_list.pop().?;
            if (self.defined_funs.getEntry(popped.name)) |entry| {
                if (entry.value_ptr.* == popped_idx) {
                    var restored = false;
                    var j = self.defined_fun_list.items.len;
                    while (j > 0) {
                        j -= 1;
                        if (std.mem.eql(u8, self.defined_fun_list.items[j].name, popped.name)) {
                            entry.key_ptr.* = self.defined_fun_list.items[j].name;
                            entry.value_ptr.* = j;
                            restored = true;
                            break;
                        }
                    }
                    if (!restored) {
                        _ = self.defined_funs.remove(popped.name);
                    }
                }
            }
            popped.deinit(self.allocator);
        }
        if (self.sort_names.items.len > snap.sort_names_len) {
            for (snap.sort_names_len..self.sort_names.items.len) |i| {
                const nm = self.sort_names.items[i];
                if (self.sorts.get(nm)) |cur_id| {
                    if (cur_id == @as(u32, @intCast(i))) {
                        _ = self.sorts.remove(nm);
                    }
                }
            }
        }
        if (self.dt_names.items.len > snap.dt_names_len) {
            for (snap.dt_names_len..self.dt_names.items.len) |i| {
                const nm = self.dt_names.items[i];
                if (self.dt_sorts.get(nm)) |cur_id| {
                    if (cur_id == @as(u32, @intCast(i))) {
                        _ = self.dt_sorts.remove(nm);
                    }
                }
            }
        }
    }

    fn restoreNraScopeSnap(self: *SmtLibRunner, snap: NraScopeSnap) void {
        self.had_inexact_real_split = snap.had_inexact_real_split;
        self.exact_nra_valid = snap.exact_nra_valid;
        while (self.exact_nra_eqs.items.len > snap.exact_nra_eqs_len) {
            var eq = self.exact_nra_eqs.pop().?;
            eq.deinit(self.allocator);
        }
        while (self.div_defs.items.len > snap.div_defs_len) {
            var dd = self.div_defs.pop().?;
            dd.deinit(self.allocator);
        }
        while (self.trans_defs.items.len > snap.trans_defs_len) {
            var td = self.trans_defs.pop().?;
            td.deinit(self.allocator);
        }
        if (self.trans_objectives.items.len > snap.trans_objectives_len) {
            while (self.trans_objectives.items.len > snap.trans_objectives_len) {
                var to = self.trans_objectives.pop().?;
                to.deinit(self.allocator);
            }
            self.last_trans_obj_bounds.clearRetainingCapacity();
            self.last_trans_obj_statuses.clearRetainingCapacity();
        }
        while (self.objectives.items.len > snap.objectives_len) {
            const obj = self.objectives.pop().?;
            self.allocator.free(obj.terms);
        }
        // SoftClause owns no allocations: its literal and weight are values.
        if (self.soft_clauses.items.len > snap.soft_clauses_len) {
            self.soft_clauses.shrinkRetainingCapacity(snap.soft_clauses_len);
        }
        const popped_atoms = self.nra_atoms.items.len > snap.nra_atoms_len;
        const popped_vars = self.nra_solver.vars.items.len > snap.nra_vars_len;
        while (self.nra_atoms.items.len > snap.nra_atoms_len) {
            var na = self.nra_atoms.pop().?;
            na.deinit(self.allocator);
        }
        while (self.nra_solver.ineqs.items.len > snap.nra_ineqs_len) {
            const iq = self.nra_solver.ineqs.pop().?;
            self.nra_solver.allocator.free(iq.terms);
        }
        if (self.nra_solver.prods.items.len > snap.nra_prods_len) {
            self.nra_solver.prods.shrinkRetainingCapacity(snap.nra_prods_len);
            var it = self.nra_prod_cache.iterator();
            while (it.next()) |kv| {
                if (kv.value_ptr.* >= snap.nra_vars_len) {
                    self.nra_prod_cache.removeByPtr(kv.key_ptr);
                }
            }
        }
        if (popped_vars) {
            self.nra_solver.vars.shrinkRetainingCapacity(snap.nra_vars_len);
            if (self.last_nra_model) |m| {
                if (m.len > snap.nra_vars_len) {
                    self.allocator.free(m);
                    self.last_nra_model = null;
                }
            }
            if (self.last_exact_real_model) |em| {
                if (em.len > snap.nra_vars_len) {
                    for (em) |*v| v.deinit();
                    if (em.len > 0) self.allocator.free(em);
                    self.last_exact_real_model = null;
                }
            }
            var rit = self.real_var_is_int.iterator();
            while (rit.next()) |kv| {
                if (kv.key_ptr.* >= snap.nra_vars_len) {
                    _ = self.int_to_real_var.remove(kv.value_ptr.*);
                    self.real_var_is_int.removeByPtr(kv.key_ptr);
                }
            }
            for (self.fun_list.items) |*f| {
                if (f.const_real_var) |rv| {
                    if (rv >= snap.nra_vars_len) f.const_real_var = null;
                }
            }
        }
        if (popped_atoms or popped_vars) {
            for (self.defined_fun_list.items) |*df| {
                if (df.cached_val != null and (df.cached_nra_atoms_len > snap.nra_atoms_len or df.cached_nra_vars_len > snap.nra_vars_len)) {
                    df.cached_val.?.deinit(self.allocator);
                    df.cached_val = null;
                    df.cached_nra_atoms_len = 0;
                    df.cached_nra_vars_len = 0;
                }
            }
        }
        if (self.inc_lra) |*il| {
            if (il.base_num_vars > snap.nra_vars_len or il.max_base_atom_idx > snap.nra_atoms_len) {
                il.deinit(self.allocator);
                self.inc_lra = null;
            }
        }
        if (self.nlsat_cache) |*nc| {
            if (nc.synced_vars > snap.nra_vars_len or nc.synced_ineqs > snap.nra_ineqs_len or nc.synced_prods > snap.nra_prods_len) {
                nc.deinit(self.allocator);
                self.nlsat_cache = null;
            }
        }
    }

    fn hasNraState(self: *const SmtLibRunner) bool {
        return self.nra_solver.vars.items.len > 0 or
            self.nra_atoms.items.len > 0 or
            self.nra_solver.ineqs.items.len > 0 or
            self.exact_nra_eqs.items.len > 0;
    }

    pub fn pushScopes(self: *SmtLibRunner, levels: u32) SmtLibError!void {
        if (levels > 0) self.last_result = null;
        self.has_non_horn_cmds = true;
        try self.flushRetiredAssumptionGuards();
        for (0..levels) |_| {
            const snap = self.captureNraScopeSnap();
            try self.nra_scope_stack.append(self.allocator, snap);
            errdefer _ = self.nra_scope_stack.pop();
            try self.smt.push();
        }
    }

    /// Incremental stateful pop of `levels` assertion scopes (checks for underflow).
    pub fn popScopes(self: *SmtLibRunner, levels: u32) SmtLibError!void {
        self.has_non_horn_cmds = true;
        if (levels > self.smt.sat.scope_lits.items.len) return error.ScopeUnderflow;
        if (levels > 0) self.last_result = null;
        try self.flushRetiredAssumptionGuards();
        for (0..levels) |_| try self.smt.pop();
        const cur_depth = self.smt.sat.scope_lits.items.len;
        if (self.nra_scope_stack.items.len > cur_depth) {
            const snap = self.nra_scope_stack.items[cur_depth];
            self.nra_scope_stack.shrinkRetainingCapacity(cur_depth);
            self.restoreNraScopeSnap(snap);
            self.popScopedDecls(snap);
            // Even an unchanged outer objective may have a different optimum
            // after inner assertions are removed. Do not expose stale results.
            self.last_obj_outcomes.clearRetainingCapacity();
            self.last_maxsmt_cost = null;
            self.last_trans_obj_bounds.clearRetainingCapacity();
            self.last_trans_obj_statuses.clearRetainingCapacity();
        }
        while (self.named_assertions.items.len > 0 and self.named_assertions.items[self.named_assertions.items.len - 1].scope_depth > cur_depth) {
            const popped = self.named_assertions.pop().?;
            self.allocator.free(popped.name);
        }
        var write_i: usize = 0;
        for (self.replay_log.items) |*re| {
            if (re.scope_depth > cur_depth) {
                re.deinit(self.allocator);
            } else {
                self.replay_log.items[write_i] = re.*;
                write_i += 1;
            }
        }
        self.replay_log.shrinkRetainingCapacity(write_i);
    }

    /// Incrementally parses & asserts either bare SMT-LIB2 Boolean formulas (e.g. `"(>= x 5)"`)
    /// OR top-level declarations/commands (e.g. `"(declare-const x Int)"`, `"(assert (>= x 5))"`).
    pub fn assertSmtlib(self: *SmtLibRunner, src: []const u8) SmtLibError!void {
        var parser: Parser = .{ .src = src };
        var saw_any = false;
        var discard: std.ArrayList(u8) = .empty;
        defer discard.deinit(self.allocator);
        var dw = ListWriter{ .allocator = self.allocator, .list = &discard };

        while (try parser.parseNext(self.allocator)) |sexpr_val| {
            saw_any = true;
            var sexpr = sexpr_val;
            defer sexpr.deinit(self.allocator);
            if (sexpr == .list and sexpr.list.len >= 1 and sexpr.list[0] == .atom and isTopCommandKeyword(sexpr.list[0].atom)) {
                _ = try self.execCommandSExpr(sexpr, &dw);
            } else {
                try self.handleAssert(sexpr);
            }
        }
        if (!saw_any) return error.ParseError;
    }

    /// Direct zero-reparse `check-sat` returning `SolveResult` (`.sat`, `.unsat`, `.unknown`).
    pub fn checkSatDirect(self: *SmtLibRunner) SmtLibError!smt_mod.SolveResult {
        const res = try self.runCheckSatOrOptimize(&.{});
        self.last_result = res;
        return res;
    }

    /// Direct `check-sat-assuming` over a slice of SMT-LIB2 Boolean assumption strings.
    pub fn checkSatAssumingStrings(self: *SmtLibRunner, assumption_strs: []const []const u8) SmtLibError!smt_mod.SolveResult {
        const sexprs = try self.allocator.alloc(SExpr, assumption_strs.len);
        var built: usize = 0;
        defer {
            for (sexprs[0..built]) |*sx| sx.deinit(self.allocator);
            self.allocator.free(sexprs);
        }
        for (assumption_strs, 0..) |astr, idx| {
            var p: Parser = .{ .src = astr };
            const one = (try p.parseNext(self.allocator)) orelse return error.ParseError;
            errdefer one.deinit(self.allocator);
            p.skipWs();
            if (p.pos != p.src.len) return error.ParseError;
            sexprs[idx] = one;
            built = idx + 1;
        }
        const res = try self.handleCheckSatAssuming(sexprs);
        self.last_result = res;
        return res;
    }

    /// Evaluates a single SMT-LIB2 expression `expr_src` in the latest `SAT` model and returns
    /// its formatted SMT-LIB2 value string (e.g. `"42"`, `"(- 5)"`, `"true"`, `"(_ bv255 8)"`).
    pub fn evalModelValueToString(self: *const SmtLibRunner, expr_src: []const u8) SmtLibError![]u8 {
        if (self.last_result == null or self.last_result.? != .sat) return error.NoModelAvailable;
        var p: Parser = .{ .src = expr_src };
        var ex = (try p.parseNext(self.allocator)) orelse return error.ParseError;
        defer ex.deinit(self.allocator);
        p.skipWs();
        if (p.pos != p.src.len) return error.ParseError;

        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(self.allocator);
        var lw = ListWriter{ .allocator = self.allocator, .list = &out };
        try self.evalAndWriteModelValue(ex, &lw);
        return out.toOwnedSlice(self.allocator);
    }

    /// Encodes `(divisor | li)` (`divisor >= 1`) as a polarity-safe, proof-producing Euclidean
    /// division witness `li - divisor*q - r == 0 /\ 0 <= r <= divisor - 1`, returning `(r <= 0)`.
    fn mkLiaDivisibleLit(self: *SmtLibRunner, li: *const LinearInt, divisor: i128) SmtLibError!sat.Lit {
        if (divisor <= 1) return self.true_lit;
        if (li.terms.items.len == 0) {
            return if (@mod(li.constant, divisor) == 0) self.true_lit else sat.neg(self.true_lit);
        }

        self.smt.backtrackToRoot();
        const saved_scopes = self.smt.sat.scope_lits.items.len;
        self.smt.sat.scope_lits.items.len = 0;
        defer self.smt.sat.scope_lits.items.len = saved_scopes;

        const q_lv = try self.smt.newIntVar();
        const r_lv = try self.smt.newIntVar();
        const neg_d = expr.checkedSub(0, divisor) orelse return error.Overflow;
        const rhs = expr.checkedSub(0, li.constant) orelse return error.Overflow;

        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.appendSlice(self.allocator, li.terms.items);
        try eq_terms.append(self.allocator, .{ .var_id = q_lv, .coeff = neg_d });
        try eq_terms.append(self.allocator, .{ .var_id = r_lv, .coeff = -1 });

        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, rhs);
        try self.smt.assertLit(eq_lit);

        const r_ge0 = try self.smt.mkLiaGe(&.{.{ .var_id = r_lv, .coeff = 1 }}, 0);
        try self.smt.assertLit(r_ge0);
        const r_lt_d = try self.smt.mkLiaLe(&.{.{ .var_id = r_lv, .coeff = 1 }}, divisor - 1);
        try self.smt.assertLit(r_lt_d);

        return self.smt.mkLiaLe(&.{.{ .var_id = r_lv, .coeff = 1 }}, 0);
    }

    const QeRatTerm = struct {
        expr: qe_mod.LinearExpr,
        den: i128 = 1, // `> 0`

        fn deinit(self: *QeRatTerm, allocator: Allocator) void {
            self.expr.deinit(allocator);
        }
    };

    const QeVarBinding = union(enum) {
        bound_var: struct { qe_var: u32, domain: qe_mod.Domain },
        free_int: struct { qe_var: u32, lia_var: ?u32, name: []const u8 },
        free_real: struct { qe_var: u32, real_var: ?u32, name: []const u8 },
        let_bool: qe_mod.QeFormulaId,
        let_arith: struct {
            domain: qe_mod.Domain,
            expr: qe_mod.LinearExpr,
            den: i128,
        },
    };

    const QeBuilderCtx = struct {
        runner: *SmtLibRunner,
        arena: qe_mod.QeArena,
        allow_auto_free_vars: bool,
        inferred_domain: ?qe_mod.Domain = null,
        var_names: std.ArrayList([]u8) = .empty,
        free_lia_vars: std.ArrayList(?u32) = .empty,
        free_real_vars: std.ArrayList(?u32) = .empty,
        env_names: std.ArrayList([]const u8) = .empty,
        env_vals: std.ArrayList(QeVarBinding) = .empty,
        aux_vars: std.ArrayList(u32) = .empty,
        aux_conds: std.ArrayList(qe_mod.QeFormulaId) = .empty,

        fn init(runner: *SmtLibRunner, allow_auto_free_vars: bool) Allocator.Error!QeBuilderCtx {
            return .{
                .runner = runner,
                .arena = try qe_mod.QeArena.init(runner.allocator),
                .allow_auto_free_vars = allow_auto_free_vars,
            };
        }

        fn deinit(self: *QeBuilderCtx) void {
            const alloc = self.runner.allocator;
            for (self.var_names.items) |n| alloc.free(n);
            self.var_names.deinit(alloc);
            self.free_lia_vars.deinit(alloc);
            self.free_real_vars.deinit(alloc);
            for (self.env_vals.items) |*b| {
                if (b.* == .let_arith) b.let_arith.expr.deinit(alloc);
            }
            self.env_names.deinit(alloc);
            self.env_vals.deinit(alloc);
            self.aux_vars.deinit(alloc);
            self.aux_conds.deinit(alloc);
            self.arena.deinit();
        }

        fn allocQeVar(self: *QeBuilderCtx, name: []const u8, lia_v: ?u32, real_v: ?u32) Allocator.Error!u32 {
            const alloc = self.runner.allocator;
            const id: u32 = @intCast(self.var_names.items.len);
            const nc = try alloc.dupe(u8, name);
            errdefer alloc.free(nc);
            try self.var_names.append(alloc, nc);
            errdefer _ = self.var_names.pop();
            try self.free_lia_vars.append(alloc, lia_v);
            errdefer _ = self.free_lia_vars.pop();
            try self.free_real_vars.append(alloc, real_v);
            return id;
        }

        fn pushEnv(self: *QeBuilderCtx, name: []const u8, val: QeVarBinding) Allocator.Error!void {
            const alloc = self.runner.allocator;
            try self.env_names.append(alloc, name);
            errdefer _ = self.env_names.pop();
            try self.env_vals.append(alloc, val);
        }

        fn popEnvTo(self: *QeBuilderCtx, mark: usize) void {
            const alloc = self.runner.allocator;
            while (self.env_vals.items.len > mark) {
                var v = self.env_vals.pop().?;
                _ = self.env_names.pop();
                if (v == .let_arith) v.let_arith.expr.deinit(alloc);
            }
        }

        fn setDomain(self: *QeBuilderCtx, dom: qe_mod.Domain) qe_mod.QeError!void {
            if (self.inferred_domain) |cur| {
                if (cur != dom) return error.UnsupportedQuantifierDomain;
            } else {
                self.inferred_domain = dom;
            }
        }

        fn resolveVar(self: *QeBuilderCtx, name: []const u8) (SmtLibError || qe_mod.QeError)!QeVarBinding {
            var i = self.env_names.items.len;
            while (i > 0) {
                i -= 1;
                if (std.mem.eql(u8, self.env_names.items[i], name)) {
                    return self.env_vals.items[i];
                }
            }
            // Check outer `SmtLibRunner.let_env`:
            var li = self.runner.let_env.items.len;
            while (li > 0) {
                li -= 1;
                const entry = self.runner.let_env.items[li];
                if (std.mem.eql(u8, entry.name, name)) {
                    if (entry.val.defLit() != null) return error.UnsupportedQuantifierDomain;
                    switch (entry.val) {
                        .int => |*lin| {
                            try self.setDomain(.int);
                            const lv = try self.runner.linearIntToLiaVar(lin);
                            const qv = try self.allocQeVar(name, lv, null);
                            const bnd: QeVarBinding = .{ .free_int = .{ .qe_var = qv, .lia_var = lv, .name = name } };
                            try self.pushEnv(name, bnd);
                            return bnd;
                        },
                        .real => |*lr| {
                            const rat_unit = !lr.has_exact_rat or (lr.rat_terms.items.len == 1 and lr.rat_terms.items[0].coeff.isOne() and lr.rat_const.isZero() and lr.rat_terms.items[0].var_id == lr.terms.items[0].var_id);
                            if (lr.terms.items.len == 1 and lr.terms.items[0].coeff == 1.0 and lr.constant == 0.0 and rat_unit) {
                                try self.setDomain(.real);
                                const rv = lr.terms.items[0].var_id;
                                const qv = try self.allocQeVar(name, null, rv);
                                const bnd: QeVarBinding = .{ .free_real = .{ .qe_var = qv, .real_var = rv, .name = name } };
                                try self.pushEnv(name, bnd);
                                return bnd;
                            }
                            return error.UnsupportedQuantifierDomain;
                        },
                        else => return error.UnsupportedQuantifierDomain,
                    }
                }
            }
            // Check declared 0-arity constants on `runner`:
            if (self.runner.funs.get(name)) |fidx| {
                const decl = self.runner.fun_list.items[fidx];
                if (decl.arg_sorts.len != 0) return error.UnsupportedQuantifierDomain;
                switch (decl.ret_sort) {
                    .int => {
                        try self.setDomain(.int);
                        const lv = decl.const_int_var.?;
                        const qv = try self.allocQeVar(name, lv, null);
                        const bnd: QeVarBinding = .{ .free_int = .{ .qe_var = qv, .lia_var = lv, .name = name } };
                        try self.pushEnv(name, bnd);
                        return bnd;
                    },
                    .real => {
                        try self.setDomain(.real);
                        const rv = decl.const_real_var orelse return error.UnsupportedQuantifierDomain;
                        const qv = try self.allocQeVar(name, null, rv);
                        const bnd: QeVarBinding = .{ .free_real = .{ .qe_var = qv, .real_var = rv, .name = name } };
                        try self.pushEnv(name, bnd);
                        return bnd;
                    },
                    else => return error.UnsupportedQuantifierDomain,
                }
            }
            if (self.allow_auto_free_vars) {
                const dom = self.inferred_domain orelse .int;
                try self.setDomain(dom);
                const qv = try self.allocQeVar(name, null, null);
                const bnd: QeVarBinding = if (dom == .int)
                    .{ .free_int = .{ .qe_var = qv, .lia_var = null, .name = name } }
                else
                    .{ .free_real = .{ .qe_var = qv, .real_var = null, .name = name } };
                try self.pushEnv(name, bnd);
                return bnd;
            }
            return error.UnknownSymbol;
        }

        fn parseDecimalOrIntAtom(atom: []const u8) ?struct { num: i128, den: i128, is_real: bool } {
            if (atom.len == 0) return null;
            if (std.mem.indexOfScalar(u8, atom, '.')) |dot| {
                const int_part = atom[0..dot];
                const frac_part = atom[dot + 1 ..];
                if (int_part.len == 0 and frac_part.len == 0) return null;
                const ip = if (int_part.len == 0) @as(i128, 0) else (std.fmt.parseInt(i128, int_part, 10) catch return null);
                var den: i128 = 1;
                var fp: i128 = 0;
                for (frac_part) |ch| {
                    if (ch < '0' or ch > '9') return null;
                    den = expr.checkedMul(den, 10) orelse return null;
                    fp = expr.checkedAdd(expr.checkedMul(fp, 10) orelse return null, ch - '0') orelse return null;
                }
                const scaled = expr.checkedMul(ip, den) orelse return null;
                const tot = if (atom[0] == '-') (expr.checkedSub(scaled, fp) orelse return null) else (expr.checkedAdd(scaled, fp) orelse return null);
                return .{ .num = tot, .den = den, .is_real = true };
            }
            const iv = std.fmt.parseInt(i128, atom, 10) catch return null;
            return .{ .num = iv, .den = 1, .is_real = false };
        }

        fn buildArith(self: *QeBuilderCtx, s: SExpr) (SmtLibError || qe_mod.QeError)!QeRatTerm {
            const alloc = self.runner.allocator;
            switch (s) {
                .str_lit => return error.TypeMismatch,
                .atom => |a| {
                    if (parseDecimalOrIntAtom(a)) |lit| {
                        if (lit.is_real) try self.setDomain(.real);
                        return .{ .expr = qe_mod.LinearExpr.constantOnly(lit.num), .den = lit.den };
                    }
                    const bnd = try self.resolveVar(a);
                    return switch (bnd) {
                        .bound_var => |bv| .{ .expr = try qe_mod.LinearExpr.singleVar(alloc, bv.qe_var, 1, 0), .den = 1 },
                        .free_int => |fi| .{ .expr = try qe_mod.LinearExpr.singleVar(alloc, fi.qe_var, 1, 0), .den = 1 },
                        .free_real => |fr| .{ .expr = try qe_mod.LinearExpr.singleVar(alloc, fr.qe_var, 1, 0), .den = 1 },
                        .let_arith => |la| .{ .expr = try la.expr.clone(alloc), .den = la.den },
                        .let_bool => error.TypeMismatch,
                    };
                },
                .list => |items| {
                    if (items.len == 0 or items[0] != .atom) return error.UnsupportedQuantifierDomain;
                    const op = items[0].atom;
                    const args = items[1..];
                    if (std.mem.eql(u8, op, "+")) {
                        if (args.len == 0) return error.ArityMismatch;
                        var acc = try self.buildArith(args[0]);
                        errdefer acc.deinit(alloc);
                        for (args[1..]) |arg| {
                            var nxt = try self.buildArith(arg);
                            defer nxt.deinit(alloc);
                            const new_den = expr.checkedMul(acc.den, nxt.den) orelse return error.Overflow;
                            const comb = try qe_mod.LinearExpr.combine(alloc, acc.expr, nxt.den, nxt.expr, acc.den, 0);
                            acc.expr.deinit(alloc);
                            acc = .{ .expr = comb, .den = new_den };
                        }
                        return acc;
                    }
                    if (std.mem.eql(u8, op, "-")) {
                        if (args.len == 0) return error.ArityMismatch;
                        if (args.len == 1) {
                            var sub = try self.buildArith(args[0]);
                            defer sub.deinit(alloc);
                            const neg_e = try qe_mod.LinearExpr.combine(alloc, sub.expr, -1, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                            return .{ .expr = neg_e, .den = sub.den };
                        }
                        var acc = try self.buildArith(args[0]);
                        errdefer acc.deinit(alloc);
                        for (args[1..]) |arg| {
                            var nxt = try self.buildArith(arg);
                            defer nxt.deinit(alloc);
                            const new_den = expr.checkedMul(acc.den, nxt.den) orelse return error.Overflow;
                            const comb = try qe_mod.LinearExpr.combine(alloc, acc.expr, nxt.den, nxt.expr, -acc.den, 0);
                            acc.expr.deinit(alloc);
                            acc = .{ .expr = comb, .den = new_den };
                        }
                        return acc;
                    }
                    if (std.mem.eql(u8, op, "*")) {
                        if (args.len < 2) return error.ArityMismatch;
                        var acc = try self.buildArith(args[0]);
                        errdefer acc.deinit(alloc);
                        for (args[1..]) |arg| {
                            var nxt = try self.buildArith(arg);
                            defer nxt.deinit(alloc);
                            const new_den = expr.checkedMul(acc.den, nxt.den) orelse return error.Overflow;
                            if (acc.expr.terms.len == 0) {
                                const c = acc.expr.constant;
                                const comb = try qe_mod.LinearExpr.combine(alloc, nxt.expr, c, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                                acc.expr.deinit(alloc);
                                acc = .{ .expr = comb, .den = new_den };
                            } else if (nxt.expr.terms.len == 0) {
                                const c = nxt.expr.constant;
                                const comb = try qe_mod.LinearExpr.combine(alloc, acc.expr, c, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                                acc.expr.deinit(alloc);
                                acc = .{ .expr = comb, .den = new_den };
                            } else {
                                return error.NonLinearTerm;
                            }
                        }
                        return acc;
                    }
                    if (std.mem.eql(u8, op, "/")) {
                        if (args.len != 2) return error.ArityMismatch;
                        try self.setDomain(.real);
                        var num = try self.buildArith(args[0]);
                        errdefer num.deinit(alloc);
                        var den = try self.buildArith(args[1]);
                        defer den.deinit(alloc);
                        if (den.expr.terms.len != 0 or den.expr.constant == 0) return error.NonLinearTerm;
                        const dc = den.expr.constant;
                        const sign_d: i128 = if (dc < 0) -1 else 1;
                        const abs_d: i128 = if (dc < 0) -dc else dc;
                        const new_den = expr.checkedMul(num.den, abs_d) orelse return error.Overflow;
                        const scaled_num = try qe_mod.LinearExpr.combine(alloc, num.expr, sign_d * den.den, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                        num.expr.deinit(alloc);
                        return .{ .expr = scaled_num, .den = new_den };
                    }
                    if (std.mem.eql(u8, op, "to_real")) {
                        if (args.len != 1) return error.ArityMismatch;
                        try self.setDomain(.real);
                        return self.buildArith(args[0]);
                    }
                    if (std.mem.eql(u8, op, "div") or std.mem.eql(u8, op, "mod")) {
                        if (args.len != 2) return error.ArityMismatch;
                        try self.setDomain(.int);
                        var lhs = try self.buildArith(args[0]);
                        defer lhs.deinit(alloc);
                        var rhs = try self.buildArith(args[1]);
                        defer rhs.deinit(alloc);
                        if (lhs.den != 1 or rhs.den != 1 or rhs.expr.terms.len != 0 or rhs.expr.constant == 0) {
                            return error.NonLinearTerm;
                        }
                        const raw_d = rhs.expr.constant;
                        const abs_d: i128 = if (raw_d < 0) -raw_d else raw_d;
                        const sign_d: i128 = if (raw_d < 0) -1 else 1;
                        if (lhs.expr.terms.len == 0) {
                            const q_c = sign_d * @divFloor(lhs.expr.constant, abs_d);
                            const r_c = @mod(lhs.expr.constant, abs_d);
                            return .{
                                .expr = qe_mod.LinearExpr.constantOnly(if (std.mem.eql(u8, op, "div")) q_c else r_c),
                                .den = 1,
                            };
                        }
                        // Introduce auxiliary existential Euclidean `(q_aux, r_aux)` with `lhs == raw_d * q_aux + r_aux /\ 0 <= r_aux < |raw_d|`!
                        const q_v = try self.allocQeVar("__qe_q", null, null);
                        const r_v = try self.allocQeVar("__qe_r", null, null);
                        try self.aux_vars.append(alloc, q_v);
                        try self.aux_vars.append(alloc, r_v);

                        var q_e = try qe_mod.LinearExpr.singleVar(alloc, q_v, -raw_d, 0);
                        defer q_e.deinit(alloc);
                        var r_e = try qe_mod.LinearExpr.singleVar(alloc, r_v, -1, 0);
                        defer r_e.deinit(alloc);
                        var lhs_m_dq = try qe_mod.LinearExpr.combine(alloc, lhs.expr, 1, q_e, 1, 0);
                        defer lhs_m_dq.deinit(alloc);
                        var eq_zero = try qe_mod.LinearExpr.combine(alloc, lhs_m_dq, 1, r_e, 1, 0);
                        defer eq_zero.deinit(alloc);

                        try self.aux_conds.append(alloc, try self.arena.mkLiaEq(eq_zero));
                        const r_ge0 = try qe_mod.LinearExpr.singleVar(alloc, r_v, -1, 0);
                        try self.aux_conds.append(alloc, try self.arena.mkLiaLeOwned(r_ge0));
                        const r_lt = try qe_mod.LinearExpr.singleVar(alloc, r_v, 1, -(abs_d - 1));
                        try self.aux_conds.append(alloc, try self.arena.mkLiaLeOwned(r_lt));

                        const res_v = if (std.mem.eql(u8, op, "div")) q_v else r_v;
                        return .{ .expr = try qe_mod.LinearExpr.singleVar(alloc, res_v, 1, 0), .den = 1 };
                    }
                    return error.UnsupportedQuantifierDomain;
                },
            }
        }

        fn flushAuxIntoAtom(self: *QeBuilderCtx, atom_fid: qe_mod.QeFormulaId) qe_mod.QeError!qe_mod.QeFormulaId {
            if (self.aux_vars.items.len == 0) return atom_fid;
            const alloc = self.runner.allocator;
            defer {
                self.aux_vars.clearRetainingCapacity();
                self.aux_conds.clearRetainingCapacity();
            }
            try self.aux_conds.append(alloc, atom_fid);
            const conj = try self.arena.mkAnd(self.aux_conds.items);
            const ex = try self.arena.mkExists(.int, self.aux_vars.items, conj);
            return self.arena.eliminateAll(ex);
        }

        fn tryFastModZeroEq(self: *QeBuilderCtx, lhs_sx: SExpr, rhs_sx: SExpr) (SmtLibError || qe_mod.QeError)!?qe_mod.QeFormulaId {
            // Pattern `(= (mod expr d) c)` or `(= c (mod expr d))`:
            const mod_and_rem: ?struct { mod_args: []const SExpr, rem_sx: SExpr } = blk: {
                if (lhs_sx == .list and lhs_sx.list.len == 3 and lhs_sx.list[0] == .atom and std.mem.eql(u8, lhs_sx.list[0].atom, "mod")) {
                    break :blk .{ .mod_args = lhs_sx.list[1..], .rem_sx = rhs_sx };
                }
                if (rhs_sx == .list and rhs_sx.list.len == 3 and rhs_sx.list[0] == .atom and std.mem.eql(u8, rhs_sx.list[0].atom, "mod")) {
                    break :blk .{ .mod_args = rhs_sx.list[1..], .rem_sx = lhs_sx };
                }
                break :blk null;
            };
            const mr = mod_and_rem orelse return null;
            if (self.aux_vars.items.len != 0) return null;

            const saved_dom = self.inferred_domain;
            var d_term = self.buildArith(mr.mod_args[1]) catch {
                self.inferred_domain = saved_dom;
                return null;
            };
            defer d_term.deinit(self.runner.allocator);
            if (d_term.den != 1 or d_term.expr.terms.len != 0 or d_term.expr.constant == 0 or self.aux_vars.items.len != 0) {
                return null;
            }
            var c_term = self.buildArith(mr.rem_sx) catch return null;
            defer c_term.deinit(self.runner.allocator);
            if (c_term.den != 1 or c_term.expr.terms.len != 0 or self.aux_vars.items.len != 0) {
                return null;
            }

            try self.setDomain(.int);
            const abs_d: i128 = if (d_term.expr.constant < 0) -d_term.expr.constant else d_term.expr.constant;
            const rem_c = c_term.expr.constant;
            if (rem_c < 0 or rem_c >= abs_d) {
                // Still evaluate `mod_args[0]` to validate syntax/types:
                var e_chk = try self.buildArith(mr.mod_args[0]);
                e_chk.deinit(self.runner.allocator);
                return try self.flushAuxIntoAtom(qe_mod.QeArena.id_false);
            }
            var e_term = try self.buildArith(mr.mod_args[0]);
            defer e_term.deinit(self.runner.allocator);
            if (e_term.den != 1) return error.TypeMismatch;
            const shifted = try qe_mod.LinearExpr.combine(
                self.runner.allocator,
                e_term.expr,
                1,
                qe_mod.LinearExpr.constantOnly(0),
                0,
                -rem_c,
            );
            const div_fid = try self.arena.mkLiaDivOwned(abs_d, shifted);
            return try self.flushAuxIntoAtom(div_fid);
        }

        fn buildCmp(self: *QeBuilderCtx, op: []const u8, a_sx: SExpr, b_sx: SExpr) (SmtLibError || qe_mod.QeError)!qe_mod.QeFormulaId {
            const alloc = self.runner.allocator;
            if (std.mem.eql(u8, op, "=")) {
                if (try self.tryFastModZeroEq(a_sx, b_sx)) |fast_fid| return fast_fid;
            }
            var a = try self.buildArith(a_sx);
            defer a.deinit(alloc);
            var b = try self.buildArith(b_sx);
            defer b.deinit(alloc);
            if (a.den != 1 or b.den != 1) try self.setDomain(.real);
            const dom = self.inferred_domain orelse .int;

            // `a - b` scaled by `a.den * b.den > 0`:
            const diff_ab = try qe_mod.LinearExpr.combine(alloc, a.expr, b.den, b.expr, -a.den, 0);
            var owned_ab = diff_ab;
            errdefer owned_ab.deinit(alloc);

            const raw_fid: qe_mod.QeFormulaId = switch (dom) {
                .int => blk: {
                    if (std.mem.eql(u8, op, "=")) {
                        const f = try self.arena.mkLiaEq(owned_ab);
                        owned_ab.deinit(alloc);
                        break :blk f;
                    }
                    if (std.mem.eql(u8, op, "<=")) {
                        const xfer = owned_ab;
                        owned_ab = .{};
                        break :blk try self.arena.mkLiaLeOwned(xfer);
                    }
                    if (std.mem.eql(u8, op, "<")) {
                        // `a < b` <=> `a - b + 1 <= 0`!
                        owned_ab.constant = expr.checkedAdd(owned_ab.constant, 1) orelse return error.Overflow;
                        const xfer = owned_ab;
                        owned_ab = .{};
                        break :blk try self.arena.mkLiaLeOwned(xfer);
                    }
                    if (std.mem.eql(u8, op, ">=")) {
                        const neg_e = try qe_mod.LinearExpr.combine(alloc, owned_ab, -1, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                        owned_ab.deinit(alloc);
                        break :blk try self.arena.mkLiaLeOwned(neg_e);
                    }
                    if (std.mem.eql(u8, op, ">")) {
                        const neg_p1 = try qe_mod.LinearExpr.combine(alloc, owned_ab, -1, qe_mod.LinearExpr.constantOnly(0), 0, 1);
                        owned_ab.deinit(alloc);
                        break :blk try self.arena.mkLiaLeOwned(neg_p1);
                    }
                    unreachable;
                },
                .real => blk: {
                    if (std.mem.eql(u8, op, "=")) {
                        const le1 = try self.arena.mkLraLe(false, owned_ab);
                        const neg_e = try qe_mod.LinearExpr.combine(alloc, owned_ab, -1, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                        owned_ab.deinit(alloc);
                        const le2 = try self.arena.mkLraLeOwned(false, neg_e);
                        break :blk try self.arena.mkAnd(&.{ le1, le2 });
                    }
                    if (std.mem.eql(u8, op, "<=")) {
                        const xfer = owned_ab;
                        owned_ab = .{};
                        break :blk try self.arena.mkLraLeOwned(false, xfer);
                    }
                    if (std.mem.eql(u8, op, "<")) {
                        const xfer = owned_ab;
                        owned_ab = .{};
                        break :blk try self.arena.mkLraLeOwned(true, xfer);
                    }
                    if (std.mem.eql(u8, op, ">=")) {
                        const neg_e = try qe_mod.LinearExpr.combine(alloc, owned_ab, -1, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                        owned_ab.deinit(alloc);
                        break :blk try self.arena.mkLraLeOwned(false, neg_e);
                    }
                    if (std.mem.eql(u8, op, ">")) {
                        const neg_e = try qe_mod.LinearExpr.combine(alloc, owned_ab, -1, qe_mod.LinearExpr.constantOnly(0), 0, 0);
                        owned_ab.deinit(alloc);
                        break :blk try self.arena.mkLraLeOwned(true, neg_e);
                    }
                    unreachable;
                },
            };
            return self.flushAuxIntoAtom(raw_fid);
        }

        fn buildFormula(self: *QeBuilderCtx, s: SExpr) (SmtLibError || qe_mod.QeError)!qe_mod.QeFormulaId {
            const alloc = self.runner.allocator;
            switch (s) {
                .str_lit => return error.TypeMismatch,
                .atom => |a| {
                    if (std.mem.eql(u8, a, "true")) return qe_mod.QeArena.id_true;
                    if (std.mem.eql(u8, a, "false")) return qe_mod.QeArena.id_false;
                    var i = self.env_names.items.len;
                    while (i > 0) {
                        i -= 1;
                        if (std.mem.eql(u8, self.env_names.items[i], a)) {
                            if (self.env_vals.items[i] == .let_bool) return self.env_vals.items[i].let_bool;
                            return error.TypeMismatch;
                        }
                    }
                    return error.UnsupportedQuantifierDomain;
                },
                .list => |items| {
                    if (items.len == 0) return error.ParseError;
                    // Indexed `((_ divisible d) expr)`:
                    if (items[0] == .list) {
                        const il = items[0].list;
                        if (il.len == 3 and il[0] == .atom and std.mem.eql(u8, il[0].atom, "_") and
                            il[1] == .atom and std.mem.eql(u8, il[1].atom, "divisible") and
                            il[2] == .atom and items.len == 2)
                        {
                            const d_val = std.fmt.parseInt(i128, il[2].atom, 10) catch return error.ParseError;
                            if (d_val <= 0) return error.ParseError;
                            try self.setDomain(.int);
                            var arg_t = try self.buildArith(items[1]);
                            defer arg_t.deinit(alloc);
                            if (arg_t.den != 1) return error.TypeMismatch;
                            const df = try self.arena.mkLiaDiv(d_val, arg_t.expr);
                            return self.flushAuxIntoAtom(df);
                        }
                        return error.UnsupportedQuantifierDomain;
                    }
                    if (items[0] != .atom) return error.ParseError;
                    const op = items[0].atom;
                    const args = items[1..];

                    if (std.mem.eql(u8, op, "!")) {
                        if (args.len < 1) return error.ParseError;
                        return self.buildFormula(args[0]);
                    }
                    if (std.mem.eql(u8, op, "not")) {
                        if (args.len != 1) return error.ArityMismatch;
                        return self.arena.mkNot(try self.buildFormula(args[0]));
                    }
                    if (std.mem.eql(u8, op, "and")) {
                        var ch = try alloc.alloc(qe_mod.QeFormulaId, args.len);
                        defer alloc.free(ch);
                        for (args, 0..) |a, i| ch[i] = try self.buildFormula(a);
                        return self.arena.mkAnd(ch);
                    }
                    if (std.mem.eql(u8, op, "or")) {
                        var ch = try alloc.alloc(qe_mod.QeFormulaId, args.len);
                        defer alloc.free(ch);
                        for (args, 0..) |a, i| ch[i] = try self.buildFormula(a);
                        return self.arena.mkOr(ch);
                    }
                    if (std.mem.eql(u8, op, "=>")) {
                        if (args.len < 2) return error.ArityMismatch;
                        var ch = try alloc.alloc(qe_mod.QeFormulaId, args.len);
                        defer alloc.free(ch);
                        for (args[0 .. args.len - 1], 0..) |a, i| {
                            ch[i] = try self.arena.mkNot(try self.buildFormula(a));
                        }
                        ch[args.len - 1] = try self.buildFormula(args[args.len - 1]);
                        return self.arena.mkOr(ch);
                    }
                    if (std.mem.eql(u8, op, "ite")) {
                        if (args.len != 3) return error.ArityMismatch;
                        const c = try self.buildFormula(args[0]);
                        const t = try self.buildFormula(args[1]);
                        const e = try self.buildFormula(args[2]);
                        const nc = try self.arena.mkNot(c);
                        const b1 = try self.arena.mkAnd(&.{ c, t });
                        const b2 = try self.arena.mkAnd(&.{ nc, e });
                        return self.arena.mkOr(&.{ b1, b2 });
                    }
                    if (std.mem.eql(u8, op, "divisible")) {
                        if (args.len != 2 or args[0] != .atom) return error.ParseError;
                        const d_val = std.fmt.parseInt(i128, args[0].atom, 10) catch return error.ParseError;
                        if (d_val <= 0) return error.ParseError;
                        try self.setDomain(.int);
                        var arg_t = try self.buildArith(args[1]);
                        defer arg_t.deinit(alloc);
                        if (arg_t.den != 1) return error.TypeMismatch;
                        const df = try self.arena.mkLiaDiv(d_val, arg_t.expr);
                        return self.flushAuxIntoAtom(df);
                    }
                    if (std.mem.eql(u8, op, "let")) {
                        if (args.len != 2 or args[0] != .list) return error.ParseError;
                        const mark = self.env_vals.items.len;
                        defer self.popEnvTo(mark);

                        // Evaluate all parallel `let` bindings in the outer scope before pushing:
                        const b_list = args[0].list;
                        var p_names = try alloc.alloc([]const u8, b_list.len);
                        defer alloc.free(p_names);
                        var p_vals = try alloc.alloc(QeVarBinding, b_list.len);
                        var built_p: usize = 0;
                        var pushed_p: usize = 0;
                        var p_vals_owned = true;
                        errdefer if (p_vals_owned) {
                            for (p_vals[pushed_p..built_p]) |*pv| {
                                if (pv.* == .let_arith) pv.let_arith.expr.deinit(alloc);
                            }
                            alloc.free(p_vals);
                        };

                        for (b_list, 0..) |pair, idx| {
                            if (pair != .list or pair.list.len != 2 or pair.list[0] != .atom) {
                                return error.ParseError;
                            }
                            p_names[idx] = pair.list[0].atom;
                            const saved_dom = self.inferred_domain;
                            if (self.buildArith(pair.list[1])) |at| {
                                if (self.aux_vars.items.len != 0) {
                                    var tmp_at = at;
                                    tmp_at.deinit(alloc);
                                    return error.UnsupportedQuantifierDomain;
                                }
                                p_vals[idx] = .{ .let_arith = .{
                                    .domain = self.inferred_domain orelse .int,
                                    .expr = at.expr,
                                    .den = at.den,
                                } };
                            } else |_| {
                                self.inferred_domain = saved_dom;
                                const bf = try self.buildFormula(pair.list[1]);
                                p_vals[idx] = .{ .let_bool = bf };
                            }
                            built_p = idx + 1;
                        }
                        for (0..b_list.len) |idx| {
                            try self.pushEnv(p_names[idx], p_vals[idx]);
                            pushed_p = idx + 1;
                        }
                        p_vals_owned = false;
                        alloc.free(p_vals);
                        return self.buildFormula(args[1]);
                    }
                    if (std.mem.eql(u8, op, "exists") or std.mem.eql(u8, op, "forall")) {
                        if (args.len != 2 or args[0] != .list) return error.ParseError;
                        const is_fa = std.mem.eql(u8, op, "forall");
                        const mark = self.env_vals.items.len;
                        defer self.popEnvTo(mark);

                        var qvars: std.ArrayList(u32) = .empty;
                        defer qvars.deinit(alloc);
                        var qdom: ?qe_mod.Domain = null;

                        for (args[0].list) |b| {
                            if (b != .list or b.list.len != 2 or b.list[0] != .atom or b.list[1] != .atom) {
                                return error.UnsupportedQuantifierDomain;
                            }
                            const sname = b.list[1].atom;
                            const dom: qe_mod.Domain = if (std.mem.eql(u8, sname, "Int"))
                                .int
                            else if (std.mem.eql(u8, sname, "Real"))
                                .real
                            else
                                return error.UnsupportedQuantifierDomain;
                            try self.setDomain(dom);
                            if (qdom) |qd| {
                                if (qd != dom) return error.UnsupportedQuantifierDomain;
                            } else {
                                qdom = dom;
                            }
                            const qv = try self.allocQeVar(b.list[0].atom, null, null);
                            try qvars.append(alloc, qv);
                            try self.pushEnv(b.list[0].atom, .{ .bound_var = .{ .qe_var = qv, .domain = dom } });
                        }
                        const body_fid = try self.buildFormula(args[1]);
                        const dom = qdom orelse (self.inferred_domain orelse .int);
                        return if (is_fa)
                            self.arena.mkForall(dom, qvars.items, body_fid)
                        else
                            self.arena.mkExists(dom, qvars.items, body_fid);
                    }
                    if (std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "<=") or
                        std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, ">=") or std.mem.eql(u8, op, ">"))
                    {
                        if (args.len < 2) return error.ArityMismatch;
                        var parts = try alloc.alloc(qe_mod.QeFormulaId, args.len - 1);
                        defer alloc.free(parts);
                        for (0..args.len - 1) |i| {
                            parts[i] = try self.buildCmp(op, args[i], args[i + 1]);
                        }
                        return self.arena.mkAnd(parts);
                    }
                    if (std.mem.eql(u8, op, "distinct")) {
                        if (args.len < 2) return error.ArityMismatch;
                        var neqs: std.ArrayList(qe_mod.QeFormulaId) = .empty;
                        defer neqs.deinit(alloc);
                        for (0..args.len) |i| {
                            for ((i + 1)..args.len) |j| {
                                const eq_ij = try self.buildCmp("=", args[i], args[j]);
                                try neqs.append(alloc, try self.arena.mkNot(eq_ij));
                            }
                        }
                        return self.arena.mkAnd(neqs.items);
                    }
                    return error.UnsupportedQuantifierDomain;
                },
            }
        }
    };

    fn lowerQeFormulaToLit(
        self: *SmtLibRunner,
        ctx: *const QeBuilderCtx,
        fid: qe_mod.QeFormulaId,
        memo: *std.AutoHashMapUnmanaged(qe_mod.QeFormulaId, sat.Lit),
    ) SmtLibError!sat.Lit {
        if (fid == qe_mod.QeArena.id_true) return self.true_lit;
        if (fid == qe_mod.QeArena.id_false) return sat.neg(self.true_lit);
        if (memo.get(fid)) |cached| return cached;

        const lit: sat.Lit = switch (ctx.arena.nodes.items[fid]) {
            .true_ => self.true_lit,
            .false_ => sat.neg(self.true_lit),
            .lia_le => |e| blk: {
                var terms: std.ArrayList(lia_mod.Term) = .empty;
                defer terms.deinit(self.allocator);
                for (e.terms) |t| {
                    const lv = ctx.free_lia_vars.items[t.var_id] orelse return error.UnsupportedTerm;
                    try terms.append(self.allocator, .{ .var_id = lv, .coeff = t.coeff });
                }
                const rhs = expr.checkedSub(0, e.constant) orelse return error.Overflow;
                break :blk try self.smt.mkLiaLe(terms.items, rhs);
            },
            .lia_div => |d| blk: {
                var li: LinearInt = .{ .constant = d.expr.constant };
                defer li.deinit(self.allocator);
                for (d.expr.terms) |t| {
                    const lv = ctx.free_lia_vars.items[t.var_id] orelse return error.UnsupportedTerm;
                    try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = t.coeff });
                }
                break :blk try self.mkLiaDivisibleLit(&li, d.divisor);
            },
            .lra_le => |r| blk: {
                var terms: std.ArrayList(nia_mod.NraSolver.Term) = .empty;
                defer terms.deinit(self.allocator);
                var rat_terms: std.ArrayList(rat_simplex.Term) = .empty;
                defer {
                    for (rat_terms.items) |*rt| rt.deinit();
                    rat_terms.deinit(self.allocator);
                }
                for (r.expr.terms) |t| {
                    const rv = ctx.free_real_vars.items[t.var_id] orelse return error.UnsupportedTerm;
                    try terms.append(self.allocator, .{ .var_id = rv, .coeff = @floatFromInt(t.coeff) });
                    var rc = try rat_simplex.BigRat.fromInt(self.allocator, t.coeff);
                    errdefer rc.deinit();
                    try rat_terms.append(self.allocator, .{ .var_id = rv, .coeff = rc });
                }
                const rhs_i = expr.checkedSub(0, r.expr.constant) orelse return error.Overflow;
                const rhs_f: f64 = @floatFromInt(rhs_i);
                var rhs_r = try rat_simplex.BigRat.fromInt(self.allocator, rhs_i);
                defer rhs_r.deinit();
                break :blk try self.mkNraAtomWithReqExact(terms.items, rhs_f, r.strict, !r.strict, &.{}, rat_terms.items, &rhs_r, true);
            },
            .not => |c| sat.neg(try self.lowerQeFormulaToLit(ctx, c, memo)),
            .and_ => |ch| blk: {
                var acc = try self.lowerQeFormulaToLit(ctx, ch[0], memo);
                for (ch[1..]) |cid| {
                    const cl = try self.lowerQeFormulaToLit(ctx, cid, memo);
                    self.smt.backtrackToRoot();
                    const saved_sc = self.smt.sat.scope_lits.items.len;
                    self.smt.sat.scope_lits.items.len = 0;
                    defer self.smt.sat.scope_lits.items.len = saved_sc;
                    acc = try self.smt.mkAnd(acc, cl);
                }
                break :blk acc;
            },
            .or_ => |ch| blk: {
                var acc = try self.lowerQeFormulaToLit(ctx, ch[0], memo);
                for (ch[1..]) |cid| {
                    const cl = try self.lowerQeFormulaToLit(ctx, cid, memo);
                    self.smt.backtrackToRoot();
                    const saved_sc = self.smt.sat.scope_lits.items.len;
                    self.smt.sat.scope_lits.items.len = 0;
                    defer self.smt.sat.scope_lits.items.len = saved_sc;
                    acc = try self.smt.mkOr(acc, cl);
                }
                break :blk acc;
            },
            .exists => return error.UnsupportedTerm,
        };
        try memo.put(self.allocator, fid, lit);
        return lit;
    }

    /// Attempts exact Presburger `LIA` (Cooper) or `LRA` (Loos–Weispfenning) quantifier elimination
    /// on `(exists ...)` / `(forall ...)`, returning `null` if the body uses UF/Arrays/BV/Strings/NIA.
    fn tryEvalViaExactQe(self: *SmtLibRunner, is_forall: bool, args: []const SExpr) SmtLibError!?sat.Lit {
        var ctx = try QeBuilderCtx.init(self, false);
        defer ctx.deinit();

        const head_atom: SExpr = .{ .atom = if (is_forall) "forall" else "exists" };
        const q_items = [_]SExpr{ head_atom, args[0], args[1] };
        const q_sx: SExpr = .{ .list = @constCast(&q_items) };

        const built_fid = ctx.buildFormula(q_sx) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Overflow => return error.Overflow,
            else => return null,
        };
        const qf_fid = ctx.arena.eliminateAll(built_fid) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Overflow => return error.Overflow,
            else => return null,
        };

        var memo: std.AutoHashMapUnmanaged(qe_mod.QeFormulaId, sat.Lit) = .empty;
        defer memo.deinit(self.allocator);
        return try self.lowerQeFormulaToLit(&ctx, qf_fid, &memo);
    }

    /// Performs exact syntactic Presburger `LIA` / `LRA` quantifier elimination on `formula_src`
    /// and returns a newly allocated NUL-free SMT-LIB2 quantifier-free formula string!
    pub fn eliminateQuantifiersToString(self: *SmtLibRunner, formula_src: []const u8) SmtLibError![]u8 {
        var p: Parser = .{ .src = formula_src };
        var sx = (try p.parseNext(self.allocator)) orelse return error.ParseError;
        defer sx.deinit(self.allocator);
        p.skipWs();
        if (p.pos != p.src.len) return error.ParseError;

        var ctx = try QeBuilderCtx.init(self, true);
        defer ctx.deinit();

        const built_fid = ctx.buildFormula(sx) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Overflow => return error.Overflow,
            error.NonLinearTerm => return error.NonLinearInt,
            error.ParseError => return error.ParseError,
            else => return error.UnsupportedTerm,
        };
        const qf_fid = ctx.arena.eliminateAll(built_fid) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Overflow => return error.Overflow,
            else => return error.UnsupportedTerm,
        };

        var name_slices = try self.allocator.alloc([]const u8, ctx.var_names.items.len);
        defer self.allocator.free(name_slices);
        for (ctx.var_names.items, 0..) |nm, i| name_slices[i] = nm;

        return ctx.arena.formatSmtLib(self.allocator, qf_fid, name_slices);
    }

    /// Checks whether two symbolic bit-vector memory slices `[base_a, base_a + len_a)` and
    /// `[base_b, base_b + len_b)` are guaranteed byte-disjoint in $\mathbb{Z}/2^w\mathbb{Z}$ under
    /// all assertions currently active in `self` (preserving incremental `push`/`pop` state).
    /// Returns `true` if proved disjoint (`0` overlap possible), or `false` if an overlapping byte witness exists.
    pub fn checkAbvDisjoint(
        self: *SmtLibRunner,
        base_a_src: []const u8,
        len_a: u64,
        base_b_src: []const u8,
        len_b: u64,
    ) SmtLibError!bool {
        var pa: Parser = .{ .src = base_a_src };
        var sx_a = (try pa.parseNext(self.allocator)) orelse return error.ParseError;
        defer sx_a.deinit(self.allocator);
        pa.skipWs();
        if (pa.pos != pa.src.len) return error.ParseError;

        var pb: Parser = .{ .src = base_b_src };
        var sx_b = (try pb.parseNext(self.allocator)) orelse return error.ParseError;
        defer sx_b.deinit(self.allocator);
        pb.skipWs();
        if (pb.pos != pb.src.len) return error.ParseError;

        if (len_a == 0 or len_b == 0) {
            self.last_result = .unsat;
            return true;
        }

        try self.flushRetiredAssumptionGuards();
        self.smt.backtrackToRoot();
        var va = try self.evalTerm(sx_a);
        defer va.deinit(self.allocator);
        var vb = try self.evalTerm(sx_b);
        defer vb.deinit(self.allocator);
        if (va.defLit() != null or vb.defLit() != null) return error.UnsupportedTerm;

        const wa: u8 = switch (va) {
            .bv => |b| b.val.width,
            .bv_wide => |bw| bw.width,
            else => return error.TypeMismatch,
        };
        const wb: u8 = switch (vb) {
            .bv => |b| b.val.width,
            .bv_wide => |bw| bw.width,
            else => return error.TypeMismatch,
        };
        if (wa != wb) return error.WidthMismatch;
        const mw = bv_prop_mod.widthMask128(wa);

        // Pigeonhole check: if `len_a + len_b > 2^w`, overlap is guaranteed whenever context is SAT!
        const la128: u128 = len_a;
        const lb128: u128 = len_b;
        const pigeonhole_overlap = (la128 - 1 > mw) or (lb128 - 1 > mw) or ((la128 - 1) > mw - (lb128 - 1));

        // Tier 1: `AbvMemorySolver` O(1) modular-difference / `ModResidue` / interval proof
        // (skipped only when the caller explicitly requested an UNSAT proof certificate):
        if (!pigeonhole_overlap) {
            if (va == .bv and vb == .bv and !self.opt_bv_word_prop) {
                const reg_a = abv_memory_mod.regionFromBvVal(&self.smt.bv, va.bv.val, la128);
                const reg_b = abv_memory_mod.regionFromBvVal(&self.smt.bv, vb.bv.val, lb128);
                if (abv_memory_mod.areRegionsDisjoint(null, &reg_a, &reg_b)) {
                    self.last_result = .unsat;
                    return true;
                }
            } else {
                const wba = try self.toWideBv(&va);
                const wbb = try self.toWideBv(&vb);
                // Sync root + scoped BvProp domains via `queryBvPropAbsVal`:
                const da = try self.smt.queryBvPropAbsVal(wba.node);
                const db = try self.smt.queryBvPropAbsVal(wbb.node);
                if (da.empty or db.empty) {
                    self.last_result = .unsat;
                    return true;
                }
                var reg_a = abv_memory_mod.regionFromBvProp(&self.smt.bv_prop, wba.node, la128);
                var reg_b = abv_memory_mod.regionFromBvProp(&self.smt.bv_prop, wbb.node, lb128);
                reg_a.abs_base = da;
                reg_b.abs_base = db;
                if (abv_memory_mod.areRegionsDisjoint(&self.smt.bv_prop, &reg_a, &reg_b)) {
                    self.last_result = .unsat;
                    return true;
                }
            }
        }

        // Tier 2: Complete CDCL(T) / `BvProp` overlap check via exact modular range equivalence:
        // `[a, a + len_a)` overlaps `[b, b + len_b)` in `Z/2^w Z` iff
        // `((b - a) <u len_a) \/ ((a - b) <u len_b)`!
        if (pigeonhole_overlap) {
            const res = try self.runCheckSatOrOptimize(&.{});
            return res == .unsat;
        }

        const ov_lit: sat.Lit = if (va == .bv and vb == .bv and !self.opt_bv_word_prop and wa <= 64) blk: {
            const diff_ba = try self.smt.bv.bvSub(vb.bv.val, va.bv.val);
            const diff_ab = try self.smt.bv.bvSub(va.bv.val, vb.bv.val);
            const c_la = try bv_mod.BvBuilder.bvConst(wa, len_a);
            const c_lb = try bv_mod.BvBuilder.bvConst(wa, len_b);
            const hit_a = try self.smt.bv.bvUlt(diff_ba, c_la);
            const hit_b = try self.smt.bv.bvUlt(diff_ab, c_lb);
            const any_hit = try self.smt.bv.aig.mkOr(hit_a, hit_b);
            break :blk try self.smt.blastBvPred(any_hit);
        } else blk: {
            const wba = try self.toWideBv(&va);
            const wbb = try self.toWideBv(&vb);
            const diff_ba = self.smt.bv_prop.bvSub(wbb.node, wba.node) catch return error.OutOfMemory;
            const diff_ab = self.smt.bv_prop.bvSub(wba.node, wbb.node) catch return error.OutOfMemory;
            const c_la = self.smt.bv_prop.bvConst(la128, wa) catch return error.OutOfMemory;
            const c_lb = self.smt.bv_prop.bvConst(lb128, wa) catch return error.OutOfMemory;
            const hit_a = self.smt.bv_prop.bvUlt(diff_ba, c_la) catch return error.OutOfMemory;
            const hit_b = self.smt.bv_prop.bvUlt(diff_ab, c_lb) catch return error.OutOfMemory;
            const la_lit = try self.smt.mkBvPropPred(hit_a);
            const lb_lit = try self.smt.mkBvPropPred(hit_b);
            const disj = try self.smt.newBoolVar();
            self.smt.backtrackToRoot();
            self.smt.backtrack(0);
            const saved_sc = self.smt.sat.scope_lits.items.len;
            self.smt.sat.scope_lits.items.len = 0;
            defer self.smt.sat.scope_lits.items.len = saved_sc;
            // `disj => (la_lit \/ lb_lit)` and `(la_lit => disj)`, `(lb_lit => disj)`:
            try self.smt.sat.addTernary(sat.neg(disj), la_lit, lb_lit);
            try self.smt.sat.addBinary(sat.neg(la_lit), disj);
            try self.smt.sat.addBinary(sat.neg(lb_lit), disj);
            break :blk disj;
        };

        const assumps = [_]sat.Lit{ov_lit};
        const res = try self.runCheckSatOrOptimize(&assumps);
        return switch (res) {
            .unsat => true,
            .sat => false,
            .unknown => error.UnsupportedTerm,
        };
    }

    /// Evaluates an SMT-LIB2 bit-vector expression (`1..128`-bit) in the active incremental scope
    /// and returns its reduced-product `BvAbsVal` (`[umin, umax]`, `[smin, smax]`, `known_zero`, `known_one`).
    pub fn queryBvExprAbsVal(self: *SmtLibRunner, expr_src: []const u8) SmtLibError!bv_prop_mod.BvAbsVal {
        var p: Parser = .{ .src = expr_src };
        var ex = (try p.parseNext(self.allocator)) orelse return error.ParseError;
        defer ex.deinit(self.allocator);
        p.skipWs();
        if (p.pos != p.src.len) return error.ParseError;

        try self.flushRetiredAssumptionGuards();
        var val = try self.evalTerm(ex);
        defer val.deinit(self.allocator);
        if (val.defLit() != null) return error.UnsupportedTerm;
        const wb = try self.toWideBv(&val);
        return self.smt.queryBvPropAbsVal(wb.node);
    }

    const ListWriter = struct {
        allocator: Allocator,
        list: *std.ArrayList(u8),

        pub fn print(self: *ListWriter, comptime fmt: []const u8, args: anytype) Allocator.Error!void {
            var tmp: [256]u8 = undefined;
            const s = std.fmt.bufPrint(&tmp, fmt, args) catch {
                const dyn = try std.fmt.allocPrint(self.allocator, fmt, args);
                defer self.allocator.free(dyn);
                try self.list.appendSlice(self.allocator, dyn);
                return;
            };
            try self.list.appendSlice(self.allocator, s);
        }

        pub fn writeAll(self: *ListWriter, bytes: []const u8) Allocator.Error!void {
            try self.list.appendSlice(self.allocator, bytes);
        }
    };

    pub fn run(self: *SmtLibRunner, script: []const u8, writer: anytype) SmtLibError!void {
        if (!self.opt_bv_word_prop_explicit and !self.opt_produce_proofs and
            !self.smt.enable_proof_log and !self.in_core_replay and self.fun_list.items.len == 0)
        {
            const has_bridge = std.mem.indexOf(u8, script, "bv2nat") != null or
                std.mem.indexOf(u8, script, "bv2int") != null or
                std.mem.indexOf(u8, script, "int2bv") != null;
            if (has_bridge and
                std.mem.indexOf(u8, script, ":bv-word-prop") == null and
                std.mem.indexOf(u8, script, ":produce-proofs") == null and
                std.mem.indexOf(u8, script, "to_fp") == null and
                std.mem.indexOf(u8, script, "forall") == null and
                std.mem.indexOf(u8, script, "exists") == null)
            {
                self.opt_bv_word_prop = true;
            }
        }
        var parser: Parser = .{ .src = script };
        while (try parser.parseNext(self.allocator)) |cmd_val| {
            var cmd = cmd_val;
            defer cmd.deinit(self.allocator);
            const should_exit = try self.execCommandSExpr(cmd, writer);
            if (should_exit) break;
        }
    }

    fn execCommandSExpr(self: *SmtLibRunner, cmd: SExpr, writer: anytype) SmtLibError!bool {
        if (cmd != .list or cmd.list.len == 0 or cmd.list[0] != .atom) return error.ParseError;
        const op = cmd.list[0].atom;

        // Only read-only inspection commands may inspect the pending `check-sat-assuming` model
        // before deferred assumption guards & NRA snapshots are flushed.
        const is_read_only_inspect = std.mem.eql(u8, op, "get-value") or
            std.mem.eql(u8, op, "get-model") or
            std.mem.eql(u8, op, "get-objectives") or
            std.mem.eql(u8, op, "get-unsat-core") or
            std.mem.eql(u8, op, "get-proof") or
            std.mem.eql(u8, op, "get-info") or
            std.mem.eql(u8, op, "get-option") or
            std.mem.eql(u8, op, "echo") or
            std.mem.eql(u8, op, "exit");
        if (!is_read_only_inspect) {
            // A retained optimum is only valid until the next mutation/solve.
            if (self.smt.last_opt_sat_model != null) {
                self.smt.clearOptimizationModel();
                self.last_result = null;
            }
            try self.flushRetiredAssumptionGuards();
        }

        if (std.mem.eql(u8, op, "set-logic") or std.mem.eql(u8, op, "set-info")) {
            if (std.mem.eql(u8, op, "set-logic") and cmd.list.len >= 2 and cmd.list[1] == .atom) {
                const lg = cmd.list[1].atom;
                if (std.mem.eql(u8, lg, "HORN")) {
                    if (self.has_non_horn_cmds or self.smt.sat.scope_lits.items.len > 0) {
                        return error.UnsupportedCommand;
                    }
                    self.is_horn_mode = true;
                    try self.appendChcCommand(cmd);
                } else if (std.mem.eql(u8, lg, "QF_NRA_TRANS") or std.mem.eql(u8, lg, "OMT_TRANS")) {
                    self.is_trans_logic = true;
                } else if ((std.mem.eql(u8, lg, "QF_BVLIA") or std.mem.eql(u8, lg, "QF_UFBVLIA") or std.mem.eql(u8, lg, "QF_AUFBVLIA")) and
                    !self.opt_bv_word_prop_explicit and !self.opt_produce_proofs and
                    !self.smt.enable_proof_log and !self.in_core_replay)
                {
                    self.opt_bv_word_prop = true;
                }
            }
            if (self.opt_print_success) try writer.writeAll("success\n");
            return false;
        } else if (std.mem.eql(u8, op, "set-option")) {
            if (cmd.list.len >= 3 and cmd.list[1] == .atom) {
                const opt_name = cmd.list[1].atom;
                const raw_v: ?[]const u8 = switch (cmd.list[2]) {
                    .atom => |a| a,
                    .str_lit => |s| s,
                    .list => null,
                };
                if (raw_v) |rv| {
                    const opt_val = std.mem.eql(u8, rv, "true");
                    if (std.mem.eql(u8, opt_name, ":produce-models")) {
                        self.opt_produce_models = opt_val;
                    } else if (std.mem.eql(u8, opt_name, ":produce-proofs")) {
                        self.opt_produce_proofs = opt_val;
                        if (opt_val) {
                            self.smt.enableProofLog();
                            if (!self.opt_bv_word_prop_explicit and self.fun_list.items.len == 0) {
                                self.opt_bv_word_prop = false;
                            }
                        }
                    } else if (std.mem.eql(u8, opt_name, ":produce-unsat-cores")) {
                        self.opt_produce_unsat_cores = opt_val;
                    } else if (std.mem.eql(u8, opt_name, ":print-success")) {
                        self.opt_print_success = opt_val;
                    } else if (std.mem.eql(u8, opt_name, ":bv-word-prop")) {
                        self.opt_bv_word_prop = opt_val;
                        self.opt_bv_word_prop_explicit = true;
                    } else if (std.mem.eql(u8, opt_name, ":proof-format")) {
                        if (proof_io.ProofFormat.parse(rv)) |pf| self.proof_format = pf;
                    }
                }
            }
            if (self.opt_print_success) try writer.writeAll("success\n");
            return false;
        } else if (std.mem.eql(u8, op, "get-info")) {
            if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                const key = cmd.list[1].atom;
                if (std.mem.eql(u8, key, ":name")) {
                    try writer.writeAll("(:name \"lemma\")\n");
                } else if (std.mem.eql(u8, key, ":version")) {
                    try writer.writeAll("(:version \"1.10.0\")\n");
                } else if (std.mem.eql(u8, key, ":all-statistics")) {
                    try self.writeStats(writer);
                } else {
                    try writer.print("({s} \"supported\")\n", .{key});
                }
            }
        } else if (std.mem.eql(u8, op, "echo")) {
            if (cmd.list.len != 2) return error.ParseError;
            switch (cmd.list[1]) {
                .str_lit => |st| {
                    try writer.writeAll("\"");
                    for (st) |ch| {
                        if (ch == '"') try writer.writeAll("\"\"") else try writer.print("{c}", .{ch});
                    }
                    try writer.writeAll("\"\n");
                },
                .atom => |at| try writer.print("{s}\n", .{at}),
                .list => return error.ParseError,
            }
        } else if (std.mem.eql(u8, op, "reset") or std.mem.eql(u8, op, "reset-assertions")) {
            try self.resetState();
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "exit")) {
            if (self.opt_print_success) try writer.writeAll("success\n");
            return true;
        } else if (std.mem.eql(u8, op, "declare-sort")) {
            if (cmd.list.len < 2 or cmd.list[1] != .atom) return error.ParseError;
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            _ = try self.declareSort(cmd.list[1].atom);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-datatype")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            try self.handleDeclareDatatype(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-datatypes")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            try self.handleDeclareDatatypes(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-rel") or std.mem.eql(u8, op, "declare-var") or std.mem.eql(u8, op, "rule")) {
            if (self.has_non_horn_cmds or self.smt.sat.scope_lits.items.len > 0) return error.UnsupportedCommand;
            self.is_horn_mode = true;
            self.has_horn_spacer_cmds = true;
            self.has_horn_rel_or_assert = true;
            try self.appendChcCommand(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "query")) {
            if (self.has_non_horn_cmds or self.smt.sat.scope_lits.items.len > 0) return error.UnsupportedCommand;
            self.is_horn_mode = true;
            self.has_horn_spacer_cmds = true;
            const res = try self.runHornSolve(cmd);
            self.last_result = res;
            switch (res) {
                .sat => try writer.writeAll("sat\n"),
                .unsat => try writer.writeAll("unsat\n"),
                .unknown => try writer.writeAll("unknown\n"),
            }
        } else if (std.mem.eql(u8, op, "declare-const")) {
            if (cmd.list.len != 3 or cmd.list[1] != .atom) return error.ParseError;
            if (self.is_horn_mode) {
                if (self.has_horn_spacer_cmds or self.has_horn_rel_or_assert) {
                    return error.UnsupportedCommand;
                }
                // Standard SMT-LIB2 `(set-logic HORN)` script declaring existential constants -> solve via full SMT engine!
                self.is_horn_mode = false;
                self.chc_script_buf.clearRetainingCapacity();
            }
            self.has_non_horn_cmds = true;
            const s = try self.parseSort(cmd.list[2]);
            try self.declareFun(cmd.list[1].atom, &.{}, s);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-fun")) {
            if (cmd.list.len != 4 or cmd.list[1] != .atom or cmd.list[2] != .list) return error.ParseError;
            if (self.is_horn_mode) {
                const ret_sort_peek = try self.parseSort(cmd.list[3]);
                if (ret_sort_peek == .bool_) {
                    self.has_horn_rel_or_assert = true;
                    try self.appendChcCommand(cmd);
                } else if (self.has_horn_spacer_cmds or self.has_horn_rel_or_assert) {
                    return error.UnsupportedCommand;
                } else {
                    self.is_horn_mode = false;
                    self.chc_script_buf.clearRetainingCapacity();
                    self.has_non_horn_cmds = true;
                    const args_sexpr = cmd.list[2].list;
                    const arg_sorts = try self.allocator.alloc(Sort, args_sexpr.len);
                    defer self.allocator.free(arg_sorts);
                    for (args_sexpr, 0..) |as, idx| arg_sorts[idx] = try self.parseSort(as);
                    try self.declareFun(cmd.list[1].atom, arg_sorts, ret_sort_peek);
                    try self.recordReplayCmd(cmd);
                }
            } else {
                self.has_non_horn_cmds = true;
                const args_sexpr = cmd.list[2].list;
                const arg_sorts = try self.allocator.alloc(Sort, args_sexpr.len);
                defer self.allocator.free(arg_sorts);
                for (args_sexpr, 0..) |as, idx| arg_sorts[idx] = try self.parseSort(as);
                const ret_sort = try self.parseSort(cmd.list[3]);
                try self.declareFun(cmd.list[1].atom, arg_sorts, ret_sort);
                try self.recordReplayCmd(cmd);
            }
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "define-fun")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            try self.handleDefineFun(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "define-fun-rec")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            try self.handleDefineFunRec(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "define-funs-rec")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            try self.handleDefineFunsRec(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "assert")) {
            if (cmd.list.len != 2) return error.ParseError;
            if (self.is_horn_mode) {
                self.has_horn_rel_or_assert = true;
                try self.appendChcCommand(cmd);
            } else {
                self.has_non_horn_cmds = true;
                try self.handleAssert(cmd.list[1]);
            }
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "push")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            var n: u32 = 1;
            if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                n = std.fmt.parseInt(u32, cmd.list[1].atom, 10) catch return error.ParseError;
            }
            try self.pushScopes(n);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "pop")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            var n: u32 = 1;
            if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                n = std.fmt.parseInt(u32, cmd.list[1].atom, 10) catch return error.ParseError;
            }
            try self.popScopes(n);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "assert-soft")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            if (cmd.list.len < 2) return error.ParseError;
            const lit = try self.evalBool(cmd.list[1]);
            var weight: u64 = 1;
            var k: usize = 2;
            while (k + 1 < cmd.list.len) : (k += 2) {
                if (cmd.list[k] == .atom and std.mem.eql(u8, cmd.list[k].atom, ":weight") and cmd.list[k + 1] == .atom) {
                    weight = std.fmt.parseInt(u64, cmd.list[k + 1].atom, 10) catch return error.ParseError;
                }
            }
            if (weight > 0) try self.soft_clauses.append(self.allocator, .{ .lit = lit, .weight = weight });
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "minimize") or std.mem.eql(u8, op, "maximize")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            if (cmd.list.len != 2) return error.ParseError;
            const is_max = std.mem.eql(u8, op, "maximize");
            if (!self.hasNraState()) {
                if (self.evalInt(cmd.list[1])) |li_val| {
                    var li = li_val;
                    defer li.deinit(self.allocator);
                    if (li.def_lit == null) {
                        const dir: omt_mod.ObjDirection = if (is_max) .maximize else .minimize;
                        const copy = try self.allocator.dupe(lia_mod.Term, li.terms.items);
                        self.objectives.append(self.allocator, .{ .direction = dir, .terms = copy, .constant = li.constant }) catch |err| {
                            self.allocator.free(copy);
                            return err;
                        };
                        if (self.opt_print_success) try writer.writeAll("success\n");
                        return false;
                    }
                } else |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => {},
                }
            }
            var txt_buf: std.ArrayList(u8) = .empty;
            var owns_txt = true;
            errdefer if (owns_txt) txt_buf.deinit(self.allocator);
            var lw = ListWriter{ .allocator = self.allocator, .list = &txt_buf };
            try writeSExpr(&lw, cmd.list[1]);
            const txt_slice = try txt_buf.toOwnedSlice(self.allocator);
            owns_txt = false;
            self.trans_objectives.append(self.allocator, .{
                .direction = if (is_max) .maximize else .minimize,
                .expr_text = txt_slice,
            }) catch |err| {
                if (txt_slice.len > 0) self.allocator.free(txt_slice);
                return err;
            };
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "check-sat")) {
            if (self.is_horn_mode and self.has_non_horn_cmds) return error.UnsupportedCommand;
            const res = if (self.is_horn_mode)
                try self.runHornSolve(null)
            else
                try self.runCheckSatOrOptimize(&.{});
            self.last_result = res;
            switch (res) {
                .sat => try writer.writeAll("sat\n"),
                .unsat => try writer.writeAll("unsat\n"),
                .unknown => try writer.writeAll("unknown\n"),
            }
        } else if (std.mem.eql(u8, op, "check-sat-assuming")) {
            if (self.is_horn_mode) return error.UnsupportedCommand;
            self.has_non_horn_cmds = true;
            if (cmd.list.len != 2 or cmd.list[1] != .list) return error.ParseError;
            const res = try self.handleCheckSatAssuming(cmd.list[1].list);
            self.last_result = res;
            switch (res) {
                .sat => try writer.writeAll("sat\n"),
                .unsat => try writer.writeAll("unsat\n"),
                .unknown => try writer.writeAll("unknown\n"),
            }
        } else if (std.mem.eql(u8, op, "get-unsat-core")) {
            try self.writeUnsatCore(writer);
        } else if (std.mem.eql(u8, op, "get-value")) {
            if (self.last_result != .sat) return error.NoModelAvailable;
            if (cmd.list.len != 2 or cmd.list[1] != .list) return error.ParseError;
            try self.writeGetValue(cmd.list[1].list, writer);
        } else if (std.mem.eql(u8, op, "get-proof")) {
            try self.writeProof(writer);
        } else if (std.mem.eql(u8, op, "get-objectives")) {
            try self.writeObjectives(writer);
        } else if (std.mem.eql(u8, op, "get-model")) {
            if (self.is_horn_mode and self.last_chc_model_str != null) {
                try writer.writeAll(self.last_chc_model_str.?);
            } else {
                if (self.last_result != .sat) return error.NoModelAvailable;
                try self.writeModel(writer);
            }
        } else {
            return error.UnsupportedCommand;
        }
        return false;
    }

    fn reserveDtName(self: *SmtLibRunner, name: []const u8) SmtLibError!dt_mod.DatatypeId {
        if (self.dt_sorts.contains(name)) return error.DuplicateSymbol;
        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);
        try self.dt_names.ensureUnusedCapacity(self.allocator, 1);
        try self.dt_sorts.ensureUnusedCapacity(self.allocator, 1);
        const dt_id = try self.smt.reserveDatatype();
        self.dt_names.appendAssumeCapacity(copy);
        self.dt_sorts.putAssumeCapacity(copy, dt_id);
        return dt_id;
    }

    /// Handles `(declare-datatype Name ((Cons1 (sel1 S1) ...) (Cons2) ...))`.
    fn handleDeclareDatatype(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        if (args.len != 2 or args[0] != .atom or args[1] != .list) return error.ParseError;
        const dt_id = try self.reserveDtName(args[0].atom);
        try self.populateDatatypeSExpr(dt_id, args[1].list);
    }

    /// Handles SMT-LIB 2.6 `(declare-datatypes ((Name1 0) (Name2 0)) ( ((Cons1...)) ((Cons2...)) ))`
    /// AND Z3 SMT-LIB 2.5 `(declare-datatypes () ((Name1 (Cons1 ...)) ...))`!
    fn handleDeclareDatatypes(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        if (args.len != 2 or args[0] != .list or args[1] != .list) return error.ParseError;

        // Z3 2.5 syntax: `(declare-datatypes () ((List (Nil) (Cons (head Int) (tail List)))))`
        if (args[0].list.len == 0 and args[1].list.len > 0 and args[1].list[0] == .list and
            args[1].list[0].list.len >= 2 and args[1].list[0].list[0] == .atom)
        {
            // Validate all names before mutating state so duplicates leave zero partial reservations:
            for (args[1].list, 0..) |entry, idx| {
                if (entry != .list or entry.list.len < 2 or entry.list[0] != .atom) return error.ParseError;
                const nm = entry.list[0].atom;
                if (self.dt_sorts.contains(nm)) return error.DuplicateSymbol;
                for (args[1].list[0..idx]) |prev| {
                    if (std.mem.eql(u8, prev.list[0].atom, nm)) return error.DuplicateSymbol;
                }
            }
            var ids = try self.allocator.alloc(dt_mod.DatatypeId, args[1].list.len);
            defer self.allocator.free(ids);
            for (args[1].list, 0..) |entry, idx| {
                ids[idx] = try self.reserveDtName(entry.list[0].atom);
            }
            for (args[1].list, 0..) |entry, idx| {
                try self.populateDatatypeSExpr(ids[idx], entry.list[1..]);
            }
            return;
        }

        // Standard SMT-LIB 2.6 syntax: `((Name1 0) ...) ( ((Ctor1 ...)) ... )`
        if (args[0].list.len != args[1].list.len) return error.ParseError;
        const names = try self.allocator.alloc([]const u8, args[0].list.len);
        defer self.allocator.free(names);
        for (args[0].list, 0..) |sort_decl, idx| {
            const dname = switch (sort_decl) {
                .atom => |a| a,
                .list => |l| if (l.len >= 1 and l[0] == .atom) l[0].atom else return error.ParseError,
                .str_lit => return error.ParseError,
            };
            if (self.dt_sorts.contains(dname)) return error.DuplicateSymbol;
            for (names[0..idx]) |prev| {
                if (std.mem.eql(u8, prev, dname)) return error.DuplicateSymbol;
            }
            names[idx] = dname;
        }
        var ids = try self.allocator.alloc(dt_mod.DatatypeId, args[0].list.len);
        defer self.allocator.free(ids);
        for (names, 0..) |dname, idx| {
            ids[idx] = try self.reserveDtName(dname);
        }
        for (args[1].list, 0..) |body_sexpr, idx| {
            if (body_sexpr != .list) return error.ParseError;
            try self.populateDatatypeSExpr(ids[idx], body_sexpr.list);
        }
    }

    fn populateDatatypeSExpr(self: *SmtLibRunner, dt_id: dt_mod.DatatypeId, ctor_list_in: []const SExpr) SmtLibError!void {
        // Unwrap optional `(par (...) ((C1 ...) ...))` wrapper if 0-param.
        var ctor_list = ctor_list_in;
        if (ctor_list.len == 3 and ctor_list[0] == .atom and std.mem.eql(u8, ctor_list[0].atom, "par") and ctor_list[2] == .list) {
            ctor_list = ctor_list[2].list;
        }
        if (ctor_list.len == 0) return error.ParseError;

        const ParsedSel = struct { name: []const u8, sort: Sort, spec: dt_mod.FieldSpec };
        const ParsedCtor = struct { name: []const u8, func_id: u32, sels: []ParsedSel, raw_specs: []dt_mod.FieldSpec };

        var parsed = try self.allocator.alloc(ParsedCtor, ctor_list.len);
        var p_built: usize = 0;
        defer {
            for (parsed[0..p_built]) |pc| {
                self.allocator.free(pc.sels);
                self.allocator.free(pc.raw_specs);
            }
            self.allocator.free(parsed);
        }

        var ctor_specs = try self.allocator.alloc(dt_mod.CtorSpec, ctor_list.len);
        defer self.allocator.free(ctor_specs);

        for (ctor_list, 0..) |c_sexpr, cidx| {
            const cname: []const u8, const sel_sexprs: []const SExpr = switch (c_sexpr) {
                .atom => |a| .{ a, &.{} },
                .list => |l| blk: {
                    if (l.len == 0 or l[0] != .atom) return error.ParseError;
                    break :blk .{ l[0].atom, l[1..] };
                },
                .str_lit => return error.ParseError,
            };
            const sels = try self.allocator.alloc(ParsedSel, sel_sexprs.len);
            errdefer self.allocator.free(sels);
            const raw_specs = try self.allocator.alloc(dt_mod.FieldSpec, sel_sexprs.len);
            errdefer self.allocator.free(raw_specs);

            for (sel_sexprs, 0..) |ss, sidx| {
                if (ss != .list or ss.list.len != 2 or ss.list[0] != .atom) return error.ParseError;
                const sname = ss.list[0].atom;
                const fsort = try self.parseSort(ss.list[1]);
                const sel_fid = self.smt.newFuncSymbol();
                const fspec = sortToDtFieldSpec(sel_fid, fsort);
                sels[sidx] = .{ .name = sname, .sort = fsort, .spec = fspec };
                raw_specs[sidx] = fspec;
            }

            const cfid = self.smt.newFuncSymbol();
            parsed[cidx] = .{ .name = cname, .func_id = cfid, .sels = sels, .raw_specs = raw_specs };
            ctor_specs[cidx] = .{ .func_id = cfid, .fields = raw_specs };
            p_built = cidx + 1;
        }

        try self.smt.finalizeDatatype(dt_id, ctor_specs);
        const dt_info = self.smt.datatypes.datatypeInfo(dt_id);

        // Register constructors, selectors, and `is-<Ctor>` testers in `self.funs`!
        for (parsed, 0..) |pc, cidx| {
            const c_u32: u32 = @intCast(cidx);
            const arg_sorts = try self.allocator.alloc(Sort, pc.sels.len);
            defer self.allocator.free(arg_sorts);
            for (pc.sels, 0..) |ps, i| arg_sorts[i] = ps.sort;

            try self.registerSpecialFun(
                pc.name,
                arg_sorts,
                .{ .datatype = dt_id },
                pc.func_id,
                .{ .ctor = .{ .dt_id = dt_id, .ctor_idx = c_u32 } },
                dt_info.ctors[cidx].nullary_term,
            );

            // Tester `is-<CtorName>`
            const tester_name = try std.fmt.allocPrint(self.allocator, "is-{s}", .{pc.name});
            defer self.allocator.free(tester_name);
            try self.registerSpecialFun(
                tester_name,
                &.{.{ .datatype = dt_id }},
                .bool_,
                self.smt.newFuncSymbol(),
                .{ .tester = .{ .dt_id = dt_id, .ctor_idx = c_u32 } },
                null,
            );

            // Selectors
            for (pc.sels, 0..) |ps, fidx| {
                try self.registerSpecialFun(
                    ps.name,
                    &.{.{ .datatype = dt_id }},
                    ps.sort,
                    ps.spec.selector_func_id,
                    .{ .selector = .{ .dt_id = dt_id, .ctor_idx = c_u32, .field_idx = @intCast(fidx) } },
                    null,
                );
            }
        }
    }

    fn registerSpecialFun(
        self: *SmtLibRunner,
        name: []const u8,
        arg_sorts: []const Sort,
        ret_sort: Sort,
        func_id: u32,
        role: DtRole,
        const_euf_term: ?euf_mod.TermId,
    ) Allocator.Error!void {
        if (self.funs.contains(name)) return;
        const name_copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(name_copy);
        const args_copy = try self.allocator.dupe(Sort, arg_sorts);
        errdefer self.allocator.free(args_copy);
        const idx = self.fun_list.items.len;
        try self.fun_list.append(self.allocator, .{
            .name = name_copy,
            .arg_sorts = args_copy,
            .ret_sort = ret_sort,
            .func_id = func_id,
            .dt_role = role,
            .const_euf_term = const_euf_term,
        });
        errdefer _ = self.fun_list.pop();
        try self.funs.put(self.allocator, name_copy, idx);
    }

    fn sortToDtFieldSpec(sel_fid: u32, s: Sort) dt_mod.FieldSpec {
        return switch (s) {
            .uninterpreted => |sid| .{ .selector_func_id = sel_fid, .kind = .uf, .param = sid },
            .int => .{ .selector_func_id = sel_fid, .kind = .int, .param = 0 },
            .bv => |w| .{ .selector_func_id = sel_fid, .kind = .bv, .param = w },
            .fp => |fmt| .{ .selector_func_id = sel_fid, .kind = .bv, .param = fmt.info().width },
            .bool_ => .{ .selector_func_id = sel_fid, .kind = .bool_, .param = 0 },
            .array => |asid| .{ .selector_func_id = sel_fid, .kind = .array, .param = asid },
            .datatype => |dtid| .{ .selector_func_id = sel_fid, .kind = .datatype, .param = dtid },
            .string, .reglan, .real, .rounding_mode => .{ .selector_func_id = sel_fid, .kind = .uf, .param = std.math.maxInt(u32) },
        };
    }

    fn valToDtFieldTerm(self: *SmtLibRunner, v: *const EvalVal) SmtLibError!euf_mod.TermId {
        return switch (v.*) {
            .uf => |u| u.term,
            .array => |a| try self.materializeArrayVal(a.term, a.word_arr),
            .datatype => |d| d.term,
            .string => |st| st.term,
            .bv_wide => |bw| blk: {
                const t = try self.smt.internSharedBvPropTerm(bw.width, bw.node);
                if (self.enable_bv_simplify) {
                    const sid = try self.internBvSimpLeafFromEvalVal(v);
                    try self.smt.registerSharedBvSimp(t, sid);
                }
                break :blk t;
            },
            .reglan, .real, .rounding_mode => return error.UnsupportedTerm,
            .int => |*li| try self.intToEufTerm(li),
            .bv => |bv_wrap| blk: {
                const t = try self.smt.internSharedBvTerm(bv_wrap.val);
                if (self.enable_bv_simplify) {
                    const sid = try self.internBvSimpLeafFromEvalVal(v);
                    try self.smt.registerSharedBvSimp(t, sid);
                }
                break :blk t;
            },
            .fp => |fv| blk: {
                self.has_shared_euf_fp = true;
                var fp_b = self.smt.fpBuilder();
                const lowered = try self.fp_engine.ensureNodeLowered(&fp_b, fv.node);
                const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                try self.smt.registerSharedBvTerm(et, lowered.bits);
                break :blk et;
            },
            .bool_ => |lit| blk: {
                const bc = try self.smt.ensureDtBoolConsts();
                const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                const eq_t = try self.smt.mkEufEq(et, bc.t);
                const eq_f = try self.smt.mkEufEq(et, bc.f);
                try self.smt.assertClause(&.{ sat.neg(lit), eq_t });
                try self.smt.assertClause(&.{ lit, eq_f });
                break :blk et;
            },
        };
    }

    fn dtFieldTermToVal(self: *SmtLibRunner, term: euf_mod.TermId, ret_sort: Sort) SmtLibError!EvalVal {
        return switch (ret_sort) {
            .uninterpreted => |sid| blk: {
                try self.smt.mbqi.registerUfSortTerm(sid, term);
                break :blk .{ .uf = .{ .sort_id = sid, .term = term } };
            },
            .datatype => |dt_id| blk: {
                try self.smt.registerDatatypeTerm(term, dt_id);
                break :blk .{ .datatype = .{ .sort_id = dt_id, .term = term } };
            },
            .array => |asid| blk: {
                try self.smt.registerArrayTerm(term, asid);
                break :blk .{ .array = .{ .sort_id = asid, .term = term } };
            },
            .bool_ => blk: {
                if (self.smt.dt_bool_true_term) |bt| {
                    break :blk .{ .bool_ = try self.smt.mkEufEq(term, bt) };
                }
                break :blk .{ .bool_ = try self.smt.mkEufEq(term, self.bool_true_euf) };
            },
            .int => blk: {
                const lv = self.smt.euf_to_lia_var.get(term) orelse blk2: {
                    const fresh = try self.smt.newIntVar();
                    try self.smt.registerSharedIntTerm(term, fresh);
                    break :blk2 fresh;
                };
                var li: LinearInt = .{ .euf_term = term };
                errdefer li.deinit(self.allocator);
                try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                break :blk .{ .int = li };
            },
            .bv => |w| blk: {
                if (w > 64 or self.opt_bv_word_prop) {
                    const node = if (self.smt.getSharedBvPropNode(term)) |sbp|
                        sbp.node
                    else blk2: {
                        const nid = self.smt.bv_prop.bvVar(w) catch return error.OutOfMemory;
                        try self.smt.registerSharedBvPropTerm(term, w, nid);
                        break :blk2 nid;
                    };
                    var ev: EvalVal = .{ .bv_wide = .{ .width = w, .node = node, .simp_id = self.smt.euf_to_bv_simp.get(term) } };
                    if (self.enable_bv_simplify and ev.bv_wide.simp_id == null) {
                        const sid = try self.internBvSimpLeafFromEvalVal(&ev);
                        try self.smt.registerSharedBvSimp(term, sid);
                        ev.bv_wide.simp_id = sid;
                    }
                    break :blk ev;
                }
                const bv_val = if (self.smt.getSharedBvVal(term)) |existing| existing else blk2: {
                    const fresh = try self.smt.bv.bvFresh(w);
                    try self.smt.registerSharedBvTerm(term, fresh);
                    break :blk2 fresh;
                };
                var ev: EvalVal = .{ .bv = .{ .val = bv_val, .simp_id = self.smt.euf_to_bv_simp.get(term) } };
                if (self.enable_bv_simplify and ev.bv.simp_id == null) {
                    const sid = try self.internBvSimpLeafFromEvalVal(&ev);
                    try self.smt.registerSharedBvSimp(term, sid);
                    ev.bv.simp_id = sid;
                }
                break :blk ev;
            },
            .fp => |fmt| blk: {
                self.has_shared_euf_fp = true;
                const bv_bits = if (self.smt.getSharedBvVal(term)) |existing| existing else blk2: {
                    const fresh = try self.smt.bv.bvFresh(fmt.info().width);
                    try self.smt.registerSharedBvTerm(term, fresh);
                    break :blk2 fresh;
                };
                const nid = try self.fp_engine.mkNode(fmt, .{ .bv_bits = bv_bits });
                break :blk .{ .fp = .{ .fmt = fmt, .node = nid } };
            },
            .string => blk: {
                _ = try self.smt.registerStringTerm(term);
                break :blk .{ .string = .{ .term = term } };
            },
            .reglan, .real, .rounding_mode => error.UnsupportedTerm,
        };
    }

    fn declareSort(self: *SmtLibRunner, name: []const u8) Allocator.Error!u32 {
        if (self.sorts.get(name)) |id| return id;
        const id: u32 = @intCast(self.sort_names.items.len);
        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);
        try self.sort_names.append(self.allocator, copy);
        errdefer _ = self.sort_names.pop();
        try self.sorts.put(self.allocator, copy, id);
        return id;
    }

    fn parseSort(self: *SmtLibRunner, s: SExpr) SmtLibError!Sort {
        switch (s) {
            .str_lit => return error.ParseError,
            .atom => |a| {
                if (std.mem.eql(u8, a, "Bool")) return .bool_;
                if (std.mem.eql(u8, a, "Int")) return .int;
                if (std.mem.eql(u8, a, "Real")) return .real;
                if (std.mem.eql(u8, a, "String")) return .string;
                if (std.mem.eql(u8, a, "RegLan")) return .reglan;
                if (std.mem.eql(u8, a, "FP4") or std.mem.eql(u8, a, "Float4E2M1")) return .{ .fp = .fp4_e2m1 };
                if (std.mem.eql(u8, a, "FP8") or std.mem.eql(u8, a, "Float8E4M3") or std.mem.eql(u8, a, "Float8E4M3FN")) return .{ .fp = .fp8_e4m3fn };
                if (std.mem.eql(u8, a, "Float8E5M2")) return .{ .fp = .fp8_e5m2 };
                if (std.mem.eql(u8, a, "BF16") or std.mem.eql(u8, a, "BFloat16")) return .{ .fp = .bf16 };
                if (std.mem.eql(u8, a, "Float16")) return .{ .fp = .f16 };
                if (std.mem.eql(u8, a, "Float32")) return .{ .fp = .f32 };
                if (std.mem.eql(u8, a, "Float64")) return .{ .fp = .f64 };
                if (std.mem.eql(u8, a, "RoundingMode")) return .rounding_mode;
                if (self.dt_sorts.get(a)) |dt_id| return .{ .datatype = dt_id };
                const sid = self.sorts.get(a) orelse try self.declareSort(a);
                return .{ .uninterpreted = sid };
            },
            .list => |items| {
                if (items.len == 3 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "_") and
                    items[1] == .atom and std.mem.eql(u8, items[1].atom, "BitVec") and items[2] == .atom)
                {
                    const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                    if (w == 0 or w > 128) return error.InvalidWidth;
                    return .{ .bv = w };
                }
                if (items.len == 4 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "_") and
                    items[1] == .atom and std.mem.eql(u8, items[1].atom, "FloatingPoint") and
                    items[2] == .atom and items[3] == .atom)
                {
                    const eb = std.fmt.parseInt(u32, items[2].atom, 10) catch return error.ParseError;
                    const sb = std.fmt.parseInt(u32, items[3].atom, 10) catch return error.ParseError;
                    const fmt = fp_mod.FpFormat.fromEbSb(eb, sb) orelse return error.UnsupportedTerm;
                    return .{ .fp = fmt };
                }
                if (items.len == 3 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "Array")) {
                    const idx_s = try self.parseSort(items[1]);
                    const elem_s = try self.parseSort(items[2]);
                    const spec = try self.sortPairToArraySpec(idx_s, elem_s);
                    const asid = try self.smt.internArraySort(spec);
                    return .{ .array = asid };
                }
                return error.ParseError;
            },
        }
    }

    fn declareFun(self: *SmtLibRunner, name: []const u8, arg_sorts: []const Sort, ret_sort: Sort) SmtLibError!void {
        try self.flushRetiredAssumptionGuards();
        if (self.funs.contains(name)) return;
        const name_copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(name_copy);
        const args_copy = try self.allocator.dupe(Sort, arg_sorts);
        errdefer self.allocator.free(args_copy);

        const fid = self.smt.newFuncSymbol();
        var decl: FunDecl = .{
            .name = name_copy,
            .arg_sorts = args_copy,
            .ret_sort = ret_sort,
            .func_id = fid,
        };

        if (arg_sorts.len == 0) {
            switch (ret_sort) {
                .bool_ => decl.const_bool = try self.smt.newBoolVar(),
                .int => {
                    const lv = try self.smt.newIntVar();
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.registerSharedIntTerm(et, lv);
                    decl.const_int_var = lv;
                    decl.const_euf_term = et;
                },
                .bv => |w| {
                    if (w <= 64 and !self.opt_bv_word_prop) {
                        decl.const_bv = try self.smt.bv.bvFresh(w);
                    } else {
                        const v_ord: u32 = @intCast(self.smt.bv_prop.var_nodes.items.len);
                        const nid = self.smt.bv_prop.bvVar(w) catch return error.OutOfMemory;
                        decl.const_bv_wide = .{ .width = w, .node = nid, .var_ord = v_ord };
                    }
                },
                .fp => |fmt| {
                    decl.const_fp_node = try self.fp_engine.mkVar(fmt);
                },
                .rounding_mode => {
                    decl.const_rm_id = try self.fp_engine.mkRmVar();
                },
                .uninterpreted => |sid| {
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.mbqi.registerUfSortTerm(sid, et);
                    decl.const_euf_term = et;
                },
                .real => {
                    decl.const_real_var = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                },
                .array => |asid| {
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.registerArrayTerm(et, asid);
                    decl.const_euf_term = et;
                },
                .datatype => |dt_id| {
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.registerDatatypeTerm(et, dt_id);
                    decl.const_euf_term = et;
                },
                .string => {
                    const et = try self.smt.mkEufConst(fid);
                    _ = try self.smt.registerStringTerm(et);
                    decl.const_euf_term = et;
                },
                .reglan => return error.UnsupportedCommand,
            }
        } else {
            var mbqi_ok = sortToMbqiSort(ret_sort) != null;
            for (arg_sorts) |as| if (sortToMbqiSort(as) == null) {
                mbqi_ok = false;
            };
            if (mbqi_ok) {
                const ma = try self.allocator.alloc(mbqi_mod.MbqiSort, arg_sorts.len);
                defer self.allocator.free(ma);
                for (arg_sorts, 0..) |as, i| ma[i] = sortToMbqiSort(as).?;
                try self.smt.mbqi.registerFuncSig(fid, ma, sortToMbqiSort(ret_sort).?, self.bool_true_euf);
            }
        }

        const idx = self.fun_list.items.len;
        try self.fun_list.append(self.allocator, decl);
        errdefer _ = self.fun_list.pop();
        try self.funs.put(self.allocator, name_copy, idx);
    }

    fn intToEufTerm(self: *SmtLibRunner, li: *const LinearInt) SmtLibError!euf_mod.TermId {
        if (li.euf_term) |et| return et;
        if (li.isConst()) |c| {
            return self.smt.ensureIntConstEufTerm(c);
        }
        // Purify general affine expression `E` into a fresh shared Int proxy variable `p == E`.
        const sym = self.smt.newFuncSymbol();
        const et = try self.smt.mkEufConst(sym);
        const lv = try self.smt.newIntVar();
        try self.smt.registerSharedIntTerm(et, lv);

        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
        for (li.terms.items) |t| {
            const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
            try eq_terms.append(self.allocator, .{ .var_id = t.var_id, .coeff = nc });
        }
        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, li.constant);
        try self.smt.assertLit(eq_lit);
        return et;
    }

    fn evalTerm(self: *SmtLibRunner, s: SExpr) SmtLibError!EvalVal {
        switch (s) {
            .str_lit => |bytes| return .{ .string = .{ .term = try self.smt.mkStrLiteral(bytes) } },
            .atom => |a| {
                if (std.mem.eql(u8, a, "true")) return .{ .bool_ = self.true_lit };
                if (std.mem.eql(u8, a, "false")) return .{ .bool_ = sat.neg(self.true_lit) };
                if (std.mem.eql(u8, a, "re.none")) return .{ .reglan = .{ .id = self.smt.strings.re.reNone() } };
                if (std.mem.eql(u8, a, "re.all")) return .{ .reglan = .{ .id = self.smt.strings.re.reAll() } };
                if (std.mem.eql(u8, a, "re.allchar")) return .{ .reglan = .{ .id = self.smt.strings.re.reAllChar() } };
                if (fp_mod.RoundingMode.fromSmtName(a)) |rm| {
                    return .{ .rounding_mode = .{ .id = try self.fp_engine.mkRmConst(rm) } };
                }

                // Check let-bindings (innermost first).
                var idx: usize = self.let_env.items.len;
                while (idx > 0) {
                    idx -= 1;
                    if (std.mem.eql(u8, self.let_env.items[idx].name, a)) {
                        return try self.let_env.items[idx].val.clone(self.allocator);
                    }
                }

                // Hex `#x...` / Binary `#b...` bit-vector literals (up to 128 bits!).
                if (a.len >= 3 and a[0] == '#' and (a[1] == 'x' or a[1] == 'b')) {
                    const is_hex = a[1] == 'x';
                    const digits = a[2..];
                    const width_u16: u16 = @intCast(if (is_hex) digits.len * 4 else digits.len);
                    if (width_u16 == 0 or width_u16 > 128) return error.InvalidWidth;
                    if (width_u16 <= 64 and !self.opt_bv_word_prop) {
                        const val = std.fmt.parseInt(u64, digits, if (is_hex) 16 else 2) catch return error.ParseError;
                        return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvConst(@intCast(width_u16), val) } };
                    } else {
                        const val = std.fmt.parseInt(u128, digits, if (is_hex) 16 else 2) catch return error.ParseError;
                        const w8: u8 = @intCast(width_u16);
                        const nid = self.smt.bv_prop.bvConst(val, w8) catch return error.OutOfMemory;
                        return .{ .bv_wide = .{ .width = w8, .node = nid } };
                    }
                }

                // Decimal or scientific-notation real numeral (`3.14`, `0.5`, `1.0e-400`, `1e-17`) or integer numeral.
                if (a.len > 0 and a[0] >= '0' and a[0] <= '9') {
                    if (std.mem.indexOfAny(u8, a, ".eE") != null) {
                        var rc = rat_simplex.BigRat.parseDecimal(self.allocator, a) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.InvalidNumber => return error.ParseError,
                        };
                        errdefer rc.deinit();
                        const fval = rc.toF64Approx();
                        const lr: LinearReal = .{
                            .constant = fval,
                            .rat_const = rc,
                            .has_exact_rat = true,
                        };
                        if (!(try lr.matchesF64Exact(self.allocator))) {
                            self.had_inexact_real_split = true;
                        }
                        return .{ .real = lr };
                    }
                    const num = std.fmt.parseInt(i128, a, 10) catch return error.ParseError;
                    return .{ .int = .{ .constant = num } };
                }

                // 0-arity `define-fun` macro!
                if (self.defined_funs.get(a)) |df_idx| {
                    return self.evalDefinedFun(df_idx, &.{});
                }

                // Named assertion label (`(! phi :named sym)`) referenced in `(check-sat-assuming ...)`!
                if (self.findNamedAssertionLit(a)) |nlit| {
                    return .{ .bool_ = nlit };
                }

                // Declared 0-arity constant (or signed decimal/scientific real literal such as `-2.5e350`, `-1e-17`).
                const fidx = self.funs.get(a) orelse {
                    if (a.len >= 3 and (a[0] == '-' or a[0] == '+') and
                        ((a[1] >= '0' and a[1] <= '9') or a[1] == '.') and
                        std.mem.indexOfAny(u8, a[1..], ".eE") != null)
                    {
                        var rc = rat_simplex.BigRat.parseDecimal(self.allocator, a) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.InvalidNumber => return error.UnknownSymbol,
                        };
                        errdefer rc.deinit();
                        const fval = rc.toF64Approx();
                        const lr: LinearReal = .{
                            .constant = fval,
                            .rat_const = rc,
                            .has_exact_rat = true,
                        };
                        if (!(try lr.matchesF64Exact(self.allocator))) {
                            self.had_inexact_real_split = true;
                        }
                        return .{ .real = lr };
                    }
                    return error.UnknownSymbol;
                };
                const decl = self.fun_list.items[fidx];
                if (decl.arg_sorts.len != 0) return error.ArityMismatch;
                return switch (decl.ret_sort) {
                    .bool_ => .{ .bool_ = decl.const_bool.? },
                    .int => blk: {
                        var li: LinearInt = .{ .euf_term = decl.const_euf_term };
                        errdefer li.deinit(self.allocator);
                        try li.terms.append(self.allocator, .{ .var_id = decl.const_int_var.?, .coeff = 1 });
                        break :blk .{ .int = li };
                    },
                    .real => blk: {
                        const rv = decl.const_real_var orelse return error.UnknownSymbol;
                        var lr: LinearReal = .{};
                        errdefer lr.deinit(self.allocator);
                        try lr.appendUnitVar(self.allocator, rv);
                        break :blk .{ .real = lr };
                    },
                    .bv => if (decl.const_bv) |cbv|
                        .{ .bv = .{ .val = cbv } }
                    else
                        .{ .bv_wide = .{ .width = decl.const_bv_wide.?.width, .node = decl.const_bv_wide.?.node } },
                    .fp => |fmt| .{ .fp = .{ .fmt = fmt, .node = decl.const_fp_node.? } },
                    .rounding_mode => .{ .rounding_mode = .{ .id = decl.const_rm_id.? } },
                    .uninterpreted => |sid| .{ .uf = .{ .sort_id = sid, .term = decl.const_euf_term.? } },
                    .array => |asid| .{ .array = .{ .sort_id = asid, .term = decl.const_euf_term.? } },
                    .datatype => |dt_id| .{ .datatype = .{ .sort_id = dt_id, .term = decl.const_euf_term.? } },
                    .string => .{ .string = .{ .term = decl.const_euf_term.? } },
                    .reglan => error.UnsupportedTerm,
                };
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;

                // Indexed constants `(_ bv<val> <w>)` or `(_ +zero/+oo/-zero/-oo/NaN eb sb)`.
                if (items[0] == .atom and std.mem.eql(u8, items[0].atom, "_")) {
                    if (items.len == 3 and items[1] == .atom and items[2] == .atom and
                        std.mem.startsWith(u8, items[1].atom, "bv"))
                    {
                        const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                        if (w == 0 or w > 128) return error.InvalidWidth;
                        if (w <= 64 and !self.opt_bv_word_prop) {
                            const val = std.fmt.parseInt(u64, items[1].atom[2..], 10) catch return error.ParseError;
                            return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvConst(w, val) } };
                        } else {
                            const val = std.fmt.parseInt(u128, items[1].atom[2..], 10) catch return error.ParseError;
                            const nid = self.smt.bv_prop.bvConst(val, w) catch return error.OutOfMemory;
                            return .{ .bv_wide = .{ .width = w, .node = nid } };
                        }
                    }
                    if (items.len == 4 and items[1] == .atom and items[2] == .atom and items[3] == .atom) {
                        const tag = items[1].atom;
                        const eb = std.fmt.parseInt(u32, items[2].atom, 10) catch return error.ParseError;
                        const sb = std.fmt.parseInt(u32, items[3].atom, 10) catch return error.ParseError;
                        const fmt = fp_mod.FpFormat.fromEbSb(eb, sb) orelse return error.UnsupportedTerm;
                        const fi = fmt.info();
                        const raw: u64 = if (std.mem.eql(u8, tag, "+zero"))
                            fi.pos_zero
                        else if (std.mem.eql(u8, tag, "-zero"))
                            fi.neg_zero
                        else if (std.mem.eql(u8, tag, "+oo"))
                            (if (fi.has_inf) fi.pos_inf else fi.canonical_qnan)
                        else if (std.mem.eql(u8, tag, "-oo"))
                            (if (fi.has_inf) fi.neg_inf else fi.canonical_qnan)
                        else if (std.mem.eql(u8, tag, "NaN"))
                            fi.canonical_qnan
                        else
                            return error.UnsupportedTerm;
                        return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                    }
                    return error.UnsupportedTerm;
                }

                if (items[0] == .list) {
                    return self.evalIndexedOp(items[0].list, items[1..]);
                }

                const op = items[0].atom;
                const args = items[1..];

                // `forall` and `exists` quantifiers (E-matching + Skolemization)
                if (std.mem.eql(u8, op, "forall")) {
                    return self.evalForall(args);
                }
                if (std.mem.eql(u8, op, "exists")) {
                    return self.evalExists(args);
                }
                // Annotated term `(! term :named sym ...)` at ground level
                if (std.mem.eql(u8, op, "!")) {
                    if (args.len < 1) return error.ParseError;
                    var inner = try self.evalTerm(args[0]);
                    errdefer inner.deinit(self.allocator);
                    var k: usize = 1;
                    while (k + 1 < args.len) : (k += 2) {
                        if (args[k] == .atom and std.mem.eql(u8, args[k].atom, ":named") and args[k + 1] == .atom and inner == .bool_) {
                            const sel = try self.smt.newBoolVar();
                            self.smt.sat.freezeVar(sat.varOf(sel));
                            try self.smt.assertClause(&.{ sat.neg(sel), inner.bool_ });
                            try self.smt.assertClause(&.{ sel, sat.neg(inner.bool_) });
                            const ncopy = try self.allocator.dupe(u8, args[k + 1].atom);
                            errdefer self.allocator.free(ncopy);
                            try self.named_assertions.append(self.allocator, .{
                                .name = ncopy,
                                .lit = sel,
                                .scope_depth = self.smt.sat.scope_lits.items.len,
                                .tracked_in_core = false,
                            });
                            inner.bool_ = sel;
                        }
                    }
                    return inner;
                }

                // Built-in Theory of Arrays (`select` and `store`) when not shadowed by user `declare-fun`.
                if (std.mem.eql(u8, op, "select") and !self.funs.contains("select")) {
                    return self.evalArraySelect(args);
                }
                if (std.mem.eql(u8, op, "store") and !self.funs.contains("store")) {
                    return self.evalArrayStore(args);
                }

                // `let` bindings
                if (std.mem.eql(u8, op, "let")) {
                    if (args.len != 2 or args[0] != .list) return error.ParseError;
                    const mark = self.let_env.items.len;
                    const bg_mark = self.nra_branch_guards.items.len;
                    defer {
                        self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                        while (self.let_env.items.len > mark) {
                            var popped = self.let_env.pop().?;
                            popped.val.deinit(self.allocator);
                        }
                    }
                    // Evaluate all RHS in outer env first (SMT-LIB2 parallel let!).
                    var evaled: std.ArrayList(struct { name: []const u8, val: EvalVal }) = .empty;
                    defer {
                        for (evaled.items) |*e| e.val.deinit(self.allocator);
                        evaled.deinit(self.allocator);
                    }
                    var let_def: ?sat.Lit = null;
                    for (args[0].list) |binding| {
                        if (binding != .list or binding.list.len != 2 or binding.list[0] != .atom) return error.ParseError;
                        var bv = try self.evalTerm(binding.list[1]);
                        errdefer bv.deinit(self.allocator);
                        let_def = try self.combineDefLits(let_def, bv.defLit());
                        try evaled.append(self.allocator, .{ .name = binding.list[0].atom, .val = bv });
                    }
                    while (evaled.items.len > 0) {
                        var b = evaled.orderedRemove(0);
                        errdefer b.val.deinit(self.allocator);
                        try self.let_env.append(self.allocator, .{ .name = b.name, .val = b.val });
                    }
                    if (let_def) |ld| {
                        try self.pushUniqueBranchGuard(ld);
                    }
                    var out = try self.evalTerm(args[1]);
                    errdefer out.deinit(self.allocator);
                    self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                    try self.attachDefLit(&out, let_def);
                    return out;
                }

                // Boolean connectives
                if (std.mem.eql(u8, op, "not")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var a = try self.evalTerm(args[0]);
                    defer a.deinit(self.allocator);
                    if (a != .bool_) return error.TypeMismatch;
                    return .{ .bool_ = sat.neg(a.bool_) };
                }
                if (std.mem.eql(u8, op, "and")) {
                    if (args.len == 0) return .{ .bool_ = self.true_lit };
                    var acc = try self.evalBool(args[0]);
                    for (args[1..]) |arg| acc = try self.smt.mkAnd(acc, try self.evalBool(arg));
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "or")) {
                    if (args.len == 0) return .{ .bool_ = sat.neg(self.true_lit) };
                    var acc = try self.evalBool(args[0]);
                    for (args[1..]) |arg| acc = try self.smt.mkOr(acc, try self.evalBool(arg));
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "=>")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var lits: std.ArrayList(sat.Lit) = .empty;
                    defer lits.deinit(self.allocator);
                    for (args) |a| try lits.append(self.allocator, try self.evalBool(a));
                    var acc = lits.items[lits.items.len - 1];
                    var i: usize = lits.items.len - 1;
                    while (i > 0) {
                        i -= 1;
                        acc = try self.smt.mkOr(sat.neg(lits.items[i]), acc);
                    }
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "xor")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.evalBool(args[0]);
                    for (args[1..]) |arg| acc = try self.smt.mkXor(acc, try self.evalBool(arg));
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "ite")) {
                    if (args.len != 3) return error.ArityMismatch;
                    const cond = try self.evalBool(args[0]);
                    const bg_mark = self.nra_branch_guards.items.len;
                    defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                    try self.nra_branch_guards.append(self.allocator, cond);
                    var t = try self.evalTerm(args[1]);
                    defer t.deinit(self.allocator);
                    self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                    try self.nra_branch_guards.append(self.allocator, sat.neg(cond));
                    var e = try self.evalTerm(args[2]);
                    defer e.deinit(self.allocator);
                    self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                    if (t == .real and e == .int) {
                        const er = try self.intToReal(&e.int);
                        e.deinit(self.allocator);
                        e = .{ .real = er };
                    } else if (t == .int and e == .real) {
                        const tr = try self.intToReal(&t.int);
                        t.deinit(self.allocator);
                        t = .{ .real = tr };
                    }
                    if (!t.sortOf().eql(e.sortOf())) return error.TypeMismatch;
                    const t_def = t.defLit();
                    const e_def = e.defLit();
                    const ite_def: ?sat.Lit = if (t_def == null and e_def == null)
                        null
                    else
                        try self.smt.mkBoolIte(cond, t_def orelse self.true_lit, e_def orelse self.true_lit);
                    return switch (t) {
                        .bool_ => .{ .bool_ = try self.smt.mkBoolIte(cond, t.bool_, e.bool_) },
                        .bv => blk: {
                            // Bridge SAT literal cond into AIG? Better: create fresh BV var `res` constrained by SAT!
                            const res = try self.smt.bv.bvFresh(t.bv.val.width);
                            const eq_t = try self.smt.blastBvPred(try self.smt.bv.bvEq(res, t.bv.val));
                            const eq_e = try self.smt.blastBvPred(try self.smt.bv.bvEq(res, e.bv.val));
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .bv = .{ .val = res, .def_lit = ite_def } };
                        },
                        .int => blk: {
                            const lv = try self.smt.newIntVar();
                            const t_const = t.int.isConst();
                            const e_const = e.int.isConst();
                            var dt = try t.int.clone(self.allocator);
                            defer dt.deinit(self.allocator);
                            try dt.terms.append(self.allocator, .{ .var_id = lv, .coeff = -1 });
                            const eq_t = try self.smt.mkLiaEq(dt.terms.items, expr.checkedSub(0, dt.constant) orelse return error.Overflow);
                            var de = try e.int.clone(self.allocator);
                            defer de.deinit(self.allocator);
                            try de.terms.append(self.allocator, .{ .var_id = lv, .coeff = -1 });
                            const eq_e = try self.smt.mkLiaEq(de.terms.items, expr.checkedSub(0, de.constant) orelse return error.Overflow);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            if (t_const) |kt| {
                                if (e_const) |ke| {
                                    const lo_k = @min(kt, ke);
                                    const hi_k = @max(kt, ke);
                                    try self.smt.assertLit(try self.smt.mkLiaGe(&.{.{ .var_id = lv, .coeff = 1 }}, lo_k));
                                    try self.smt.assertLit(try self.smt.mkLiaLe(&.{.{ .var_id = lv, .coeff = 1 }}, hi_k));
                                    try self.smt.registerIteIntDef(lv, cond, kt, ke);
                                }
                            }
                            var li: LinearInt = .{ .def_lit = ite_def };
                            errdefer li.deinit(self.allocator);
                            try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                            break :blk .{ .int = li };
                        },
                        .uf => |tu| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            const eq_t = try self.smt.mkEufEq(res_t, tu.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.uf.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .uf = .{ .sort_id = tu.sort_id, .term = res_t, .def_lit = ite_def } };
                        },
                        .array => |ta| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            try self.smt.registerArrayTerm(res_t, ta.sort_id);
                            const t_term = try self.materializeArrayVal(ta.term, ta.word_arr);
                            const e_term = try self.materializeArrayVal(e.array.term, e.array.word_arr);
                            const eq_t = try self.smt.mkEufEq(res_t, t_term);
                            const eq_e = try self.smt.mkEufEq(res_t, e_term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .array = .{ .sort_id = ta.sort_id, .term = res_t, .def_lit = ite_def } };
                        },
                        .datatype => |td| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            try self.smt.registerDatatypeTerm(res_t, td.sort_id);
                            const eq_t = try self.smt.mkEufEq(res_t, td.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.datatype.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .datatype = .{ .sort_id = td.sort_id, .term = res_t, .def_lit = ite_def } };
                        },
                        .string => |ts| blk: {
                            const res_t = try self.smt.newStrVar();
                            const eq_t = try self.smt.mkEufEq(res_t, ts.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.string.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .string = .{ .term = res_t, .def_lit = ite_def } };
                        },
                        .real => blk: {
                            const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                            const false_lit = sat.neg(self.true_lit);
                            if (t.real.def_lit != false_lit) {
                                try self.pushUniqueBranchGuard(cond);
                                if (t.real.def_lit) |td| try self.pushUniqueBranchGuard(td);
                                const eq_t = try self.mkRawNraEqVar(&t.real, rv);
                                self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                                if (t.real.def_lit) |td| {
                                    try self.smt.assertClause(&.{ sat.neg(cond), sat.neg(td), eq_t });
                                } else {
                                    try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                                }
                            }
                            if (e.real.def_lit != false_lit) {
                                try self.pushUniqueBranchGuard(sat.neg(cond));
                                if (e.real.def_lit) |ed| try self.pushUniqueBranchGuard(ed);
                                const eq_e = try self.mkRawNraEqVar(&e.real, rv);
                                self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                                if (e.real.def_lit) |ed| {
                                    try self.smt.assertClause(&.{ cond, sat.neg(ed), eq_e });
                                } else {
                                    try self.smt.assertClause(&.{ cond, eq_e });
                                }
                            }
                            var lr: LinearReal = .{ .def_lit = ite_def };
                            errdefer lr.deinit(self.allocator);
                            try lr.appendUnitVar(self.allocator, rv);
                            break :blk .{ .real = lr };
                        },
                        .bv_wide => |tw| blk: {
                            const ew = try self.toWideBv(&e);
                            const res_n = self.smt.bv_prop.bvVar(tw.width) catch return error.OutOfMemory;
                            const eq_t = try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(res_n, tw.node) catch return error.OutOfMemory);
                            const eq_e = try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(res_n, ew.node) catch return error.OutOfMemory);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .bv_wide = .{ .width = tw.width, .node = res_n, .def_lit = ite_def } };
                        },
                        .fp => |tf| blk: {
                            const res_n = try self.fp_engine.mkVar(tf.fmt);
                            const eq_t = try self.mkFpAtomLit(.smt_eq, res_n, tf.node);
                            const eq_e = try self.mkFpAtomLit(.smt_eq, res_n, e.fp.node);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .fp = .{ .fmt = tf.fmt, .node = res_n, .def_lit = ite_def } };
                        },
                        .reglan, .rounding_mode => return error.UnsupportedTerm,
                    };
                }

                if (std.mem.eql(u8, op, "divisible")) {
                    if (args.len != 2 or args[0] != .atom) return error.ParseError;
                    const d_val = std.fmt.parseInt(i128, args[0].atom, 10) catch return error.ParseError;
                    if (d_val <= 0) return error.ParseError;
                    var iv = try self.evalInt(args[1]);
                    defer iv.deinit(self.allocator);
                    const raw_lit = try self.mkLiaDivisibleLit(&iv, d_val);
                    return .{ .bool_ = (try self.combineDefLits(iv.def_lit, raw_lit)).? };
                }
                if (std.mem.eql(u8, op, "div") or std.mem.eql(u8, op, "mod")) {
                    if (args.len != 2) return error.ArityMismatch;
                    var lhs = try self.evalInt(args[0]);
                    defer lhs.deinit(self.allocator);
                    var rhs_i = try self.evalInt(args[1]);
                    defer rhs_i.deinit(self.allocator);
                    const comb_def = try self.combineDefLits(lhs.def_lit, rhs_i.def_lit);
                    const raw_d = rhs_i.isConst() orelse return error.NonLinearInt;
                    if (raw_d == 0) return error.UnsupportedTerm;
                    const abs_d: i128 = if (raw_d < 0) -raw_d else raw_d;
                    const sign_d: i128 = if (raw_d < 0) -1 else 1;
                    if (lhs.isConst()) |lc| {
                        const q_c = sign_d * @divFloor(lc, abs_d);
                        const r_c = @mod(lc, abs_d);
                        return .{ .int = .{ .constant = if (std.mem.eql(u8, op, "div")) q_c else r_c, .def_lit = comb_def } };
                    }
                    self.smt.backtrackToRoot();
                    const saved_scopes = self.smt.sat.scope_lits.items.len;
                    self.smt.sat.scope_lits.items.len = 0;
                    defer self.smt.sat.scope_lits.items.len = saved_scopes;

                    const q_lv = try self.smt.newIntVar();
                    const r_lv = try self.smt.newIntVar();
                    const neg_d = expr.checkedSub(0, raw_d) orelse return error.Overflow;
                    const eq_rhs = expr.checkedSub(0, lhs.constant) orelse return error.Overflow;
                    var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
                    defer eq_terms.deinit(self.allocator);
                    try eq_terms.appendSlice(self.allocator, lhs.terms.items);
                    try eq_terms.append(self.allocator, .{ .var_id = q_lv, .coeff = neg_d });
                    try eq_terms.append(self.allocator, .{ .var_id = r_lv, .coeff = -1 });
                    try self.smt.assertLit(try self.smt.mkLiaEq(eq_terms.items, eq_rhs));
                    try self.smt.assertLit(try self.smt.mkLiaGe(&.{.{ .var_id = r_lv, .coeff = 1 }}, 0));
                    try self.smt.assertLit(try self.smt.mkLiaLe(&.{.{ .var_id = r_lv, .coeff = 1 }}, abs_d - 1));

                    var out_li: LinearInt = .{ .def_lit = comb_def };
                    errdefer out_li.deinit(self.allocator);
                    try out_li.terms.append(self.allocator, .{ .var_id = if (std.mem.eql(u8, op, "div")) q_lv else r_lv, .coeff = 1 });
                    return .{ .int = out_li };
                }

                // Polymorphic `=` and `distinct` (with v1.9.0 word-level BV structural pre-simplification!)
                if (std.mem.eql(u8, op, "=")) {
                    if (args.len < 2) return error.ArityMismatch;
                    if (self.enable_bv_simplify and args.len == 2 and self.isProvablyBvSExpr(args[0]) and self.isProvablyBvSExpr(args[1])) {
                        return .{ .bool_ = try self.evalSimplifiedBvEq(args[0], args[1], false) };
                    }
                    var vals = try self.allocator.alloc(EvalVal, args.len);
                    var built: usize = 0;
                    defer {
                        for (vals[0..built]) |*v| v.deinit(self.allocator);
                        self.allocator.free(vals);
                    }
                    for (args, 0..) |a, idx| {
                        vals[idx] = try self.evalTerm(a);
                        built = idx + 1;
                    }
                    var acc = try self.evalEqPair(&vals[0], &vals[1]);
                    for (1..args.len - 1) |idx| {
                        acc = try self.smt.mkAnd(acc, try self.evalEqPair(&vals[idx], &vals[idx + 1]));
                    }
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "distinct")) {
                    if (args.len < 2) return error.ArityMismatch;
                    if (self.enable_bv_simplify and args.len == 2 and self.isProvablyBvSExpr(args[0]) and self.isProvablyBvSExpr(args[1])) {
                        return .{ .bool_ = try self.evalSimplifiedBvEq(args[0], args[1], true) };
                    }
                    var vals = try self.allocator.alloc(EvalVal, args.len);
                    var built: usize = 0;
                    defer {
                        for (vals[0..built]) |*v| v.deinit(self.allocator);
                        self.allocator.free(vals);
                    }
                    for (args, 0..) |a, idx| {
                        vals[idx] = try self.evalTerm(a);
                        built = idx + 1;
                    }
                    var acc: ?sat.Lit = null;
                    for (0..vals.len) |i| {
                        for (i + 1..vals.len) |j| {
                            const neq = sat.neg(try self.evalEqPair(&vals[i], &vals[j]));
                            acc = if (acc) |prev| try self.smt.mkAnd(prev, neq) else neq;
                        }
                    }
                    return .{ .bool_ = acc.? };
                }

                if (std.mem.eql(u8, op, "to_real")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var iv = try self.evalInt(args[0]);
                    defer iv.deinit(self.allocator);
                    return .{ .real = try self.intToReal(&iv) };
                }
                if (std.mem.eql(u8, op, "to_int")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var rv_arg = try self.evalAsReal(args[0]);
                    defer rv_arg.deinit(self.allocator);
                    // SMT-LIB2 `to_int(r) = floor(r)`: fresh Int `k` with `to_real(k) <= r < to_real(k) + 1`!
                    const lv = try self.smt.newIntVar();
                    const rv_k = try self.getOrCreateRealForInt(lv);
                    var k_lr: LinearReal = .{};
                    defer k_lr.deinit(self.allocator);
                    try k_lr.appendUnitVar(self.allocator, rv_k);
                    var kp1_lr = try k_lr.clone(self.allocator);
                    defer kp1_lr.deinit(self.allocator);
                    kp1_lr.constant = 1.0;
                    kp1_lr.rat_const.deinit();
                    kp1_lr.rat_const = rat_simplex.BigRat.one;

                    const false_lit = sat.neg(self.true_lit);
                    if (rv_arg.def_lit != false_lit) {
                        const bg_mark = self.nra_branch_guards.items.len;
                        defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                        if (rv_arg.def_lit) |dl| try self.pushUniqueBranchGuard(dl);
                        const c_le = try self.mkRawRealCmp("<=", &k_lr, &rv_arg);
                        const c_lt = try self.mkRawRealCmp("<", &rv_arg, &kp1_lr);
                        try self.assertGuardedByActiveBranches(c_le);
                        try self.assertGuardedByActiveBranches(c_lt);
                    }
                    var out_i: LinearInt = .{ .def_lit = rv_arg.def_lit };
                    errdefer out_i.deinit(self.allocator);
                    try out_i.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                    return .{ .int = out_i };
                }
                if (std.mem.eql(u8, op, "is_int")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var rv_arg = try self.evalAsReal(args[0]);
                    defer rv_arg.deinit(self.allocator);
                    // SMT-LIB2 `is_int(r) <=> (to_real(floor(r)) == r)` where `k <= r < k + 1`!
                    const lv = try self.smt.newIntVar();
                    const rv_k = try self.getOrCreateRealForInt(lv);
                    var k_lr: LinearReal = .{};
                    defer k_lr.deinit(self.allocator);
                    try k_lr.appendUnitVar(self.allocator, rv_k);
                    var kp1_lr = try k_lr.clone(self.allocator);
                    defer kp1_lr.deinit(self.allocator);
                    kp1_lr.constant = 1.0;
                    kp1_lr.rat_const.deinit();
                    kp1_lr.rat_const = rat_simplex.BigRat.one;

                    const false_lit = sat.neg(self.true_lit);
                    if (rv_arg.def_lit == false_lit) return .{ .bool_ = false_lit };
                    const bg_mark = self.nra_branch_guards.items.len;
                    defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                    if (rv_arg.def_lit) |dl| try self.pushUniqueBranchGuard(dl);
                    const c_le = try self.mkRawRealCmp("<=", &k_lr, &rv_arg);
                    const c_lt = try self.mkRawRealCmp("<", &rv_arg, &kp1_lr);
                    try self.assertGuardedByActiveBranches(c_le);
                    try self.assertGuardedByActiveBranches(c_lt);
                    return .{ .bool_ = try self.evalRealEq(&k_lr, &rv_arg) };
                }
                if (std.mem.eql(u8, op, "/")) {
                    if (args.len != 2) return error.ArityMismatch;
                    var num = try self.evalAsReal(args[0]);
                    defer num.deinit(self.allocator);
                    var den = try self.evalAsReal(args[1]);
                    defer den.deinit(self.allocator);
                    const base_def = try self.combineDefLits(num.def_lit, den.def_lit);
                    const den_const_rat = den.isConstRat();
                    const den_const_f64 = den.isConst();
                    const den_is_exact_zero = if (den_const_rat) |dr| dr.isZero() else (den_const_f64 != null and den_const_f64.? == 0.0);
                    if (den_is_exact_zero) {
                        // `num / 0.0` is partial/undefined; record as `DivVarDef` (`den == 0`) with `def_lit = false`!
                        const qv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                        const nt_copy: []nia_mod.NraSolver.Term = if (num.terms.items.len > 0) try self.allocator.dupe(nia_mod.NraSolver.Term, num.terms.items) else &.{};
                        var nt_owned = true;
                        errdefer if (nt_owned and nt_copy.len > 0) self.allocator.free(nt_copy);
                        var nrt_copy: []rat_simplex.Term = &.{};
                        var nrt_built: usize = 0;
                        errdefer if (nt_owned) {
                            for (nrt_copy[0..nrt_built]) |*t| t.deinit();
                            if (nrt_copy.len > 0) self.allocator.free(nrt_copy);
                        };
                        var nrc_copy = rat_simplex.BigRat.zero;
                        errdefer if (nt_owned) nrc_copy.deinit();
                        if (num.has_exact_rat) {
                            if (num.rat_terms.items.len > 0) {
                                nrt_copy = try self.allocator.alloc(rat_simplex.Term, num.rat_terms.items.len);
                                for (num.rat_terms.items, 0..) |*t, i| {
                                    nrt_copy[i] = try t.clone(self.allocator);
                                    nrt_built = i + 1;
                                }
                            }
                            nrc_copy = try num.rat_const.clone(self.allocator);
                        }
                        try self.div_defs.append(self.allocator, .{
                            .out_var = qv,
                            .eq_iq_idx = std.math.maxInt(usize),
                            .prod_var = std.math.maxInt(u32),
                            .num_terms = nt_copy,
                            .num_const = num.constant,
                            .den_terms = &.{},
                            .den_const = 0.0,
                            .num_rat_terms = nrt_copy,
                            .num_rat_const = nrc_copy,
                            .den_rat_terms = &.{},
                            .den_rat_const = rat_simplex.BigRat.zero,
                            .has_exact_rat = num.has_exact_rat,
                        });
                        nt_owned = false;
                        var out_z: LinearReal = .{ .def_lit = sat.neg(self.true_lit) };
                        errdefer out_z.deinit(self.allocator);
                        try out_z.appendUnitVar(self.allocator, qv);
                        return .{ .real = out_z };
                    }
                    if (num.isConstRat()) |nr| {
                        if (den_const_rat) |dr| {
                            const q = try rat_simplex.BigRat.div(self.allocator, nr, dr);
                            var out: LinearReal = .{
                                .constant = q.toF64Approx(),
                                .rat_const = q,
                                .has_exact_rat = true,
                                .def_lit = base_def,
                            };
                            errdefer out.deinit(self.allocator);
                            if (!(try out.matchesF64Exact(self.allocator))) {
                                self.had_inexact_real_split = true;
                            }
                            return .{ .real = out };
                        }
                    }
                    if (den_const_f64) |dc| {
                        if (dc != 0.0) {
                            const inv = 1.0 / dc;
                            const inv_exact = LinearReal.isExactF64Mul(dc, inv) and (dc * inv == 1.0);
                            const empty_lr: LinearReal = .{};
                            if (den_const_rat != null and num.has_exact_rat) {
                                if (inv_exact and empty_lr.canAddScaledExact(&num, inv)) {
                                    var out: LinearReal = .{ .def_lit = base_def };
                                    errdefer out.deinit(self.allocator);
                                    var inv_r = try den_const_rat.?.inv(self.allocator);
                                    defer inv_r.deinit();
                                    try out.addScaledWithRat(self.allocator, &num, inv, &inv_r);
                                    if (!(try out.matchesF64Exact(self.allocator))) {
                                        self.had_inexact_real_split = true;
                                    }
                                    return .{ .real = out };
                                }
                            } else if (inv_exact and empty_lr.canAddScaledExact(&num, inv) and
                                (try den.matchesF64Exact(self.allocator)) and
                                (try num.matchesF64Exact(self.allocator)))
                            {
                                var out: LinearReal = .{ .def_lit = base_def };
                                errdefer out.deinit(self.allocator);
                                try out.addScaled(self.allocator, &num, inv);
                                return .{ .real = out };
                            }
                        }
                    }
                    // General symbolic division `q = num / den` <=> `q * den == num` with definedness `den != 0`!
                    const dv = try self.realToVar(&den);
                    const qv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                    const pv = try self.internNraProd(qv, dv);
                    const iq_mark = self.nra_solver.ineqs.items.len;
                    var diff = try num.clone(self.allocator);
                    defer diff.deinit(self.allocator);
                    try diff.appendVar(self.allocator, pv, -1.0, &rat_simplex.BigRat.neg_one);
                    try self.nra_solver.addEq(diff.terms.items, -diff.constant);
                    try self.recordExactLinearEq(qv, pv, &diff);
                    const nt_copy: []nia_mod.NraSolver.Term = if (num.terms.items.len > 0) try self.allocator.dupe(nia_mod.NraSolver.Term, num.terms.items) else &.{};
                    var div_owned = true;
                    errdefer if (div_owned and nt_copy.len > 0) self.allocator.free(nt_copy);
                    const dt_copy: []nia_mod.NraSolver.Term = if (den.terms.items.len > 0) try self.allocator.dupe(nia_mod.NraSolver.Term, den.terms.items) else &.{};
                    errdefer if (div_owned and dt_copy.len > 0) self.allocator.free(dt_copy);
                    const div_exact = num.has_exact_rat and den.has_exact_rat;
                    var nrt_copy: []rat_simplex.Term = &.{};
                    var nrt_built: usize = 0;
                    errdefer if (div_owned) {
                        for (nrt_copy[0..nrt_built]) |*t| t.deinit();
                        if (nrt_copy.len > 0) self.allocator.free(nrt_copy);
                    };
                    var nrc_copy = rat_simplex.BigRat.zero;
                    errdefer if (div_owned) nrc_copy.deinit();
                    var drt_copy: []rat_simplex.Term = &.{};
                    var drt_built: usize = 0;
                    errdefer if (div_owned) {
                        for (drt_copy[0..drt_built]) |*t| t.deinit();
                        if (drt_copy.len > 0) self.allocator.free(drt_copy);
                    };
                    var drc_copy = rat_simplex.BigRat.zero;
                    errdefer if (div_owned) drc_copy.deinit();
                    if (div_exact) {
                        if (num.rat_terms.items.len > 0) {
                            nrt_copy = try self.allocator.alloc(rat_simplex.Term, num.rat_terms.items.len);
                            for (num.rat_terms.items, 0..) |*t, i| {
                                nrt_copy[i] = try t.clone(self.allocator);
                                nrt_built = i + 1;
                            }
                        }
                        nrc_copy = try num.rat_const.clone(self.allocator);
                        if (den.rat_terms.items.len > 0) {
                            drt_copy = try self.allocator.alloc(rat_simplex.Term, den.rat_terms.items.len);
                            for (den.rat_terms.items, 0..) |*t, i| {
                                drt_copy[i] = try t.clone(self.allocator);
                                drt_built = i + 1;
                            }
                        }
                        drc_copy = try den.rat_const.clone(self.allocator);
                    }
                    try self.div_defs.append(self.allocator, .{
                        .out_var = qv,
                        .eq_iq_idx = iq_mark,
                        .prod_var = pv,
                        .num_terms = nt_copy,
                        .num_const = num.constant,
                        .den_terms = dt_copy,
                        .den_const = den.constant,
                        .num_rat_terms = nrt_copy,
                        .num_rat_const = nrc_copy,
                        .den_rat_terms = drt_copy,
                        .den_rat_const = drc_copy,
                        .has_exact_rat = div_exact,
                    });
                    div_owned = false;
                    const false_lit = sat.neg(self.true_lit);
                    const out_def: ?sat.Lit = if (base_def == false_lit)
                        false_lit
                    else if (den_const_rat != null or den_const_f64 != null)
                        base_def
                    else blk: {
                        const bg_mark = self.nra_branch_guards.items.len;
                        defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                        if (den.def_lit) |ddl| try self.pushUniqueBranchGuard(ddl);
                        var zero_lr: LinearReal = .{};
                        const le0 = try self.mkRawRealCmp("<=", &den, &zero_lr);
                        const ge0 = try self.mkRawRealCmp(">=", &den, &zero_lr);
                        const eq0 = try self.smt.mkAnd(le0, ge0);
                        break :blk try self.combineDefLits(base_def, sat.neg(eq0));
                    };
                    var out_q: LinearReal = .{ .def_lit = out_def };
                    errdefer out_q.deinit(self.allocator);
                    try out_q.appendUnitVar(self.allocator, qv);
                    return .{ .real = out_q };
                }

                // `abs` on Int (`ite(x >= 0, x, -x)`) or Real (`TransUnaryOp.abs` / piecewise linear):
                if (std.mem.eql(u8, op, "abs") and !self.funs.contains("abs")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var av = try self.evalTerm(args[0]);
                    defer av.deinit(self.allocator);
                    if (av == .int) {
                        if (av.int.isConst()) |cv| {
                            var out_c: LinearInt = .{ .constant = if (cv >= 0) cv else (expr.checkedSub(0, cv) orelse return error.Overflow), .def_lit = av.int.def_lit };
                            errdefer out_c.deinit(self.allocator);
                            return .{ .int = out_c };
                        }
                        const lv = try self.smt.newIntVar();
                        const ge0 = try self.smt.mkLiaGe(av.int.terms.items, expr.checkedSub(0, av.int.constant) orelse return error.Overflow);
                        var pos_d = try av.int.clone(self.allocator);
                        defer pos_d.deinit(self.allocator);
                        try pos_d.terms.append(self.allocator, .{ .var_id = lv, .coeff = -1 });
                        const eq_pos = try self.smt.mkLiaEq(pos_d.terms.items, expr.checkedSub(0, pos_d.constant) orelse return error.Overflow);
                        var neg_d: LinearInt = .{};
                        defer neg_d.deinit(self.allocator);
                        try neg_d.addScaled(self.allocator, &av.int, -1);
                        try neg_d.terms.append(self.allocator, .{ .var_id = lv, .coeff = -1 });
                        const eq_neg = try self.smt.mkLiaEq(neg_d.terms.items, expr.checkedSub(0, neg_d.constant) orelse return error.Overflow);
                        try self.smt.assertClause(&.{ sat.neg(ge0), eq_pos });
                        try self.smt.assertClause(&.{ ge0, eq_neg });
                        try self.smt.assertLit(try self.smt.mkLiaGe(&.{.{ .var_id = lv, .coeff = 1 }}, 0));
                        var out_i: LinearInt = .{ .def_lit = av.int.def_lit };
                        errdefer out_i.deinit(self.allocator);
                        try out_i.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                        return .{ .int = out_i };
                    }
                    if (av == .real) {
                        return .{ .real = try self.mkTransUnaryReal(.abs, &av.real) };
                    }
                    return error.TypeMismatch;
                }

                // `QF_NRA_TRANS` elementary & ML activation functions (`exp`, `log`, `ln`, `tanh`, `sigmoid`, `silu`, `rsqrt`, `sqrt`, `sin`, `cos`)!
                if (!self.funs.contains(op)) {
                    const trans_op_opt: ?trans_mod.UnaryOp = if (std.mem.eql(u8, op, "exp"))
                        .exp
                    else if (std.mem.eql(u8, op, "log") or std.mem.eql(u8, op, "ln"))
                        .log
                    else if (std.mem.eql(u8, op, "tanh"))
                        .tanh
                    else if (std.mem.eql(u8, op, "sigmoid"))
                        .sigmoid
                    else if (std.mem.eql(u8, op, "silu"))
                        .silu
                    else if (std.mem.eql(u8, op, "rsqrt"))
                        .rsqrt
                    else if (std.mem.eql(u8, op, "sqrt"))
                        .sqrt
                    else if (std.mem.eql(u8, op, "sin"))
                        .sin
                    else if (std.mem.eql(u8, op, "cos"))
                        .cos
                    else
                        null;

                    if (trans_op_opt) |top| {
                        if (args.len != 1) return error.ArityMismatch;
                        var arg_r = try self.evalAsReal(args[0]);
                        defer arg_r.deinit(self.allocator);
                        return .{ .real = try self.mkTransUnaryReal(top, &arg_r) };
                    }
                }

                // LIA & QF_NRA arithmetic & comparisons
                if (std.mem.eql(u8, op, "+") or std.mem.eql(u8, op, "-") or std.mem.eql(u8, op, "*")) {
                    return self.evalArithOp(op, args);
                }
                if (std.mem.eql(u8, op, "<=") or std.mem.eql(u8, op, "<") or
                    std.mem.eql(u8, op, ">=") or std.mem.eql(u8, op, ">"))
                {
                    if (args.len != 2) return error.ArityMismatch;
                    var va = try self.evalTerm(args[0]);
                    defer va.deinit(self.allocator);
                    var vb = try self.evalTerm(args[1]);
                    defer vb.deinit(self.allocator);
                    if (va == .real or vb == .real) {
                        var ra = if (va == .real) try va.real.clone(self.allocator) else if (va == .int) try self.intToReal(&va.int) else return error.TypeMismatch;
                        defer ra.deinit(self.allocator);
                        var rb = if (vb == .real) try vb.real.clone(self.allocator) else if (vb == .int) try self.intToReal(&vb.int) else return error.TypeMismatch;
                        defer rb.deinit(self.allocator);
                        return .{ .bool_ = try self.evalRealCmp(op, &ra, &rb) };
                    }
                    if (va != .int or vb != .int) return error.TypeMismatch;
                    const comb_def = try self.combineDefLits(va.int.def_lit, vb.int.def_lit);
                    var a = try va.int.clone(self.allocator);
                    defer a.deinit(self.allocator);
                    try a.addScaled(self.allocator, &vb.int, -1); // diff = a - b
                    const rhs = expr.checkedSub(0, a.constant) orelse return error.Overflow;
                    const lit = if (std.mem.eql(u8, op, "<="))
                        try self.smt.mkLiaLe(a.terms.items, rhs)
                    else if (std.mem.eql(u8, op, "<"))
                        try self.smt.mkLiaLt(a.terms.items, rhs)
                    else if (std.mem.eql(u8, op, ">="))
                        try self.smt.mkLiaGe(a.terms.items, rhs)
                    else
                        try self.smt.mkLiaGt(a.terms.items, rhs);
                    return .{ .bool_ = (try self.combineDefLits(comb_def, lit)).? };
                }

                // QF_FP IEEE-754 Floating-Point operators
                if (try self.tryEvalFpOp(op, args)) |fp_eval| return fp_eval;

                // QF_S / QF_SLIA String & Regular Expression operators
                if (try self.tryEvalStrRegexOp(op, args)) |str_eval| return str_eval;

                // QF_BV operators
                if (try self.tryEvalBvOp(op, args)) |bv_eval| return bv_eval;

                // User-defined macro (`define-fun`)
                if (self.defined_funs.get(op)) |df_idx| {
                    return self.evalDefinedFun(df_idx, args);
                }

                // Uninterpreted function application
                if (self.funs.get(op)) |fidx| {
                    return self.evalUfApp(fidx, args);
                }

                return error.UnsupportedTerm;
            },
        }
    }

    fn evalExists(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2 or args[0] != .list) return error.ParseError;
        if (try self.tryEvalViaExactQe(false, args)) |qe_lit| {
            return .{ .bool_ = qe_lit };
        }
        const mark = self.let_env.items.len;
        defer {
            while (self.let_env.items.len > mark) {
                var popped = self.let_env.pop().?;
                popped.val.deinit(self.allocator);
            }
        }
        // Skolemize each existentially quantified variable into a fresh constant of its sort.
        for (args[0].list) |binding| {
            if (binding != .list or binding.list.len != 2 or binding.list[0] != .atom) return error.ParseError;
            const bname = binding.list[0].atom;
            const bsort = try self.parseSort(binding.list[1]);
            var sk_val: EvalVal = switch (bsort) {
                .bool_ => .{ .bool_ = try self.smt.newBoolVar() },
                .int => blk: {
                    const lv = try self.smt.newIntVar();
                    const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.registerSharedIntTerm(et, lv);
                    var li: LinearInt = .{ .euf_term = et };
                    errdefer li.deinit(self.allocator);
                    try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                    break :blk .{ .int = li };
                },
                .bv => |w| .{ .bv = .{ .val = try self.smt.bv.bvFresh(w) } },
                .fp => |fmt| .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkVar(fmt) } },
                .rounding_mode => .{ .rounding_mode = .{ .id = try self.fp_engine.mkRmVar() } },
                .uninterpreted => |sid| blk: {
                    const t = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.mbqi.registerUfSortTerm(sid, t);
                    break :blk .{ .uf = .{ .sort_id = sid, .term = t } };
                },
                .real => blk: {
                    const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                    var lr: LinearReal = .{};
                    errdefer lr.deinit(self.allocator);
                    try lr.appendUnitVar(self.allocator, rv);
                    break :blk .{ .real = lr };
                },
                .array => |asid| blk: {
                    const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.registerArrayTerm(et, asid);
                    break :blk .{ .array = .{ .sort_id = asid, .term = et } };
                },
                .datatype => |dt_id| blk: {
                    const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.registerDatatypeTerm(et, dt_id);
                    break :blk .{ .datatype = .{ .sort_id = dt_id, .term = et } };
                },
                .string => .{ .string = .{ .term = try self.smt.newStrVar() } },
                .reglan => return error.UnsupportedTerm,
            };
            errdefer sk_val.deinit(self.allocator);
            try self.let_env.append(self.allocator, .{ .name = bname, .val = sk_val });
        }
        return self.evalTerm(args[1]);
    }

    fn sortToMbqiSort(s: Sort) ?mbqi_mod.MbqiSort {
        return switch (s) {
            .bool_ => .bool_,
            .int => .int,
            .bv => |w| .{ .bv = w },
            .uninterpreted => |sid| .{ .uninterpreted = sid },
            else => null,
        };
    }

    fn evalForall(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2 or args[0] != .list) return error.ParseError;
        if (try self.tryEvalViaExactQe(true, args)) |qe_lit| {
            return .{ .bool_ = qe_lit };
        }
        const binders = args[0].list;
        var bvar_names: std.ArrayList([]const u8) = .empty;
        defer bvar_names.deinit(self.allocator);
        var bvar_sorts: std.ArrayList(Sort) = .empty;
        defer bvar_sorts.deinit(self.allocator);

        var all_mbqi = true;
        for (binders) |b| {
            if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
            const bs = try self.parseSort(b.list[1]);
            if (sortToMbqiSort(bs) == null) all_mbqi = false;
            try bvar_names.append(self.allocator, b.list[0].atom);
            try bvar_sorts.append(self.allocator, bs);
        }

        // Extract optional `(! body :pattern ((trig1 ...)))` annotations.
        var body_sexpr = args[1];
        var explicit_trigs: std.ArrayList(quant_mod.PatTermId) = .empty;
        defer explicit_trigs.deinit(self.allocator);

        if (body_sexpr == .list and body_sexpr.list.len >= 2 and
            body_sexpr.list[0] == .atom and std.mem.eql(u8, body_sexpr.list[0].atom, "!"))
        {
            const ann = body_sexpr.list;
            body_sexpr = ann[1];
            var k: usize = 2;
            while (k + 1 < ann.len) : (k += 2) {
                if (ann[k] == .atom and std.mem.eql(u8, ann[k].atom, ":pattern") and ann[k + 1] == .list) {
                    for (ann[k + 1].list) |trig_sexpr| {
                        const pt = try self.buildPatTerm(trig_sexpr, bvar_names.items);
                        try explicit_trigs.append(self.allocator, pt);
                    }
                }
            }
        }

        // Small finite-domain `Bool` / `(_ BitVec w)` universal quantifier expansion (`<= 64` states)
        // preserves exact lexical shadowing and full bit-vector operator coverage!
        var total_states: usize = 1;
        var finite_expandable = (bvar_sorts.items.len > 0 and explicit_trigs.items.len == 0);
        if (finite_expandable) {
            for (bvar_sorts.items) |bs| {
                const card: usize = switch (bs) {
                    .bool_ => 2,
                    .bv => |bw| if (bw >= 1 and bw <= 6) (@as(usize, 1) << @intCast(bw)) else 0,
                    else => 0,
                };
                if (card == 0 or total_states * card > 64) {
                    finite_expandable = false;
                    break;
                }
                total_states *= card;
            }
        }
        if (finite_expandable) {
            var conj_lits: std.ArrayList(sat.Lit) = .empty;
            defer conj_lits.deinit(self.allocator);
            const mark = self.let_env.items.len;
            defer {
                while (self.let_env.items.len > mark) {
                    var popped = self.let_env.pop().?;
                    popped.val.deinit(self.allocator);
                }
            }
            for (0..total_states) |st_idx| {
                while (self.let_env.items.len > mark) {
                    var popped = self.let_env.pop().?;
                    popped.val.deinit(self.allocator);
                }
                var rem = st_idx;
                for (bvar_names.items, bvar_sorts.items) |bnm, bsrt| {
                    var bval: EvalVal = switch (bsrt) {
                        .bool_ => blk: {
                            const bit = (rem & 1) != 0;
                            rem >>= 1;
                            break :blk .{ .bool_ = if (bit) self.true_lit else sat.neg(self.true_lit) };
                        },
                        .bv => |bw| blk: {
                            const card: usize = @as(usize, 1) << @intCast(bw);
                            const v_u64: u64 = @intCast(rem % card);
                            rem /= card;
                            break :blk .{ .bv = .{ .val = try bv_mod.BvBuilder.bvConst(bw, v_u64) } };
                        },
                        else => unreachable,
                    };
                    errdefer bval.deinit(self.allocator);
                    try self.let_env.append(self.allocator, .{ .name = bnm, .val = bval });
                }
                const inst_lit = try self.evalBool(body_sexpr);
                try conj_lits.append(self.allocator, inst_lit);
            }
            if (conj_lits.items.len == 1) return .{ .bool_ = conj_lits.items[0] };
            const out_v = try self.smt.newBoolVar();
            self.smt.backtrackToRoot();
            self.smt.backtrack(0);
            const saved_sc = self.smt.sat.scope_lits.items.len;
            self.smt.sat.scope_lits.items.len = 0;
            defer self.smt.sat.scope_lits.items.len = saved_sc;
            var neg_clause = try self.allocator.alloc(sat.Lit, conj_lits.items.len + 1);
            defer self.allocator.free(neg_clause);
            for (conj_lits.items, 0..) |cl, ci| {
                try self.smt.sat.addBinary(sat.neg(out_v), cl);
                neg_clause[ci] = sat.neg(cl);
            }
            neg_clause[conj_lits.items.len] = out_v;
            try self.smt.sat.addClause(neg_clause);
            return .{ .bool_ = out_v };
        }

        const guard_lit = try self.smt.newBoolVar();

        var registered_any = false;
        // 1. Register fast E-matching trigger axiom if body is EUF-pattern-compatible!
        const pat_opt: ?quant_mod.PatFormulaId = self.buildPatFormula(body_sexpr, bvar_names.items) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => null,
        };
        if (pat_opt) |pat_body| {
            try self.smt.quant.addAxiom(guard_lit, @intCast(bvar_names.items.len), explicit_trigs.items, pat_body);
            registered_any = true;
        }

        // 2. Register Z3-grade MBQI axiom for model evaluation, counterexample instantiation, and SAT proofs!
        if (all_mbqi) {
            const mbqi_sorts = try self.allocator.alloc(mbqi_mod.MbqiSort, bvar_sorts.items.len);
            defer self.allocator.free(mbqi_sorts);
            for (bvar_sorts.items, 0..) |bs, i| mbqi_sorts[i] = sortToMbqiSort(bs).?;
            const mbqi_opt: ?mbqi_mod.MbqiTermId = self.buildMbqiTerm(body_sexpr, bvar_names.items, mbqi_sorts, .bool_) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => if (registered_any) null else return err,
            };
            if (mbqi_opt) |mbqi_body| {
                try self.smt.mbqi.addAxiom(guard_lit, mbqi_sorts, mbqi_body);
                registered_any = true;
            }
        }

        if (!registered_any) return error.UnsupportedTerm;
        return .{ .bool_ = guard_lit };
    }

    fn sexprUsesBVar(s: SExpr, bvars: []const []const u8) bool {
        return switch (s) {
            .str_lit => false,
            .atom => |a| blk: {
                for (bvars) |bn| if (std.mem.eql(u8, bn, a)) break :blk true;
                break :blk false;
            },
            .list => |items| blk: {
                for (items) |it| if (sexprUsesBVar(it, bvars)) break :blk true;
                break :blk false;
            },
        };
    }

    fn tryParseLiteralIntSExpr(s: SExpr) ?i128 {
        switch (s) {
            .atom => |a| {
                if (a.len == 0) return null;
                return std.fmt.parseInt(i128, a, 10) catch null;
            },
            .list => |items| {
                if (items.len == 2 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "-")) {
                    const inner = tryParseLiteralIntSExpr(items[1]) orelse return null;
                    return expr.checkedSub(0, inner);
                }
                return null;
            },
            .str_lit => return null,
        }
    }

    fn inferPatArraySort(self: *SmtLibRunner, arr_sexpr: SExpr, bvars: []const []const u8) SmtLibError!arrays_mod.ArraySortId {
        if (!sexprUsesBVar(arr_sexpr, bvars)) {
            var av = try self.evalTerm(arr_sexpr);
            defer av.deinit(self.allocator);
            if (av == .array) return av.array.sort_id;
            return error.TypeMismatch;
        }
        if (arr_sexpr == .list and arr_sexpr.list.len == 4 and arr_sexpr.list[0] == .atom and std.mem.eql(u8, arr_sexpr.list[0].atom, "store")) {
            return self.inferPatArraySort(arr_sexpr.list[1], bvars);
        }
        return error.UnsupportedTerm;
    }

    fn buildPatArithSubterm(self: *SmtLibRunner, s: SExpr, bvars: []const []const u8) SmtLibError!quant_mod.PatTermId {
        if (tryParseLiteralIntSExpr(s)) |c| {
            return self.smt.quant.mkIntConst(c);
        }
        return self.buildPatTerm(s, bvars);
    }

    fn buildPatTerm(self: *SmtLibRunner, s: SExpr, bvars: []const []const u8) SmtLibError!quant_mod.PatTermId {
        switch (s) {
            .str_lit => |bytes| return self.smt.quant.mkGround(try self.smt.mkStrLiteral(bytes)),
            .atom => |a| {
                for (bvars, 0..) |bn, idx| {
                    if (std.mem.eql(u8, bn, a)) return self.smt.quant.mkBVar(@intCast(idx));
                }
                // Ground constant / integer numeral / let-binding.
                var v = try self.evalTerm(s);
                defer v.deinit(self.allocator);
                if (v.defLit() != null) return error.UnsupportedTerm;
                const gt: euf_mod.TermId = switch (v) {
                    .uf => |u| u.term,
                    .datatype => |d| d.term,
                    .array => |ar| try self.materializeArrayVal(ar.term, ar.word_arr),
                    .string => |st| st.term,
                    .int => |*li| try self.intToEufTerm(li),
                    .bv => |bv| try self.smt.internSharedBvTerm(bv.val),
                    .bv_wide => |wb| try self.smt.internSharedBvPropTerm(wb.width, wb.node),
                    else => return error.UnsupportedTerm,
                };
                return self.smt.quant.mkGround(gt);
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;

                // Ground compound expression without bound variables (`((as const ...) v)`, `((_ map f) a b)`, `(+ k 1)`, `#x...`, etc.):
                if (!sexprUsesBVar(s, bvars)) {
                    var v = try self.evalTerm(s);
                    defer v.deinit(self.allocator);
                    if (v.defLit() != null) return error.UnsupportedTerm;
                    const gt: euf_mod.TermId = switch (v) {
                        .uf => |u| u.term,
                        .datatype => |d| d.term,
                        .array => |ar| try self.materializeArrayVal(ar.term, ar.word_arr),
                        .string => |st| st.term,
                        .int => |*li| try self.intToEufTerm(li),
                        .bv => |bv| try self.smt.internSharedBvTerm(bv.val),
                        .bv_wide => |wb| try self.smt.internSharedBvPropTerm(wb.width, wb.node),
                        else => return error.UnsupportedTerm,
                    };
                    return self.smt.quant.mkGround(gt);
                }

                if (items[0] != .atom) return error.UnsupportedTerm;
                const op = items[0].atom;
                const args = items[1..];

                if (std.mem.eql(u8, op, "select") and !self.funs.contains("select")) {
                    if (args.len != 2) return error.ArityMismatch;
                    const sort_id = try self.inferPatArraySort(args[0], bvars);
                    const info = self.smt.arrays.sortInfo(sort_id);
                    const arr_p = try self.buildPatTerm(args[0], bvars);
                    const idx_p = try self.buildPatTerm(args[1], bvars);
                    return self.smt.quant.mkArraySelect(sort_id, info.select_func_id, arr_p, idx_p);
                }
                if (std.mem.eql(u8, op, "store") and !self.funs.contains("store")) {
                    if (args.len != 3) return error.ArityMismatch;
                    const sort_id = try self.inferPatArraySort(args[0], bvars);
                    const arr_p = try self.buildPatTerm(args[0], bvars);
                    const idx_p = try self.buildPatTerm(args[1], bvars);
                    const val_p = try self.buildPatTerm(args[2], bvars);
                    return self.smt.quant.mkArrayStore(sort_id, arr_p, idx_p, val_p);
                }
                if (std.mem.eql(u8, op, "+")) {
                    if (args.len == 0) return error.ArityMismatch;
                    var acc = try self.buildPatArithSubterm(args[0], bvars);
                    for (args[1..]) |a| acc = try self.smt.quant.mkIntAdd(acc, try self.buildPatArithSubterm(a, bvars));
                    return acc;
                }
                if (std.mem.eql(u8, op, "-")) {
                    if (args.len == 0) return error.ArityMismatch;
                    if (args.len == 1) return self.smt.quant.mkIntMulConst(-1, try self.buildPatArithSubterm(args[0], bvars));
                    var acc = try self.buildPatArithSubterm(args[0], bvars);
                    for (args[1..]) |a| acc = try self.smt.quant.mkIntSub(acc, try self.buildPatArithSubterm(a, bvars));
                    return acc;
                }
                if (std.mem.eql(u8, op, "*")) {
                    if (args.len != 2) return error.UnsupportedTerm;
                    if (tryParseLiteralIntSExpr(args[0])) |c| {
                        return self.smt.quant.mkIntMulConst(c, try self.buildPatArithSubterm(args[1], bvars));
                    }
                    if (tryParseLiteralIntSExpr(args[1])) |c| {
                        return self.smt.quant.mkIntMulConst(c, try self.buildPatArithSubterm(args[0], bvars));
                    }
                    return error.UnsupportedTerm;
                }

                const fidx = self.funs.get(op) orelse return error.UnknownSymbol;
                const decl = self.fun_list.items[fidx];
                if (args.len != decl.arg_sorts.len) return error.ArityMismatch;
                const pargs = try self.allocator.alloc(quant_mod.PatTermId, args.len);
                defer self.allocator.free(pargs);
                for (args, 0..) |arg, idx| {
                    pargs[idx] = try self.buildPatTerm(arg, bvars);
                }
                return self.smt.quant.mkPatApp(decl.func_id, pargs);
            },
        }
    }

    fn buildPatFormula(self: *SmtLibRunner, s: SExpr, bvars: []const []const u8) SmtLibError!quant_mod.PatFormulaId {
        switch (s) {
            .str_lit => return error.UnsupportedTerm,
            .atom => |a| {
                if (std.mem.eql(u8, a, "true")) return self.smt.quant.mkFConst(true);
                if (std.mem.eql(u8, a, "false")) return self.smt.quant.mkFConst(false);
                if (!sexprUsesBVar(s, bvars)) {
                    return self.smt.quant.mkFGroundLit(try self.evalBool(s));
                }
                return error.UnsupportedTerm;
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;
                if (!sexprUsesBVar(s, bvars)) {
                    return self.smt.quant.mkFGroundLit(try self.evalBool(s));
                }
                if (items[0] != .atom) return error.ParseError;
                const op = items[0].atom;
                const args = items[1..];
                if (std.mem.eql(u8, op, "!")) {
                    if (args.len < 1) return error.ParseError;
                    return self.buildPatFormula(args[0], bvars);
                }
                if (std.mem.eql(u8, op, "=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFEq(try self.buildPatTerm(args[0], bvars), try self.buildPatTerm(args[1], bvars));
                }
                if (std.mem.eql(u8, op, "distinct")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc: ?quant_mod.PatFormulaId = null;
                    for (0..args.len) |i| {
                        for (i + 1..args.len) |j| {
                            const neq = try self.smt.quant.mkFNeq(try self.buildPatTerm(args[i], bvars), try self.buildPatTerm(args[j], bvars));
                            acc = if (acc) |prev| try self.smt.quant.mkFAnd(prev, neq) else neq;
                        }
                    }
                    return acc.?;
                }
                if (std.mem.eql(u8, op, "<=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFIntLe(try self.buildPatTerm(args[0], bvars), try self.buildPatTerm(args[1], bvars));
                }
                if (std.mem.eql(u8, op, "<")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFIntLt(try self.buildPatTerm(args[0], bvars), try self.buildPatTerm(args[1], bvars));
                }
                if (std.mem.eql(u8, op, ">=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFIntLe(try self.buildPatTerm(args[1], bvars), try self.buildPatTerm(args[0], bvars));
                }
                if (std.mem.eql(u8, op, ">")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFIntLt(try self.buildPatTerm(args[1], bvars), try self.buildPatTerm(args[0], bvars));
                }
                if (std.mem.eql(u8, op, "not")) {
                    if (args.len != 1) return error.ArityMismatch;
                    return self.smt.quant.mkFNot(try self.buildPatFormula(args[0], bvars));
                }
                if (std.mem.eql(u8, op, "and")) {
                    if (args.len == 0) return self.smt.quant.mkFConst(true);
                    var acc = try self.buildPatFormula(args[0], bvars);
                    for (args[1..]) |a| acc = try self.smt.quant.mkFAnd(acc, try self.buildPatFormula(a, bvars));
                    return acc;
                }
                if (std.mem.eql(u8, op, "or")) {
                    if (args.len == 0) return self.smt.quant.mkFConst(false);
                    var acc = try self.buildPatFormula(args[0], bvars);
                    for (args[1..]) |a| acc = try self.smt.quant.mkFOr(acc, try self.buildPatFormula(a, bvars));
                    return acc;
                }
                if (std.mem.eql(u8, op, "=>")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.buildPatFormula(args[args.len - 1], bvars);
                    var i: usize = args.len - 1;
                    while (i > 0) {
                        i -= 1;
                        acc = try self.smt.quant.mkFImplies(try self.buildPatFormula(args[i], bvars), acc);
                    }
                    return acc;
                }
                // Uninterpreted predicate `P(x)` modeled as `P(x) == bool_true_euf`.
                if (self.funs.get(op)) |fidx| {
                    if (self.fun_list.items[fidx].ret_sort == .bool_) {
                        const app_pt = try self.buildPatTerm(s, bvars);
                        const true_pt = try self.smt.quant.mkGround(self.bool_true_euf);
                        return self.smt.quant.mkFEq(app_pt, true_pt);
                    }
                }
                return error.UnsupportedTerm;
            },
        }
    }

    fn sortPairToArraySpec(self: *const SmtLibRunner, idx_s: Sort, elem_s: Sort) SmtLibError!arrays_mod.ArraySortSpec {
        const ik: arrays_mod.ArrayElemKind, const ip: u32 = switch (idx_s) {
            .uninterpreted => |sid| .{ .uf, sid },
            .int => .{ .int, 0 },
            .bv => |w| .{ if (w > 64 or self.opt_bv_word_prop) .bv_prop else .bv, w },
            else => return error.UnsupportedTerm,
        };
        const ek: arrays_mod.ArrayElemKind, const ep: u32 = switch (elem_s) {
            .uninterpreted => |sid| .{ .uf, sid },
            .int => .{ .int, 0 },
            .bv => |w| .{ if (w > 64 or self.opt_bv_word_prop) .bv_prop else .bv, w },
            else => return error.UnsupportedTerm,
        };
        return .{ .idx_kind = ik, .idx_param = ip, .elem_kind = ek, .elem_param = ep };
    }

    fn isBvArraySpec(spec: arrays_mod.ArraySortSpec) bool {
        return (spec.idx_kind == .bv or spec.idx_kind == .bv_prop) and
            (spec.elem_kind == .bv or spec.elem_kind == .bv_prop);
    }

    fn ensureWordArrayId(self: *SmtLibRunner, sort_id: arrays_mod.ArraySortId, term: ?euf_mod.TermId, word_arr: ?WordArrayId) Allocator.Error!WordArrayId {
        if (word_arr) |wa| return wa;
        const id: WordArrayId = @intCast(self.word_arrays.items.len);
        try self.word_arrays.append(self.allocator, .{
            .sort_id = sort_id,
            .op = .{ .euf_term = term.? },
        });
        return id;
    }

    fn lowerBvSimpToArrayArgTerm(self: *SmtLibRunner, sid: bv_simp_mod.BvExprId, kind: arrays_mod.ArrayElemKind, param: u32) SmtLibError!euf_mod.TermId {
        var ev = try self.lowerBvExprToEvalVal(sid, null);
        defer ev.deinit(self.allocator);
        const t = try self.valToArrayArgTerm(&ev, kind, param);
        try self.smt.registerSharedBvSimp(t, sid);
        return t;
    }

    fn materializeWordArray(self: *SmtLibRunner, root_wa: WordArrayId) SmtLibError!euf_mod.TermId {
        // Iteratively collect unmaterialized chain nodes to avoid deep recursion on 4096+ store chains!
        var chain: std.ArrayList(WordArrayId) = .empty;
        defer chain.deinit(self.allocator);

        var cur = root_wa;
        var base_term: euf_mod.TermId = 0;
        while (true) {
            const nd = self.word_arrays.items[cur];
            switch (nd.op) {
                .euf_term => |et| {
                    base_term = et;
                    break;
                },
                .const_bv => |cb| {
                    if (cb.euf_term) |et| {
                        base_term = et;
                        break;
                    }
                    try chain.append(self.allocator, cur);
                    break;
                },
                .store_bv => |st| {
                    if (st.euf_term) |et| {
                        base_term = et;
                        break;
                    }
                    try chain.append(self.allocator, cur);
                    cur = st.base;
                },
            }
        }

        var idx = chain.items.len;
        while (idx > 0) {
            idx -= 1;
            const wa_id = chain.items[idx];
            const sort_id = self.word_arrays.items[wa_id].sort_id;
            const info = self.smt.arrays.sortInfo(sort_id);
            switch (self.word_arrays.items[wa_id].op) {
                .euf_term => |et| base_term = et,
                .const_bv => |cb| {
                    const val_t = try self.lowerBvSimpToArrayArgTerm(cb.val_simp, info.spec.elem_kind, info.spec.elem_param);
                    const ca_t = try self.smt.mkConstArray(sort_id, val_t);
                    self.word_arrays.items[wa_id].op.const_bv.euf_term = ca_t;
                    base_term = ca_t;
                },
                .store_bv => |st| {
                    const idx_t = try self.lowerBvSimpToArrayArgTerm(st.idx_simp, info.spec.idx_kind, info.spec.idx_param);
                    const val_t = try self.lowerBvSimpToArrayArgTerm(st.val_simp, info.spec.elem_kind, info.spec.elem_param);
                    const st_t = try self.smt.mkStore(sort_id, base_term, idx_t, val_t);
                    self.word_arrays.items[wa_id].op.store_bv.euf_term = st_t;
                    base_term = st_t;
                },
            }
        }
        return base_term;
    }

    fn materializeArrayVal(self: *SmtLibRunner, term: ?euf_mod.TermId, word_arr: ?WordArrayId) SmtLibError!euf_mod.TermId {
        if (term) |t| return t;
        return self.materializeWordArray(word_arr.?);
    }

    const WordSelectResolution = union(enum) {
        resolved: bv_simp_mod.BvExprId,
        unresolved: WordArrayId,
    };

    /// Word-level `QF_ABV` / `QF_AUFBV` select-over-store & constant-array forwarding using
    /// `BvSimplifier.checkAddressRelation` (affine cancellation, 2-adic bank residues, known-bits, & modular intervals).
    fn resolveWordArraySelect(self: *SmtLibRunner, start_wa: WordArrayId, idx_simp: bv_simp_mod.BvExprId) Allocator.Error!WordSelectResolution {
        var cur = start_wa;
        var hops: usize = 0;
        while (hops < 8192) : (hops += 1) {
            switch (self.word_arrays.items[cur].op) {
                .store_bv => |st| {
                    switch (try self.bv_simp.checkAddressRelation(st.idx_simp, idx_simp)) {
                        .equal => return .{ .resolved = st.val_simp },
                        .disjoint => {
                            cur = st.base;
                            continue;
                        },
                        .unknown => return .{ .unresolved = cur },
                    }
                },
                .const_bv => |cb| return .{ .resolved = cb.val_simp },
                .euf_term => return .{ .unresolved = cur },
            }
        }
        return .{ .unresolved = cur };
    }

    fn mkSelectWithBvSimp(self: *SmtLibRunner, sort_id: arrays_mod.ArraySortId, arr_term: euf_mod.TermId, idx_term: euf_mod.TermId) SmtLibError!euf_mod.TermId {
        const prev = self.smt.bv_simp_ref;
        self.smt.bv_simp_ref = if (self.enable_bv_simplify) &self.bv_simp else null;
        defer self.smt.bv_simp_ref = prev;
        return self.smt.mkSelect(sort_id, arr_term, idx_term);
    }

    fn valToArrayArgTerm(self: *SmtLibRunner, v: *const EvalVal, kind: arrays_mod.ArrayElemKind, param: u32) SmtLibError!euf_mod.TermId {
        return switch (kind) {
            .uf => if (v.* == .uf and v.uf.sort_id == param) v.uf.term else error.TypeMismatch,
            .int => if (v.* == .int) try self.intToEufTerm(&v.int) else error.TypeMismatch,
            .bv => blk: {
                if (v.* != .bv or v.bv.val.width != @as(u8, @intCast(param))) return error.TypeMismatch;
                const t = try self.smt.internSharedBvTerm(v.bv.val);
                if (self.enable_bv_simplify) {
                    const sid = try self.internBvSimpLeafFromEvalVal(v);
                    try self.smt.registerSharedBvSimp(t, sid);
                }
                break :blk t;
            },
            .bv_prop => blk: {
                const wb = try self.toWideBv(v);
                if (wb.width != @as(u8, @intCast(param))) return error.TypeMismatch;
                const t = try self.smt.internSharedBvPropTerm(wb.width, wb.node);
                if (self.enable_bv_simplify) {
                    const sid = try self.internBvSimpLeafFromEvalVal(v);
                    try self.smt.registerSharedBvSimp(t, sid);
                }
                break :blk t;
            },
        };
    }

    /// Evaluates BV-valued `(select arr idx)` directly into a `BvExprId` without unnecessary AIG bit-blasting!
    fn evalBvArraySelectSimp(self: *SmtLibRunner, args: []const SExpr) SmtLibError!SimplifiedBvRes {
        if (args.len != 2) return error.ArityMismatch;
        var arr_v = try self.evalTerm(args[0]);
        defer arr_v.deinit(self.allocator);
        if (arr_v != .array) return error.TypeMismatch;
        const sort_id = arr_v.array.sort_id;
        const info = self.smt.arrays.sortInfo(sort_id);
        if (!isBvArraySpec(info.spec)) {
            var v = try self.evalArraySelect(args);
            defer v.deinit(self.allocator);
            return .{ .id = try self.internBvSimpLeafFromEvalVal(&v), .def_lit = v.defLit() };
        }

        const idx_r = try self.evalBvSExpr(args[1]);
        if (self.bv_simp.widthOf(idx_r.id) != @as(u8, @intCast(info.spec.idx_param))) return error.TypeMismatch;
        const comb_def = try self.combineDefLits(arr_v.defLit(), idx_r.def_lit);

        var narrowed_term: ?euf_mod.TermId = arr_v.array.term;
        var narrowed_wa: ?WordArrayId = arr_v.array.word_arr;
        if (narrowed_wa) |wa| {
            switch (try self.resolveWordArraySelect(wa, idx_r.id)) {
                .resolved => |val_sid| return .{ .id = val_sid, .def_lit = comb_def },
                .unresolved => |sub_wa| {
                    narrowed_wa = sub_wa;
                    narrowed_term = null;
                },
            }
        }

        const arr_term = try self.materializeArrayVal(narrowed_term, narrowed_wa);
        const idx_term = try self.lowerBvSimpToArrayArgTerm(idx_r.id, info.spec.idx_kind, info.spec.idx_param);
        const sel_term = try self.mkSelectWithBvSimp(sort_id, arr_term, idx_term);
        if (self.smt.euf_to_bv_simp.get(sel_term)) |existing_sid| {
            return .{ .id = existing_sid, .def_lit = comb_def };
        }
        var ev: EvalVal = switch (info.spec.elem_kind) {
            .bv => .{ .bv = .{ .val = self.smt.getSharedBvVal(sel_term).?, .def_lit = comb_def } },
            .bv_prop => blk: {
                const sp = self.smt.getSharedBvPropNode(sel_term).?;
                break :blk .{ .bv_wide = .{ .width = sp.width, .node = sp.node, .def_lit = comb_def } };
            },
            else => unreachable,
        };
        const sid = try self.internBvSimpLeafFromEvalVal(&ev);
        try self.smt.registerSharedBvSimp(sel_term, sid);
        return .{ .id = sid, .def_lit = comb_def };
    }

    fn evalArraySelect(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2) return error.ArityMismatch;
        var arr_v = try self.evalTerm(args[0]);
        defer arr_v.deinit(self.allocator);
        if (arr_v != .array) return error.TypeMismatch;
        const sort_id = arr_v.array.sort_id;
        const info = self.smt.arrays.sortInfo(sort_id);

        if (self.enable_bv_simplify and isBvArraySpec(info.spec)) {
            const idx_r = try self.evalBvSExpr(args[1]);
            if (self.bv_simp.widthOf(idx_r.id) != @as(u8, @intCast(info.spec.idx_param))) return error.TypeMismatch;
            const comb_def = try self.combineDefLits(arr_v.defLit(), idx_r.def_lit);

            var narrowed_term: ?euf_mod.TermId = arr_v.array.term;
            var narrowed_wa: ?WordArrayId = arr_v.array.word_arr;
            if (narrowed_wa) |wa| {
                switch (try self.resolveWordArraySelect(wa, idx_r.id)) {
                    .resolved => |val_sid| return self.lowerBvExprToEvalVal(val_sid, comb_def),
                    .unresolved => |sub_wa| {
                        narrowed_wa = sub_wa;
                        narrowed_term = null;
                    },
                }
            }
            const arr_term = try self.materializeArrayVal(narrowed_term, narrowed_wa);
            const idx_term = try self.lowerBvSimpToArrayArgTerm(idx_r.id, info.spec.idx_kind, info.spec.idx_param);
            const sel_term = try self.mkSelectWithBvSimp(sort_id, arr_term, idx_term);
            const existing_sid = self.smt.euf_to_bv_simp.get(sel_term);
            var out: EvalVal = switch (info.spec.elem_kind) {
                .bv => .{ .bv = .{ .val = self.smt.getSharedBvVal(sel_term).?, .simp_id = existing_sid, .def_lit = comb_def } },
                .bv_prop => blk: {
                    const sp = self.smt.getSharedBvPropNode(sel_term).?;
                    break :blk .{ .bv_wide = .{ .width = sp.width, .node = sp.node, .simp_id = existing_sid, .def_lit = comb_def } };
                },
                else => unreachable,
            };
            if (existing_sid == null) {
                const sid = try self.internBvSimpLeafFromEvalVal(&out);
                try self.smt.registerSharedBvSimp(sel_term, sid);
                switch (out) {
                    .bv => |*b| b.simp_id = sid,
                    .bv_wide => |*bw| bw.simp_id = sid,
                    else => {},
                }
            }
            return out;
        }

        const arr_term = try self.materializeArrayVal(arr_v.array.term, arr_v.array.word_arr);
        var idx_v = try self.evalTerm(args[1]);
        defer idx_v.deinit(self.allocator);
        const comb_def = try self.combineDefLits(arr_v.defLit(), idx_v.defLit());
        const idx_term = try self.valToArrayArgTerm(&idx_v, info.spec.idx_kind, info.spec.idx_param);
        const sel_term = try self.mkSelectWithBvSimp(sort_id, arr_term, idx_term);

        return switch (info.spec.elem_kind) {
            .uf => .{ .uf = .{ .sort_id = info.spec.elem_param, .term = sel_term, .def_lit = comb_def } },
            .int => blk: {
                const lv = self.smt.euf_to_lia_var.get(sel_term).?;
                var li: LinearInt = .{ .euf_term = sel_term, .def_lit = comb_def };
                errdefer li.deinit(self.allocator);
                try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                break :blk .{ .int = li };
            },
            .bv => .{ .bv = .{ .val = self.smt.getSharedBvVal(sel_term).?, .simp_id = self.smt.euf_to_bv_simp.get(sel_term), .def_lit = comb_def } },
            .bv_prop => blk: {
                const sp = self.smt.getSharedBvPropNode(sel_term).?;
                break :blk .{ .bv_wide = .{ .width = sp.width, .node = sp.node, .simp_id = self.smt.euf_to_bv_simp.get(sel_term), .def_lit = comb_def } };
            },
        };
    }

    fn evalArrayStore(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 3) return error.ArityMismatch;
        var arr_v = try self.evalTerm(args[0]);
        defer arr_v.deinit(self.allocator);
        if (arr_v != .array) return error.TypeMismatch;
        const sort_id = arr_v.array.sort_id;
        const info = self.smt.arrays.sortInfo(sort_id);

        if (self.enable_bv_simplify and isBvArraySpec(info.spec)) {
            const idx_r = try self.evalBvSExpr(args[1]);
            if (self.bv_simp.widthOf(idx_r.id) != @as(u8, @intCast(info.spec.idx_param))) return error.TypeMismatch;
            const val_r = try self.evalBvSExpr(args[2]);
            if (self.bv_simp.widthOf(val_r.id) != @as(u8, @intCast(info.spec.elem_param))) return error.TypeMismatch;

            var comb_def = try self.combineDefLits(arr_v.defLit(), idx_r.def_lit);
            comb_def = try self.combineDefLits(comb_def, val_r.def_lit);

            var base_wa = try self.ensureWordArrayId(sort_id, arr_v.array.term, arr_v.array.word_arr);
            // Collapse immediately shadowed stores at identical algebraic addresses:
            // `store(store(m, i, v1), i, v2) == store(m, i, v2)`!
            var shadow_hops: usize = 0;
            while (shadow_hops < 64) : (shadow_hops += 1) {
                switch (self.word_arrays.items[base_wa].op) {
                    .store_bv => |prev_st| {
                        if ((try self.bv_simp.checkAddressRelation(prev_st.idx_simp, idx_r.id)) == .equal) {
                            base_wa = prev_st.base;
                            continue;
                        }
                        break;
                    },
                    .const_bv => |cb| {
                        if ((try self.bv_simp.checkAddressRelation(cb.val_simp, val_r.id)) == .equal) {
                            return .{ .array = .{ .sort_id = sort_id, .term = cb.euf_term, .word_arr = base_wa, .def_lit = comb_def } };
                        }
                        break;
                    },
                    .euf_term => break,
                }
            }
            const new_wa: WordArrayId = @intCast(self.word_arrays.items.len);
            try self.word_arrays.append(self.allocator, .{
                .sort_id = sort_id,
                .op = .{ .store_bv = .{ .base = base_wa, .idx_simp = idx_r.id, .val_simp = val_r.id } },
            });
            return .{ .array = .{ .sort_id = sort_id, .term = null, .word_arr = new_wa, .def_lit = comb_def } };
        }

        const arr_term = try self.materializeArrayVal(arr_v.array.term, arr_v.array.word_arr);
        var idx_v = try self.evalTerm(args[1]);
        defer idx_v.deinit(self.allocator);
        const idx_term = try self.valToArrayArgTerm(&idx_v, info.spec.idx_kind, info.spec.idx_param);

        var val_v = try self.evalTerm(args[2]);
        defer val_v.deinit(self.allocator);
        const val_term = try self.valToArrayArgTerm(&val_v, info.spec.elem_kind, info.spec.elem_param);

        var comb_def = try self.combineDefLits(arr_v.defLit(), idx_v.defLit());
        comb_def = try self.combineDefLits(comb_def, val_v.defLit());
        const st_term = try self.smt.mkStore(sort_id, arr_term, idx_term, val_term);
        return .{ .array = .{ .sort_id = sort_id, .term = st_term, .def_lit = comb_def } };
    }

    fn evalMapArray(self: *SmtLibRunner, idx_list: []const SExpr, args: []const SExpr) SmtLibError!EvalVal {
        // Supports both `((_ map f) a1 [a2])` AND `((_ map (f (S1 ...) Ret)) a1 [a2])`!
        if (idx_list.len != 3 or args.len == 0 or args.len > 2) return error.ArityMismatch;
        const fn_name: []const u8 = switch (idx_list[2]) {
            .atom => |nm| nm,
            .list => |sig| if (sig.len >= 1 and sig[0] == .atom) sig[0].atom else return error.ParseError,
            .str_lit => return error.ParseError,
        };

        var a0 = try self.evalTerm(args[0]);
        defer a0.deinit(self.allocator);
        if (a0 != .array) return error.TypeMismatch;
        var comb_def = a0.defLit();
        const s0_id = a0.array.sort_id;
        const s0_info = self.smt.arrays.sortInfo(s0_id);

        var s1_id: arrays_mod.ArraySortId = 0;
        var a1_term: euf_mod.TermId = 0;
        if (args.len == 2) {
            var a1 = try self.evalTerm(args[1]);
            defer a1.deinit(self.allocator);
            if (a1 != .array) return error.TypeMismatch;
            comb_def = try self.combineDefLits(comb_def, a1.defLit());
            s1_id = a1.array.sort_id;
            a1_term = try self.materializeArrayVal(a1.array.term, a1.array.word_arr);
            const s1_info = self.smt.arrays.sortInfo(s1_id);
            if (s1_info.spec.idx_kind != s0_info.spec.idx_kind or s1_info.spec.idx_param != s0_info.spec.idx_param) {
                return error.TypeMismatch;
            }
        }

        var map_op: arrays_mod.MapArrayOp = undefined;
        var res_sort_id: arrays_mod.ArraySortId = s0_id;

        if (std.mem.eql(u8, fn_name, "+")) {
            if (s0_info.spec.elem_kind != .int or args.len != 2) return error.TypeMismatch;
            map_op = .int_add;
        } else if (std.mem.eql(u8, fn_name, "-")) {
            if (s0_info.spec.elem_kind != .int) return error.TypeMismatch;
            map_op = if (args.len == 1) .int_neg else .int_sub;
        } else if (std.mem.eql(u8, fn_name, "bvnot")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 1) return error.TypeMismatch;
            map_op = .bv_not;
        } else if (std.mem.eql(u8, fn_name, "bvneg")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 1) return error.TypeMismatch;
            map_op = .bv_neg;
        } else if (std.mem.eql(u8, fn_name, "bvand")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 2 or s1_id != s0_id) return error.TypeMismatch;
            map_op = .bv_and;
        } else if (std.mem.eql(u8, fn_name, "bvor")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 2 or s1_id != s0_id) return error.TypeMismatch;
            map_op = .bv_or;
        } else if (std.mem.eql(u8, fn_name, "bvxor")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 2 or s1_id != s0_id) return error.TypeMismatch;
            map_op = .bv_xor;
        } else if (std.mem.eql(u8, fn_name, "bvadd")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 2 or s1_id != s0_id) return error.TypeMismatch;
            map_op = .bv_add;
        } else if (std.mem.eql(u8, fn_name, "bvsub")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 2 or s1_id != s0_id) return error.TypeMismatch;
            map_op = .bv_sub;
        } else if (std.mem.eql(u8, fn_name, "bvmul")) {
            if ((s0_info.spec.elem_kind != .bv and s0_info.spec.elem_kind != .bv_prop) or args.len != 2 or s1_id != s0_id) return error.TypeMismatch;
            map_op = .bv_mul;
        } else if (self.funs.get(fn_name)) |fidx| {
            const fdecl = self.fun_list.items[fidx];
            if (fdecl.arg_sorts.len != args.len) return error.ArityMismatch;
            const ret_ek: arrays_mod.ArrayElemKind, const ret_ep: u32 = switch (fdecl.ret_sort) {
                .uninterpreted => |sid| .{ .uf, sid },
                .int => .{ .int, 0 },
                .bv => |w| .{ if (w > 64 or self.opt_bv_word_prop) .bv_prop else .bv, w },
                else => return error.UnsupportedTerm,
            };
            res_sort_id = try self.smt.arrays.internSort(.{
                .idx_kind = s0_info.spec.idx_kind,
                .idx_param = s0_info.spec.idx_param,
                .elem_kind = ret_ek,
                .elem_param = ret_ep,
            }, &self.smt.next_func_id);
            map_op = .{ .uf_func = fdecl.func_id };
        } else {
            return error.UnknownSymbol;
        }

        const a0_term = try self.materializeArrayVal(a0.array.term, a0.array.word_arr);
        const mp_term = try self.smt.mkMapArray(map_op, @intCast(args.len), a0_term, s0_id, a1_term, s1_id, res_sort_id);
        return .{ .array = .{ .sort_id = res_sort_id, .term = mp_term, .def_lit = comb_def } };
    }

    fn evalIndexedOp(self: *SmtLibRunner, idx_list: []const SExpr, args: []const SExpr) SmtLibError!EvalVal {
        // SMT-LIB2 constant array: `((as const (Array IndexSort ElemSort)) default_val)`
        if (idx_list.len == 3 and idx_list[0] == .atom and std.mem.eql(u8, idx_list[0].atom, "as") and
            idx_list[1] == .atom and std.mem.eql(u8, idx_list[1].atom, "const"))
        {
            if (args.len != 1) return error.ArityMismatch;
            const srt = try self.parseSort(idx_list[2]);
            if (srt != .array) return error.TypeMismatch;
            const sort_id = srt.array;
            const info = self.smt.arrays.sortInfo(sort_id);
            if (self.enable_bv_simplify and isBvArraySpec(info.spec)) {
                const val_r = try self.evalBvSExpr(args[0]);
                if (self.bv_simp.widthOf(val_r.id) != @as(u8, @intCast(info.spec.elem_param))) return error.TypeMismatch;
                const wa_id: WordArrayId = @intCast(self.word_arrays.items.len);
                try self.word_arrays.append(self.allocator, .{
                    .sort_id = sort_id,
                    .op = .{ .const_bv = .{ .val_simp = val_r.id } },
                });
                return .{ .array = .{ .sort_id = sort_id, .term = null, .word_arr = wa_id, .def_lit = val_r.def_lit } };
            }
            var def_v = try self.evalTerm(args[0]);
            defer def_v.deinit(self.allocator);
            const def_term = try self.valToArrayArgTerm(&def_v, info.spec.elem_kind, info.spec.elem_param);
            const ca_term = try self.smt.mkConstArray(sort_id, def_term);
            return .{ .array = .{ .sort_id = sort_id, .term = ca_term, .def_lit = def_v.defLit() } };
        }
        if (idx_list.len < 3 or idx_list[0] != .atom or !std.mem.eql(u8, idx_list[0].atom, "_") or idx_list[1] != .atom) {
            return error.UnsupportedTerm;
        }
        const op = idx_list[1].atom;
        if (std.mem.eql(u8, op, "map")) {
            return self.evalMapArray(idx_list, args);
        }
        if (std.mem.eql(u8, op, "divisible")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const d_val = std.fmt.parseInt(i128, idx_list[2].atom, 10) catch return error.ParseError;
            if (d_val <= 0) return error.ParseError;
            var iv = try self.evalInt(args[0]);
            defer iv.deinit(self.allocator);
            const raw_lit = try self.mkLiaDivisibleLit(&iv, d_val);
            return .{ .bool_ = (try self.combineDefLits(iv.def_lit, raw_lit)).? };
        }
        if (std.mem.eql(u8, op, "int2bv")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const w_u16 = std.fmt.parseInt(u16, idx_list[2].atom, 10) catch return error.ParseError;
            if (w_u16 == 0 or w_u16 > 128) return error.InvalidWidth;
            return self.evalInt2Bv(@intCast(w_u16), args[0]);
        }
        if (std.mem.eql(u8, op, "extract")) {
            if (idx_list.len != 4 or args.len != 1 or idx_list[2] != .atom or idx_list[3] != .atom) return error.ParseError;
            const hi = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            const lo = std.fmt.parseInt(u8, idx_list[3].atom, 10) catch return error.ParseError;
            if (self.enable_bv_simplify) {
                const sub = try self.evalBvSExpr(args[0]);
                const w = self.bv_simp.widthOf(sub.id);
                if (hi < lo or hi >= w) return error.InvalidExtract;
                const simp_id = try self.bv_simp.mkExtract(sub.id, hi, lo);
                return self.lowerBvExprToEvalVal(simp_id, sub.def_lit);
            }
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av == .bv) return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvExtract(av.bv.val, hi, lo), .def_lit = av.bv.def_lit } };
            if (av == .bv_wide) {
                if (hi < lo or hi >= av.bv_wide.width) return error.InvalidExtract;
                const nid = self.smt.bv_prop.bvExtract(av.bv_wide.node, hi, lo) catch return error.OutOfMemory;
                return .{ .bv_wide = .{ .width = hi - lo + 1, .node = nid, .def_lit = av.bv_wide.def_lit } };
            }
            return error.TypeMismatch;
        }
        if (std.mem.eql(u8, op, "zero_extend")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const extra = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            if (self.enable_bv_simplify) {
                const sub = try self.evalBvSExpr(args[0]);
                const w = self.bv_simp.widthOf(sub.id);
                if (@as(u16, w) + @as(u16, extra) > 128) return error.InvalidWidth;
                const simp_id = try self.bv_simp.mkZeroExtend(sub.id, extra);
                return self.lowerBvExprToEvalVal(simp_id, sub.def_lit);
            }
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av == .bv and @as(u16, av.bv.val.width) + @as(u16, extra) <= 64 and !self.opt_bv_word_prop) {
                return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvZeroExt(av.bv.val, extra), .def_lit = av.bv.def_lit } };
            }
            const wn = try self.toWideBv(&av);
            if (@as(u16, wn.width) + @as(u16, extra) > 128) return error.InvalidWidth;
            const nid = self.smt.bv_prop.bvZext(wn.node, extra) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = wn.width + extra, .node = nid, .def_lit = av.defLit() } };
        }
        if (std.mem.eql(u8, op, "sign_extend")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const extra = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            if (self.enable_bv_simplify) {
                const sub = try self.evalBvSExpr(args[0]);
                const w = self.bv_simp.widthOf(sub.id);
                if (@as(u16, w) + @as(u16, extra) > 128) return error.InvalidWidth;
                const simp_id = try self.bv_simp.mkSignExtend(sub.id, extra);
                return self.lowerBvExprToEvalVal(simp_id, sub.def_lit);
            }
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av == .bv and @as(u16, av.bv.val.width) + @as(u16, extra) <= 64 and !self.opt_bv_word_prop) {
                return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvSignExt(av.bv.val, extra), .def_lit = av.bv.def_lit } };
            }
            const wn = try self.toWideBv(&av);
            if (@as(u16, wn.width) + @as(u16, extra) > 128) return error.InvalidWidth;
            const nid = self.smt.bv_prop.bvSext(wn.node, extra) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = wn.width + extra, .node = nid, .def_lit = av.defLit() } };
        }
        if (std.mem.eql(u8, op, "re.^")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const cnt = std.fmt.parseInt(u32, idx_list[2].atom, 10) catch return error.ParseError;
            if (cnt > 256) return error.UnsupportedTerm;
            const sub_re = try self.evalRegex(args[0]);
            return .{ .reglan = .{ .id = try self.smt.strings.re.rePower(sub_re.id, cnt), .def_lit = sub_re.def_lit } };
        }
        if (std.mem.eql(u8, op, "re.loop")) {
            if (idx_list.len != 4 or args.len != 1 or idx_list[2] != .atom or idx_list[3] != .atom) return error.ParseError;
            const lo = std.fmt.parseInt(u32, idx_list[2].atom, 10) catch return error.ParseError;
            const hi = std.fmt.parseInt(u32, idx_list[3].atom, 10) catch return error.ParseError;
            if (hi > 256) return error.UnsupportedTerm;
            const sub_re = try self.evalRegex(args[0]);
            return .{ .reglan = .{ .id = try self.smt.strings.re.reLoop(sub_re.id, lo, hi), .def_lit = sub_re.def_lit } };
        }
        if (std.mem.eql(u8, op, "is")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const fidx = self.funs.get(idx_list[2].atom) orelse return error.UnknownSymbol;
            const decl = self.fun_list.items[fidx];
            if (decl.dt_role != .ctor) return error.TypeMismatch;
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av != .datatype or av.datatype.sort_id != decl.dt_role.ctor.dt_id) return error.TypeMismatch;
            const raw_lit = try self.smt.mkDtTester(decl.dt_role.ctor.dt_id, decl.dt_role.ctor.ctor_idx, av.datatype.term);
            return .{ .bool_ = (try self.combineDefLits(av.defLit(), raw_lit)).? };
        }
        if (std.mem.eql(u8, op, "to_fp") or std.mem.eql(u8, op, "to_fp_unsigned") or std.mem.eql(u8, op, "to_fp_sat") or std.mem.eql(u8, op, "to_fp_unsigned_sat")) {
            if (idx_list.len != 4 or idx_list[2] != .atom or idx_list[3] != .atom) return error.ParseError;
            const eb = std.fmt.parseInt(u32, idx_list[2].atom, 10) catch return error.ParseError;
            const sb = std.fmt.parseInt(u32, idx_list[3].atom, 10) catch return error.ParseError;
            const fmt = fp_mod.FpFormat.fromEbSb(eb, sb) orelse return error.UnsupportedTerm;
            const is_unsigned = std.mem.eql(u8, op, "to_fp_unsigned") or std.mem.eql(u8, op, "to_fp_unsigned_sat");
            const is_satfinite = std.mem.eql(u8, op, "to_fp_sat") or std.mem.eql(u8, op, "to_fp_unsigned_sat");

            if (!is_unsigned and !is_satfinite and args.len == 1) {
                // `((_ to_fp eb sb) (_ BitVec m))` IEEE-754 bit-pattern reinterpretation!
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .bv or av.bv.val.width != fmt.info().width) return error.TypeMismatch;
                if (av.bv.val.isConst()) |raw| {
                    return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = av.bv.def_lit } };
                }
                return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkNode(fmt, .{ .bv_bits = av.bv.val }), .def_lit = av.bv.def_lit } };
            }

            if (args.len != 2) return error.ArityMismatch;
            const rm_ev = try self.evalRoundingMode(args[0]);
            const rm_id = rm_ev.id;
            const concrete_rm: ?fp_mod.RoundingMode = switch (self.fp_engine.rm_nodes.items[rm_id]) {
                .concrete => |crm| crm,
                .symbolic_var => null,
            };

            if (!is_unsigned and concrete_rm != null) {
                if (try tryParseExactBigRatSExpr(self.allocator, args[1])) |rat_val| {
                    var rat = rat_val;
                    defer rat.deinit();
                    const raw = try roundBigRatToFp(self.allocator, concrete_rm.?, fmt, &rat, is_satfinite);
                    return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = rm_ev.def_lit } };
                }
            }

            var av = try self.evalTerm(args[1]);
            defer av.deinit(self.allocator);
            const comb_def = try self.combineDefLits(rm_ev.def_lit, av.defLit());
            switch (av) {
                .fp => |src_fp| {
                    if (is_unsigned) return error.TypeMismatch;
                    const src_nd = self.fp_engine.nodes.items[src_fp.node];
                    if (concrete_rm != null and src_nd.op == .const_) {
                        const pol: fp_mod.OverflowPolicy = if (is_satfinite) .satfinite else .ieee_or_nan;
                        const raw = fp_mod.SoftFloat.castRmPolicy(concrete_rm.?, src_fp.fmt, src_nd.op.const_, fmt, pol);
                        return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                    }
                    const nop: fp_mod.FpTheoryEngine.NodeOp = if (is_satfinite)
                        .{ .cast_satfinite = .{ .rm = rm_id, .src = src_fp.node } }
                    else
                        .{ .cast = .{ .rm = rm_id, .src = src_fp.node } };
                    const nid = try self.fp_engine.mkNode(fmt, nop);
                    return .{ .fp = .{ .fmt = fmt, .node = nid, .def_lit = comb_def } };
                },
                .bv => |bv_wrap| {
                    const bval = bv_wrap.val;
                    const pol: fp_mod.OverflowPolicy = if (is_satfinite) .satfinite else .ieee_or_nan;
                    if (concrete_rm != null) {
                        if (bval.isConst()) |c| {
                            const raw = if (is_unsigned)
                                fp_mod.SoftFloat.fromUnsignedIntRmPolicy(concrete_rm.?, fmt, c, pol)
                            else blk: {
                                const w = bval.width;
                                const sh: u7 = @intCast(128 - @as(u16, w));
                                const sval: i128 = @as(i128, @bitCast(@as(u128, c) << sh)) >> sh;
                                break :blk fp_mod.SoftFloat.fromSignedIntRmPolicy(concrete_rm.?, fmt, sval, pol);
                            };
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                        }
                    }
                    const nid = try self.fp_engine.mkNode(fmt, .{ .bv_conv = .{ .rm = rm_id, .src_bv = bval, .is_signed = !is_unsigned, .satfinite = is_satfinite } });
                    return .{ .fp = .{ .fmt = fmt, .node = nid, .def_lit = comb_def } };
                },
                .bv_wide => |bw| {
                    const pol: fp_mod.OverflowPolicy = if (is_satfinite) .satfinite else .ieee_or_nan;
                    const nd_bw = self.smt.bv_prop.nodes.items[bw.node];
                    if (concrete_rm != null and nd_bw.op == .const_) {
                        const c: u128 = nd_bw.imm & bv_prop_mod.widthMask128(bw.width);
                        const raw = if (is_unsigned)
                            fp_mod.SoftFloat.fromUnsignedIntRmPolicy(concrete_rm.?, fmt, c, pol)
                        else blk: {
                            const sh: u7 = @intCast(128 - @as(u16, bw.width));
                            const sval: i128 = @as(i128, @bitCast(c << sh)) >> sh;
                            break :blk fp_mod.SoftFloat.fromSignedIntRmPolicy(concrete_rm.?, fmt, sval, pol);
                        };
                        return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                    }
                    return error.UnsupportedTerm;
                },
                .int => |*li| {
                    if (is_unsigned) return error.TypeMismatch;
                    if (concrete_rm != null) {
                        if (li.isConst()) |ic| {
                            var rat_c = try rat_simplex.BigRat.fromInt(self.allocator, ic);
                            defer rat_c.deinit();
                            const raw = try roundBigRatToFp(self.allocator, concrete_rm.?, fmt, &rat_c, is_satfinite);
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                        }
                    }
                    return error.UnsupportedTerm;
                },
                .real => |*lr| {
                    if (is_unsigned) return error.TypeMismatch;
                    if (concrete_rm != null) {
                        if (lr.isConstRat()) |rat_c| {
                            const raw = try roundBigRatToFp(self.allocator, concrete_rm.?, fmt, rat_c, is_satfinite);
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                        } else if (lr.isConst()) |rc| {
                            const pol: fp_mod.OverflowPolicy = if (is_satfinite) .satfinite else .ieee_or_nan;
                            const raw = fp_mod.SoftFloat.castRmPolicy(concrete_rm.?, .f64, @bitCast(rc), fmt, pol);
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                        }
                    }
                    return error.UnsupportedTerm;
                },
                else => return error.TypeMismatch,
            }
        }
        return error.UnsupportedTerm;
    }

    fn evalString(self: *SmtLibRunner, s: SExpr) SmtLibError!struct { term: euf_mod.TermId, def_lit: ?sat.Lit } {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .string) return error.TypeMismatch;
        return .{ .term = v.string.term, .def_lit = v.string.def_lit };
    }

    fn evalRegex(self: *SmtLibRunner, s: SExpr) SmtLibError!struct { id: str_mod.RegexId, def_lit: ?sat.Lit } {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .reglan) return error.TypeMismatch;
        return .{ .id = v.reglan.id, .def_lit = v.reglan.def_lit };
    }

    fn intToLiaVar(self: *SmtLibRunner, s: SExpr) SmtLibError!struct { var_id: u32, def_lit: ?sat.Lit } {
        var li = try self.evalInt(s);
        defer li.deinit(self.allocator);
        if (li.terms.items.len == 1 and li.terms.items[0].coeff == 1 and li.constant == 0) {
            return .{ .var_id = li.terms.items[0].var_id, .def_lit = li.def_lit };
        }
        const saved_scopes = self.smt.sat.scope_lits.items.len;
        self.smt.sat.scope_lits.items.len = 0;
        defer self.smt.sat.scope_lits.items.len = saved_scopes;

        const pv = try self.smt.newIntVar();
        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.append(self.allocator, .{ .var_id = pv, .coeff = 1 });
        for (li.terms.items) |t| {
            const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
            try eq_terms.append(self.allocator, .{ .var_id = t.var_id, .coeff = nc });
        }
        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, li.constant);
        try self.smt.assertLit(eq_lit);
        return .{ .var_id = pv, .def_lit = li.def_lit };
    }

    fn liaVarToEvalInt(self: *SmtLibRunner, lv: u32) Allocator.Error!EvalVal {
        var li: LinearInt = .{};
        errdefer li.deinit(self.allocator);
        try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
        return .{ .int = li };
    }

    fn tryEvalStrRegexOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!?EvalVal {
        if (std.mem.eql(u8, op, "str.++")) {
            if (args.len == 0) return .{ .string = .{ .term = try self.smt.mkStrLiteral("") } };
            const parts = try self.allocator.alloc(euf_mod.TermId, args.len);
            defer self.allocator.free(parts);
            var comb_def: ?sat.Lit = null;
            for (args, 0..) |a, i| {
                const sv = try self.evalString(a);
                parts[i] = sv.term;
                comb_def = try self.combineDefLits(comb_def, sv.def_lit);
            }
            return .{ .string = .{ .term = try self.smt.mkStrConcat(parts), .def_lit = comb_def } };
        }
        if (std.mem.eql(u8, op, "str.len")) {
            if (args.len != 1) return error.ArityMismatch;
            const sv = try self.evalString(args[0]);
            const lv = try self.smt.mkStrLen(sv.term);
            var out = try self.liaVarToEvalInt(lv);
            errdefer out.deinit(self.allocator);
            try self.attachDefLit(&out, sv.def_lit);
            return out;
        }
        if (std.mem.eql(u8, op, "str.substr")) {
            if (args.len != 3) return error.ArityMismatch;
            const src = try self.evalString(args[0]);
            const off_v = try self.intToLiaVar(args[1]);
            const req_v = try self.intToLiaVar(args[2]);
            var comb_def = try self.combineDefLits(src.def_lit, off_v.def_lit);
            comb_def = try self.combineDefLits(comb_def, req_v.def_lit);
            return .{ .string = .{ .term = try self.smt.mkStrSubstr(src.term, off_v.var_id, req_v.var_id), .def_lit = comb_def } };
        }
        if (std.mem.eql(u8, op, "str.indexof")) {
            if (args.len != 3) return error.ArityMismatch;
            const s = try self.evalString(args[0]);
            const sub = try self.evalString(args[1]);
            const off_v = try self.intToLiaVar(args[2]);
            var comb_def = try self.combineDefLits(s.def_lit, sub.def_lit);
            comb_def = try self.combineDefLits(comb_def, off_v.def_lit);
            const rv = try self.smt.mkStrIndexOf(s.term, sub.term, off_v.var_id);
            var out = try self.liaVarToEvalInt(rv);
            errdefer out.deinit(self.allocator);
            try self.attachDefLit(&out, comb_def);
            return out;
        }
        if (std.mem.eql(u8, op, "str.contains")) {
            if (args.len != 2) return error.ArityMismatch;
            const s0 = try self.evalString(args[0]);
            const s1 = try self.evalString(args[1]);
            const comb_def = try self.combineDefLits(s0.def_lit, s1.def_lit);
            const raw = try self.smt.mkStrPred(.contains, s0.term, s1.term);
            return .{ .bool_ = (try self.combineDefLits(comb_def, raw)).? };
        }
        if (std.mem.eql(u8, op, "str.prefixof")) {
            if (args.len != 2) return error.ArityMismatch;
            const s0 = try self.evalString(args[0]);
            const s1 = try self.evalString(args[1]);
            const comb_def = try self.combineDefLits(s0.def_lit, s1.def_lit);
            const raw = try self.smt.mkStrPred(.prefixof, s0.term, s1.term);
            return .{ .bool_ = (try self.combineDefLits(comb_def, raw)).? };
        }
        if (std.mem.eql(u8, op, "str.suffixof")) {
            if (args.len != 2) return error.ArityMismatch;
            const s0 = try self.evalString(args[0]);
            const s1 = try self.evalString(args[1]);
            const comb_def = try self.combineDefLits(s0.def_lit, s1.def_lit);
            const raw = try self.smt.mkStrPred(.suffixof, s0.term, s1.term);
            return .{ .bool_ = (try self.combineDefLits(comb_def, raw)).? };
        }
        if (std.mem.eql(u8, op, "str.replace")) {
            if (args.len != 3) return error.ArityMismatch;
            const s0 = try self.evalString(args[0]);
            const s1 = try self.evalString(args[1]);
            const s2 = try self.evalString(args[2]);
            var comb_def = try self.combineDefLits(s0.def_lit, s1.def_lit);
            comb_def = try self.combineDefLits(comb_def, s2.def_lit);
            return .{ .string = .{
                .term = try self.smt.mkStrReplace(s0.term, s1.term, s2.term),
                .def_lit = comb_def,
            } };
        }
        if (std.mem.eql(u8, op, "str.to_int") or std.mem.eql(u8, op, "str.to.int")) {
            if (args.len != 1) return error.ArityMismatch;
            const sv = try self.evalString(args[0]);
            const rv = try self.smt.mkStrToInt(sv.term);
            var out = try self.liaVarToEvalInt(rv);
            errdefer out.deinit(self.allocator);
            try self.attachDefLit(&out, sv.def_lit);
            return out;
        }
        if (std.mem.eql(u8, op, "str.from_int") or std.mem.eql(u8, op, "str.from.int") or std.mem.eql(u8, op, "int.to.str")) {
            if (args.len != 1) return error.ArityMismatch;
            const nv = try self.intToLiaVar(args[0]);
            return .{ .string = .{ .term = try self.smt.mkStrFromInt(nv.var_id), .def_lit = nv.def_lit } };
        }
        if (std.mem.eql(u8, op, "str.in_re") or std.mem.eql(u8, op, "str.in.re")) {
            if (args.len != 2) return error.ArityMismatch;
            const sv = try self.evalString(args[0]);
            const rv = try self.evalRegex(args[1]);
            const comb_def = try self.combineDefLits(sv.def_lit, rv.def_lit);
            const raw = try self.smt.mkStrInRe(sv.term, rv.id);
            return .{ .bool_ = (try self.combineDefLits(comb_def, raw)).? };
        }
        if (std.mem.eql(u8, op, "str.to_re") or std.mem.eql(u8, op, "str.to.re")) {
            if (args.len != 1) return error.ArityMismatch;
            if (args[0] != .str_lit) return error.UnsupportedTerm;
            return .{ .reglan = .{ .id = try self.smt.strings.re.reLiteral(args[0].str_lit) } };
        }
        if (std.mem.eql(u8, op, "re.none")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = .{ .id = self.smt.strings.re.reNone() } };
        }
        if (std.mem.eql(u8, op, "re.all")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = .{ .id = self.smt.strings.re.reAll() } };
        }
        if (std.mem.eql(u8, op, "re.allchar")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = .{ .id = self.smt.strings.re.reAllChar() } };
        }
        if (std.mem.eql(u8, op, "re.++")) {
            if (args.len == 0) return .{ .reglan = .{ .id = self.smt.strings.re.reEps() } };
            const r0 = try self.evalRegex(args[0]);
            var acc = r0.id;
            var comb_def = r0.def_lit;
            for (args[1..]) |a| {
                const ri = try self.evalRegex(a);
                acc = try self.smt.strings.re.reConcat(acc, ri.id);
                comb_def = try self.combineDefLits(comb_def, ri.def_lit);
            }
            return .{ .reglan = .{ .id = acc, .def_lit = comb_def } };
        }
        if (std.mem.eql(u8, op, "re.union")) {
            if (args.len == 0) return .{ .reglan = .{ .id = self.smt.strings.re.reNone() } };
            const r0 = try self.evalRegex(args[0]);
            var acc = r0.id;
            var comb_def = r0.def_lit;
            for (args[1..]) |a| {
                const ri = try self.evalRegex(a);
                acc = try self.smt.strings.re.reUnion(acc, ri.id);
                comb_def = try self.combineDefLits(comb_def, ri.def_lit);
            }
            return .{ .reglan = .{ .id = acc, .def_lit = comb_def } };
        }
        if (std.mem.eql(u8, op, "re.inter")) {
            if (args.len == 0) return .{ .reglan = .{ .id = self.smt.strings.re.reAll() } };
            const r0 = try self.evalRegex(args[0]);
            var acc = r0.id;
            var comb_def = r0.def_lit;
            for (args[1..]) |a| {
                const ri = try self.evalRegex(a);
                acc = try self.smt.strings.re.reInter(acc, ri.id);
                comb_def = try self.combineDefLits(comb_def, ri.def_lit);
            }
            return .{ .reglan = .{ .id = acc, .def_lit = comb_def } };
        }
        if (std.mem.eql(u8, op, "re.comp")) {
            if (args.len != 1) return error.ArityMismatch;
            const r0 = try self.evalRegex(args[0]);
            return .{ .reglan = .{ .id = try self.smt.strings.re.reComp(r0.id), .def_lit = r0.def_lit } };
        }
        if (std.mem.eql(u8, op, "re.diff")) {
            if (args.len != 2) return error.ArityMismatch;
            const r0 = try self.evalRegex(args[0]);
            const r1 = try self.evalRegex(args[1]);
            const comb_def = try self.combineDefLits(r0.def_lit, r1.def_lit);
            return .{ .reglan = .{ .id = try self.smt.strings.re.reDiff(r0.id, r1.id), .def_lit = comb_def } };
        }
        if (std.mem.eql(u8, op, "re.*")) {
            if (args.len != 1) return error.ArityMismatch;
            const r0 = try self.evalRegex(args[0]);
            return .{ .reglan = .{ .id = try self.smt.strings.re.reStar(r0.id), .def_lit = r0.def_lit } };
        }
        if (std.mem.eql(u8, op, "re.+")) {
            if (args.len != 1) return error.ArityMismatch;
            const r0 = try self.evalRegex(args[0]);
            return .{ .reglan = .{ .id = try self.smt.strings.re.rePlus(r0.id), .def_lit = r0.def_lit } };
        }
        if (std.mem.eql(u8, op, "re.opt")) {
            if (args.len != 1) return error.ArityMismatch;
            const r0 = try self.evalRegex(args[0]);
            return .{ .reglan = .{ .id = try self.smt.strings.re.reOpt(r0.id), .def_lit = r0.def_lit } };
        }
        if (std.mem.eql(u8, op, "re.range")) {
            if (args.len != 2 or args[0] != .str_lit or args[1] != .str_lit) return error.ParseError;
            const lo_s = args[0].str_lit;
            const hi_s = args[1].str_lit;
            if (lo_s.len != 1 or hi_s.len != 1) return error.TypeMismatch;
            return .{ .reglan = .{ .id = try self.smt.strings.re.reRange(lo_s[0], hi_s[0]) } };
        }
        return null;
    }

    fn toWideBv(self: *SmtLibRunner, v: *const EvalVal) SmtLibError!struct { width: u8, node: bv_prop_mod.NodeId } {
        switch (v.*) {
            .bv_wide => |bw| return .{ .width = bw.width, .node = bw.node },
            .bv => |bw| {
                const b = bw.val;
                // Constant `.bv` (every AIG literal is `aig_false` or `aig_true`) promotes losslessly!
                var cval: u64 = 0;
                for (0..b.width) |bit| {
                    const al = b.bits[bit];
                    if (al == bv_mod.aig_true) {
                        cval |= (@as(u64, 1) << @intCast(bit));
                    } else if (al != bv_mod.aig_false) {
                        return error.UnsupportedTerm;
                    }
                }
                const nid = self.smt.bv_prop.bvConst(cval, b.width) catch return error.OutOfMemory;
                return .{ .width = b.width, .node = nid };
            },
            else => return error.TypeMismatch,
        }
    }

    fn tryEvalWideBvOp(self: *SmtLibRunner, op: []const u8, a_val: *const EvalVal, b_opt: ?*const EvalVal) SmtLibError!EvalVal {
        const wa = try self.toWideBv(a_val);
        const comb_def = if (b_opt) |bv| try self.combineDefLits(a_val.defLit(), bv.defLit()) else a_val.defLit();
        if (b_opt == null) {
            const nid = if (std.mem.eql(u8, op, "bvnot"))
                (self.smt.bv_prop.bvNot(wa.node) catch return error.OutOfMemory)
            else
                (self.smt.bv_prop.bvNeg(wa.node) catch return error.OutOfMemory);
            return .{ .bv_wide = .{ .width = wa.width, .node = nid, .def_lit = comb_def } };
        }
        const wb = try self.toWideBv(b_opt.?);
        if (std.mem.eql(u8, op, "concat")) {
            if (@as(u16, wa.width) + @as(u16, wb.width) > 128) return error.InvalidWidth;
            const nid = self.smt.bv_prop.bvConcat(wa.node, wb.node) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = wa.width + wb.width, .node = nid, .def_lit = comb_def } };
        }
        if (wa.width != wb.width) return error.WidthMismatch;
        if (std.mem.eql(u8, op, "bvadd")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvAdd(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsub")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSub(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvmul")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvMul(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvudiv")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvUdiv(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvurem")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvUrem(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsdiv")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSdiv(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsrem")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSrem(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsmod")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSmod(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvand")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvAnd(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvor")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvOr(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvxor")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvXor(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvshl")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvShl(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvlshr")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvLshr(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvashr")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvAshr(wa.node, wb.node) catch return error.OutOfMemory, .def_lit = comb_def } };

        const pred = if (std.mem.eql(u8, op, "bvult"))
            (self.smt.bv_prop.bvUlt(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvule"))
            (self.smt.bv_prop.bvUle(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvugt"))
            (self.smt.bv_prop.bvUgt(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvuge"))
            (self.smt.bv_prop.bvUge(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvslt"))
            (self.smt.bv_prop.bvSlt(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvsle"))
            (self.smt.bv_prop.bvSle(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvsgt"))
            (self.smt.bv_prop.bvSgt(wa.node, wb.node) catch return error.OutOfMemory)
        else if (std.mem.eql(u8, op, "bvsge"))
            (self.smt.bv_prop.bvSge(wa.node, wb.node) catch return error.OutOfMemory)
        else
            return error.UnsupportedTerm;
        const raw = try self.smt.mkBvPropPred(pred);
        return .{ .bool_ = (try self.combineDefLits(comb_def, raw)).? };
    }

    fn ensureAigBitLiaVar(self: *SmtLibRunner, al: bv_mod.AigLit) SmtLibError!u32 {
        if (self.aig_bit_to_lia_var.get(al)) |existing| return existing;

        self.smt.backtrackToRoot();
        const saved_scopes = self.smt.sat.scope_lits.items.len;
        self.smt.sat.scope_lits.items.len = 0;
        defer self.smt.sat.scope_lits.items.len = saved_scopes;

        try self.aig_bit_to_lia_var.ensureUnusedCapacity(self.allocator, 1);
        const sat_lit = try self.smt.blastBvPred(al);
        const b_var = try self.smt.newIntVar();
        const ge0 = try self.smt.mkLiaGe(&.{.{ .var_id = b_var, .coeff = 1 }}, 0);
        try self.smt.assertLit(ge0);
        const le1 = try self.smt.mkLiaLe(&.{.{ .var_id = b_var, .coeff = 1 }}, 1);
        try self.smt.assertLit(le1);
        const ge1 = try self.smt.mkLiaGe(&.{.{ .var_id = b_var, .coeff = 1 }}, 1);
        const le0 = try self.smt.mkLiaLe(&.{.{ .var_id = b_var, .coeff = 1 }}, 0);
        try self.smt.assertClause(&.{ sat.neg(sat_lit), ge1 });
        try self.smt.assertClause(&.{ sat_lit, le0 });

        self.aig_bit_to_lia_var.putAssumeCapacity(al, b_var);
        return b_var;
    }

    fn linearIntToLiaVar(self: *SmtLibRunner, li: *const LinearInt) SmtLibError!u32 {
        if (li.terms.items.len == 1 and li.terms.items[0].coeff == 1 and li.constant == 0) {
            return li.terms.items[0].var_id;
        }
        self.smt.backtrackToRoot();
        const saved_scopes = self.smt.sat.scope_lits.items.len;
        self.smt.sat.scope_lits.items.len = 0;
        defer self.smt.sat.scope_lits.items.len = saved_scopes;

        const pv = try self.smt.newIntVar();
        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.append(self.allocator, .{ .var_id = pv, .coeff = 1 });
        for (li.terms.items) |t| {
            const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
            try eq_terms.append(self.allocator, .{ .var_id = t.var_id, .coeff = nc });
        }
        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, li.constant);
        try self.smt.assertLit(eq_lit);
        return pv;
    }

    fn evalBv2Nat(self: *SmtLibRunner, arg: SExpr) SmtLibError!EvalVal {
        var av = try self.evalTerm(arg);
        defer av.deinit(self.allocator);
        switch (av) {
            .bv_wide => |bw| {
                if (bw.width > 127) return error.InvalidWidth;
                if (self.smt.bv_prop.nodes.items[bw.node].op == .const_) {
                    const raw = self.smt.bv_prop.nodes.items[bw.node].imm & bv_prop_mod.widthMask128(bw.width);
                    if (raw > @as(u128, @intCast(std.math.maxInt(i128)))) return error.Overflow;
                    return .{ .int = .{ .constant = @intCast(raw), .def_lit = bw.def_lit } };
                }
                const lv = try self.smt.mkBvProp2Nat(bw.node);
                var out = try self.liaVarToEvalInt(lv);
                errdefer out.deinit(self.allocator);
                try self.attachDefLit(&out, bw.def_lit);
                return out;
            },
            .bv => |bv_wrap| {
                const bval = bv_wrap.val;
                if (bval.isConst()) |cval| {
                    return .{ .int = .{ .constant = @intCast(cval), .def_lit = bv_wrap.def_lit } };
                }
                var out: LinearInt = .{ .def_lit = bv_wrap.def_lit };
                errdefer out.deinit(self.allocator);
                for (0..bval.width) |bit_k| {
                    const al = bval.bits[bit_k];
                    const weight: i128 = @as(i128, 1) << @intCast(bit_k);
                    if (al == bv_mod.aig_false) continue;
                    if (al == bv_mod.aig_true) {
                        out.constant = expr.checkedAdd(out.constant, weight) orelse return error.Overflow;
                        continue;
                    }
                    const b_var = try self.ensureAigBitLiaVar(al);
                    var single: LinearInt = .{};
                    defer single.deinit(self.allocator);
                    try single.terms.append(self.allocator, .{ .var_id = b_var, .coeff = 1 });
                    try out.addScaled(self.allocator, &single, weight);
                }
                return .{ .int = out };
            },
            else => return error.TypeMismatch,
        }
    }

    fn evalInt2Bv(self: *SmtLibRunner, w: u8, arg: SExpr) SmtLibError!EvalVal {
        var li = try self.evalInt(arg);
        defer li.deinit(self.allocator);

        if (li.isConst()) |ic| {
            const raw: u128 = @as(u128, @bitCast(ic)) & bv_prop_mod.widthMask128(w);
            if (w <= 64 and !self.opt_bv_word_prop) {
                return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvConst(w, @truncate(raw)), .def_lit = li.def_lit } };
            }
            const nid = self.smt.bv_prop.bvConst(raw, w) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = w, .node = nid, .def_lit = li.def_lit } };
        }

        if (w > 64 or self.opt_bv_word_prop) {
            if (w > 126) return error.InvalidWidth;
            const lv = try self.linearIntToLiaVar(&li);
            const nid = try self.smt.mkInt2BvProp(w, lv);
            return .{ .bv_wide = .{ .width = w, .node = nid, .def_lit = li.def_lit } };
        }

        // Exact `<= 64`-bit AIG + modular LIA bit coupling (`li == 2^w * q + sum 2^k * b_k`):
        self.smt.backtrackToRoot();
        const saved_scopes = self.smt.sat.scope_lits.items.len;
        self.smt.sat.scope_lits.items.len = 0;
        defer self.smt.sat.scope_lits.items.len = saved_scopes;

        const res_bv = try self.smt.bv.bvFresh(w);
        const q_var = try self.smt.newIntVar();
        const modulus: i128 = @as(i128, 1) << @intCast(w);

        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.appendSlice(self.allocator, li.terms.items);
        try eq_terms.append(self.allocator, .{ .var_id = q_var, .coeff = -modulus });
        for (0..w) |bit_k| {
            const b_var = try self.ensureAigBitLiaVar(res_bv.bits[bit_k]);
            const weight: i128 = @as(i128, 1) << @intCast(bit_k);
            try eq_terms.append(self.allocator, .{ .var_id = b_var, .coeff = -weight });
        }
        const rhs = expr.checkedSub(0, li.constant) orelse return error.Overflow;
        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, rhs);
        try self.smt.assertLit(eq_lit);
        return .{ .bv = .{ .val = res_bv, .def_lit = li.def_lit } };
    }

    fn tryEagerLinkSharedBvEq(self: *SmtLibRunner, a: bv_mod.BvVal, b: bv_mod.BvVal, eq_bv_lit: sat.Lit) SmtLibError!void {
        const ta = self.smt.findSharedBvTermByVal(a) orelse return;
        const tb = self.smt.findSharedBvTermByVal(b) orelse return;
        try self.smt.linkSharedBvEq(ta, tb, eq_bv_lit);
    }

    fn tryEagerLinkSharedBvPropEq(self: *SmtLibRunner, width: u8, na: bv_prop_mod.NodeId, nb: bv_prop_mod.NodeId, eq_bv_lit: sat.Lit) SmtLibError!void {
        const ta = self.smt.findSharedBvPropTermByNode(width, na) orelse return;
        const tb = self.smt.findSharedBvPropTermByNode(width, nb) orelse return;
        try self.smt.linkSharedBvPropEq(ta, tb, eq_bv_lit);
    }

    fn inferProvableArraySort(self: *const SmtLibRunner, s: SExpr) ?arrays_mod.ArraySortId {
        switch (s) {
            .str_lit => return null,
            .atom => |a| {
                var i = self.let_env.items.len;
                while (i > 0) {
                    i -= 1;
                    if (std.mem.eql(u8, self.let_env.items[i].name, a)) {
                        return if (self.let_env.items[i].val == .array) self.let_env.items[i].val.array.sort_id else null;
                    }
                }
                if (self.defined_funs.get(a)) |df_idx| {
                    const df = self.defined_fun_list.items[df_idx];
                    return if (df.params.len == 0 and df.ret_sort == .array) df.ret_sort.array else null;
                }
                if (self.funs.get(a)) |fidx| {
                    const decl = self.fun_list.items[fidx];
                    return if (decl.arg_sorts.len == 0 and decl.ret_sort == .array) decl.ret_sort.array else null;
                }
                return null;
            },
            .list => |items| {
                if (items.len == 0) return null;
                if (items[0] == .atom) {
                    const op = items[0].atom;
                    if (std.mem.eql(u8, op, "store") and items.len == 4 and !self.funs.contains("store") and !self.defined_funs.contains("store")) {
                        return self.inferProvableArraySort(items[1]);
                    }
                    if (std.mem.eql(u8, op, "ite") and items.len == 4) {
                        const t_as = self.inferProvableArraySort(items[2]) orelse return null;
                        const e_as = self.inferProvableArraySort(items[3]) orelse return null;
                        return if (t_as == e_as) t_as else null;
                    }
                    if (self.defined_funs.get(op)) |df_idx| {
                        const df = self.defined_fun_list.items[df_idx];
                        return if (df.ret_sort == .array) df.ret_sort.array else null;
                    }
                    if (self.funs.get(op)) |fidx| {
                        const decl = self.fun_list.items[fidx];
                        return if (decl.ret_sort == .array) decl.ret_sort.array else null;
                    }
                }
                return null;
            },
        }
    }

    fn isProvablyBvSExpr(self: *const SmtLibRunner, s: SExpr) bool {
        switch (s) {
            .str_lit => return false,
            .atom => |a| {
                if (a.len > 2 and a[0] == '#' and (a[1] == 'x' or a[1] == 'b')) return true;
                var i = self.let_env.items.len;
                while (i > 0) {
                    i -= 1;
                    if (std.mem.eql(u8, self.let_env.items[i].name, a)) {
                        return self.let_env.items[i].val == .bv or self.let_env.items[i].val == .bv_wide;
                    }
                }
                if (self.defined_funs.get(a)) |df_idx| {
                    const df = self.defined_fun_list.items[df_idx];
                    return df.params.len == 0 and df.ret_sort == .bv;
                }
                if (self.funs.get(a)) |fidx| {
                    const decl = self.fun_list.items[fidx];
                    return decl.arg_sorts.len == 0 and decl.ret_sort == .bv;
                }
                return false;
            },
            .list => |items| {
                if (items.len == 0) return false;
                if (items[0] == .atom) {
                    const op = items[0].atom;
                    if (std.mem.eql(u8, op, "_") and items.len == 3 and items[1] == .atom and std.mem.startsWith(u8, items[1].atom, "bv")) return true;
                    if (std.mem.eql(u8, op, "bvnot") or std.mem.eql(u8, op, "bvneg") or
                        std.mem.eql(u8, op, "bvadd") or std.mem.eql(u8, op, "bvsub") or std.mem.eql(u8, op, "bvmul") or
                        std.mem.eql(u8, op, "bvand") or std.mem.eql(u8, op, "bvor") or std.mem.eql(u8, op, "bvxor") or
                        std.mem.eql(u8, op, "bvshl") or std.mem.eql(u8, op, "bvlshr") or std.mem.eql(u8, op, "bvashr") or
                        std.mem.eql(u8, op, "bvudiv") or std.mem.eql(u8, op, "bvurem") or
                        std.mem.eql(u8, op, "bvsdiv") or std.mem.eql(u8, op, "bvsrem") or std.mem.eql(u8, op, "bvsmod") or
                        std.mem.eql(u8, op, "concat"))
                    {
                        return true;
                    }
                    if (std.mem.eql(u8, op, "select") and items.len == 3 and !self.funs.contains("select") and !self.defined_funs.contains("select")) {
                        if (self.inferProvableArraySort(items[1])) |asid| {
                            const spec = self.smt.arrays.sortInfo(asid).spec;
                            return spec.elem_kind == .bv or spec.elem_kind == .bv_prop;
                        }
                        // Also recognize `(select ((as const (Array _ (_ BitVec _))) ...) _)`:
                        if (items[1] == .list and items[1].list.len == 2 and items[1].list[0] == .list) {
                            const head = items[1].list[0].list;
                            if (head.len == 3 and head[0] == .atom and std.mem.eql(u8, head[0].atom, "as") and
                                head[1] == .atom and std.mem.eql(u8, head[1].atom, "const") and
                                head[2] == .list and head[2].list.len == 3 and head[2].list[0] == .atom and
                                std.mem.eql(u8, head[2].list[0].atom, "Array"))
                            {
                                const elem_s = head[2].list[2];
                                if (elem_s == .list and elem_s.list.len == 3 and elem_s.list[0] == .atom and
                                    std.mem.eql(u8, elem_s.list[0].atom, "_") and elem_s.list[1] == .atom and
                                    std.mem.eql(u8, elem_s.list[1].atom, "BitVec"))
                                {
                                    return true;
                                }
                            }
                        }
                    }
                    if (std.mem.eql(u8, op, "ite") and items.len == 4) {
                        return self.isProvablyBvSExpr(items[2]) and self.isProvablyBvSExpr(items[3]);
                    }
                    if (self.defined_funs.get(op)) |df_idx| {
                        return self.defined_fun_list.items[df_idx].ret_sort == .bv;
                    }
                    if (self.funs.get(op)) |fidx| {
                        return self.fun_list.items[fidx].ret_sort == .bv;
                    }
                } else if (items[0] == .list) {
                    const idx = items[0].list;
                    if (idx.len >= 2 and idx[0] == .atom and std.mem.eql(u8, idx[0].atom, "_") and idx[1] == .atom) {
                        const iop = idx[1].atom;
                        if (std.mem.eql(u8, iop, "extract") or std.mem.eql(u8, iop, "zero_extend") or
                            std.mem.eql(u8, iop, "sign_extend") or std.mem.eql(u8, iop, "int2bv"))
                        {
                            return true;
                        }
                    }
                }
                return false;
            },
        }
    }

    fn internBvSimpLeafFromEvalVal(self: *SmtLibRunner, v: *const EvalVal) SmtLibError!bv_simp_mod.BvExprId {
        switch (v.*) {
            .bv => |bw| {
                if (bw.simp_id) |sid| return sid;
                // Check if `bw.val` is already a pure AIG constant:
                var is_const = true;
                var cval: u128 = 0;
                for (0..bw.val.width) |bit| {
                    const al = bw.val.bits[bit];
                    if (al == bv_mod.aig_true) {
                        cval |= (@as(u128, 1) << @intCast(bit));
                    } else if (al != bv_mod.aig_false) {
                        is_const = false;
                        break;
                    }
                }
                if (is_const) return self.bv_simp.mkConst(bw.val.width, cval);
                for (self.bv_simp_leaves.items, 0..) |lf, idx| {
                    if (lf == .aig and bv_mod.BvVal.eqlBits(lf.aig, bw.val)) {
                        return self.bv_simp.mkVar(bw.val.width, @intCast(idx));
                    }
                }
                const lid: u32 = @intCast(self.bv_simp_leaves.items.len);
                try self.bv_simp_leaves.append(self.allocator, .{ .aig = bw.val });
                errdefer _ = self.bv_simp_leaves.pop();
                return self.bv_simp.mkVar(bw.val.width, lid);
            },
            .bv_wide => |bww| {
                if (bww.simp_id) |sid| return sid;
                const key: u64 = (@as(u64, bww.width) << 32) | @as(u64, bww.node);
                if (self.bv_simp_prop_leaf_map.get(key)) |existing| return existing;
                const lid: u32 = @intCast(self.bv_simp_leaves.items.len);
                try self.bv_simp_leaves.append(self.allocator, .{ .prop = .{ .width = bww.width, .node = bww.node } });
                errdefer _ = self.bv_simp_leaves.pop();
                const eid = try self.bv_simp.mkVar(bww.width, lid);
                try self.bv_simp_prop_leaf_map.put(self.allocator, key, eid);
                return eid;
            },
            else => return error.TypeMismatch,
        }
    }

    const SimplifiedBvRes = struct {
        id: bv_simp_mod.BvExprId,
        def_lit: ?sat.Lit = null,
    };

    fn evalBvSExpr(self: *SmtLibRunner, s: SExpr) SmtLibError!SimplifiedBvRes {
        switch (s) {
            .str_lit => return error.TypeMismatch,
            .atom => |a| {
                // Parse `#x...` and `#b...` directly into `BvSimplifier` constants (zero AIG/BvProp allocation!).
                if (a.len > 2 and a[0] == '#' and a[1] == 'x') {
                    const hex = a[2..];
                    const w_u16: u16 = @intCast(hex.len * 4);
                    if (w_u16 == 0 or w_u16 > 128) return error.InvalidWidth;
                    const val = std.fmt.parseInt(u128, hex, 16) catch return error.ParseError;
                    return .{ .id = try self.bv_simp.mkConst(@intCast(w_u16), val) };
                }
                if (a.len > 2 and a[0] == '#' and a[1] == 'b') {
                    const bits = a[2..];
                    if (bits.len == 0 or bits.len > 128) return error.InvalidWidth;
                    const val = std.fmt.parseInt(u128, bits, 2) catch return error.ParseError;
                    return .{ .id = try self.bv_simp.mkConst(@intCast(bits.len), val) };
                }
                // Check `let` bindings first (preserves `simp_id` across shared `let` expressions!):
                var i = self.let_env.items.len;
                while (i > 0) {
                    i -= 1;
                    if (std.mem.eql(u8, self.let_env.items[i].name, a)) {
                        const bv_v = &self.let_env.items[i].val;
                        return .{ .id = try self.internBvSimpLeafFromEvalVal(bv_v), .def_lit = bv_v.defLit() };
                    }
                }
                var v = try self.evalTerm(s);
                defer v.deinit(self.allocator);
                return .{ .id = try self.internBvSimpLeafFromEvalVal(&v), .def_lit = v.defLit() };
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;
                // Indexed BV literal `(_ bv<val> <w>)`:
                if (items[0] == .atom and std.mem.eql(u8, items[0].atom, "_") and
                    items.len == 3 and items[1] == .atom and items[2] == .atom and
                    std.mem.startsWith(u8, items[1].atom, "bv"))
                {
                    const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                    if (w == 0 or w > 128) return error.InvalidWidth;
                    const val = std.fmt.parseInt(u128, items[1].atom[2..], 10) catch return error.ParseError;
                    return .{ .id = try self.bv_simp.mkConst(w, val) };
                }
                // Indexed BV slicing/extension `((_ extract hi lo) e)`, `((_ zero_extend k) e)`, `((_ sign_extend k) e)`:
                if (items[0] == .list) {
                    const idx = items[0].list;
                    if (idx.len >= 3 and idx[0] == .atom and std.mem.eql(u8, idx[0].atom, "_") and idx[1] == .atom) {
                        const iop = idx[1].atom;
                        const iargs = items[1..];
                        if (std.mem.eql(u8, iop, "extract")) {
                            if (idx.len != 4 or iargs.len != 1 or idx[2] != .atom or idx[3] != .atom) return error.ParseError;
                            const hi = std.fmt.parseInt(u8, idx[2].atom, 10) catch return error.ParseError;
                            const lo = std.fmt.parseInt(u8, idx[3].atom, 10) catch return error.ParseError;
                            const sub = try self.evalBvSExpr(iargs[0]);
                            const w = self.bv_simp.widthOf(sub.id);
                            if (hi < lo or hi >= w) return error.InvalidExtract;
                            return .{ .id = try self.bv_simp.mkExtract(sub.id, hi, lo), .def_lit = sub.def_lit };
                        }
                        if (std.mem.eql(u8, iop, "zero_extend")) {
                            if (idx.len != 3 or iargs.len != 1 or idx[2] != .atom) return error.ParseError;
                            const extra = std.fmt.parseInt(u8, idx[2].atom, 10) catch return error.ParseError;
                            const sub = try self.evalBvSExpr(iargs[0]);
                            const w = self.bv_simp.widthOf(sub.id);
                            if (@as(u16, w) + @as(u16, extra) > 128) return error.InvalidWidth;
                            return .{ .id = try self.bv_simp.mkZeroExtend(sub.id, extra), .def_lit = sub.def_lit };
                        }
                        if (std.mem.eql(u8, iop, "sign_extend")) {
                            if (idx.len != 3 or iargs.len != 1 or idx[2] != .atom) return error.ParseError;
                            const extra = std.fmt.parseInt(u8, idx[2].atom, 10) catch return error.ParseError;
                            const sub = try self.evalBvSExpr(iargs[0]);
                            const w = self.bv_simp.widthOf(sub.id);
                            if (@as(u16, w) + @as(u16, extra) > 128) return error.InvalidWidth;
                            return .{ .id = try self.bv_simp.mkSignExtend(sub.id, extra), .def_lit = sub.def_lit };
                        }
                    }
                    var v = try self.evalTerm(s);
                    defer v.deinit(self.allocator);
                    return .{ .id = try self.internBvSimpLeafFromEvalVal(&v), .def_lit = v.defLit() };
                }

                const op = items[0].atom;
                const args = items[1..];
                if (std.mem.eql(u8, op, "bvnot") or std.mem.eql(u8, op, "bvneg")) {
                    if (args.len != 1) return error.ArityMismatch;
                    const sub = try self.evalBvSExpr(args[0]);
                    const sid = if (std.mem.eql(u8, op, "bvnot"))
                        try self.bv_simp.mkNot(sub.id)
                    else
                        try self.bv_simp.mkNeg(sub.id);
                    return .{ .id = sid, .def_lit = sub.def_lit };
                }
                if (std.mem.eql(u8, op, "concat") or
                    std.mem.eql(u8, op, "bvadd") or std.mem.eql(u8, op, "bvsub") or std.mem.eql(u8, op, "bvmul") or
                    std.mem.eql(u8, op, "bvudiv") or std.mem.eql(u8, op, "bvurem") or
                    std.mem.eql(u8, op, "bvsdiv") or std.mem.eql(u8, op, "bvsrem") or std.mem.eql(u8, op, "bvsmod") or
                    std.mem.eql(u8, op, "bvand") or std.mem.eql(u8, op, "bvor") or std.mem.eql(u8, op, "bvxor") or
                    std.mem.eql(u8, op, "bvshl") or std.mem.eql(u8, op, "bvlshr") or std.mem.eql(u8, op, "bvashr"))
                {
                    if (args.len != 2) return error.ArityMismatch;
                    const r0 = try self.evalBvSExpr(args[0]);
                    const r1 = try self.evalBvSExpr(args[1]);
                    const comb_def = try self.combineDefLits(r0.def_lit, r1.def_lit);
                    const w0 = self.bv_simp.widthOf(r0.id);
                    const w1 = self.bv_simp.widthOf(r1.id);
                    if (std.mem.eql(u8, op, "concat")) {
                        if (@as(u16, w0) + @as(u16, w1) > 128) return error.InvalidWidth;
                        return .{ .id = try self.bv_simp.mkConcat(r0.id, r1.id), .def_lit = comb_def };
                    }
                    if (w0 != w1) return error.WidthMismatch;
                    const sid = if (std.mem.eql(u8, op, "bvadd"))
                        try self.bv_simp.mkAdd(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvsub"))
                        try self.bv_simp.mkSub(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvmul"))
                        try self.bv_simp.mkMul(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvand"))
                        try self.bv_simp.mkAnd(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvor"))
                        try self.bv_simp.mkOr(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvxor"))
                        try self.bv_simp.mkXor(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvshl"))
                        try self.bv_simp.mkShl(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvlshr"))
                        try self.bv_simp.mkLshr(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvashr"))
                        try self.bv_simp.mkAshr(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvudiv"))
                        try self.bv_simp.mkUdiv(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvurem"))
                        try self.bv_simp.mkUrem(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvsdiv"))
                        try self.bv_simp.mkSdiv(r0.id, r1.id)
                    else if (std.mem.eql(u8, op, "bvsrem"))
                        try self.bv_simp.mkSrem(r0.id, r1.id)
                    else
                        try self.bv_simp.mkSmod(r0.id, r1.id);
                    return .{ .id = sid, .def_lit = comb_def };
                }

                if (std.mem.eql(u8, op, "select") and args.len == 2 and !self.funs.contains("select") and !self.defined_funs.contains("select")) {
                    return self.evalBvArraySelectSimp(args);
                }
                // Fallback for UFs (`f(x)`), `ite`, `let`, `define-fun`, `int2bv`, etc.:
                var v = try self.evalTerm(s);
                defer v.deinit(self.allocator);
                return .{ .id = try self.internBvSimpLeafFromEvalVal(&v), .def_lit = v.defLit() };
            },
        }
    }

    fn canLowerBvExprToAig(self: *const SmtLibRunner, id: bv_simp_mod.BvExprId) bool {
        if (self.opt_bv_word_prop) return false;
        const nd = self.bv_simp.nodes.items[id];
        if (nd.width > 64) return false;
        return switch (nd.op) {
            .const_ => true,
            .var_ => |vid| self.bv_simp_leaves.items[vid] == .aig,
            .bvnot, .bvneg => |a| self.canLowerBvExprToAig(a),
            .bvadd, .bvsub, .bvmul, .bvand, .bvor, .bvxor, .bvshl, .bvlshr, .bvashr, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod, .concat, .bveq, .bvult, .bvule, .bvslt, .bvsle => |p| self.canLowerBvExprToAig(p[0]) and self.canLowerBvExprToAig(p[1]),
            .extract => |e| self.canLowerBvExprToAig(e.arg),
            .zero_extend, .sign_extend => |e| self.canLowerBvExprToAig(e.arg),
            .ite => |it| self.canLowerBvExprToAig(it.cond) and self.canLowerBvExprToAig(it.then_e) and self.canLowerBvExprToAig(it.else_e),
        };
    }

    fn aigBitToBvVal(bit: bv_mod.AigLit) bv_mod.BvVal {
        var v: bv_mod.BvVal = .{ .width = 1 };
        v.bits[0] = bit;
        return v;
    }

    fn lowerBvExprToAig(self: *SmtLibRunner, id: bv_simp_mod.BvExprId) SmtLibError!bv_mod.BvVal {
        if (self.bv_simp_aig_cache.get(id)) |cached| return cached;
        const nd = self.bv_simp.nodes.items[id];
        const res: bv_mod.BvVal = switch (nd.op) {
            .const_ => |c| try bv_mod.BvBuilder.bvConst(nd.width, @truncate(c)),
            .var_ => |vid| self.bv_simp_leaves.items[vid].aig,
            .bvnot => |a| self.smt.bv.bvNot(try self.lowerBvExprToAig(a)),
            .bvneg => |a| try self.smt.bv.bvNeg(try self.lowerBvExprToAig(a)),
            .bvadd => |p| try self.smt.bv.bvAdd(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvsub => |p| try self.smt.bv.bvSub(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvmul => |p| try self.smt.bv.bvMul(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvand => |p| try self.smt.bv.bvAnd(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvor => |p| try self.smt.bv.bvOr(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvxor => |p| try self.smt.bv.bvXor(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvshl => |p| try self.smt.bv.bvShl(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvlshr => |p| try self.smt.bv.bvLshr(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvashr => |p| try self.smt.bv.bvAshr(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvudiv => |p| try self.smt.bv.bvUdiv(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvurem => |p| try self.smt.bv.bvUrem(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvsdiv => |p| try self.smt.bv.bvSdiv(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvsrem => |p| try self.smt.bv.bvSrem(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .bvsmod => |p| try self.smt.bv.bvSmod(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .concat => |p| try bv_mod.BvBuilder.bvConcat(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
            .extract => |e| try bv_mod.BvBuilder.bvExtract(try self.lowerBvExprToAig(e.arg), e.hi, e.lo),
            .zero_extend => |e| try bv_mod.BvBuilder.bvZeroExt(try self.lowerBvExprToAig(e.arg), e.extra),
            .sign_extend => |e| try bv_mod.BvBuilder.bvSignExt(try self.lowerBvExprToAig(e.arg), e.extra),
            .bveq => |p| aigBitToBvVal(try self.smt.bv.bvEq(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1]))),
            .bvult => |p| aigBitToBvVal(try self.smt.bv.bvUlt(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1]))),
            .bvule => |p| aigBitToBvVal(try self.smt.bv.bvUle(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1]))),
            .bvslt => |p| aigBitToBvVal(try self.smt.bv.bvSlt(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1]))),
            .bvsle => |p| aigBitToBvVal(try self.smt.bv.bvSle(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1]))),
            .ite => |it| blk: {
                const c = try self.lowerBvExprToAig(it.cond);
                const t = try self.lowerBvExprToAig(it.then_e);
                const e = try self.lowerBvExprToAig(it.else_e);
                break :blk try self.smt.bv.bvIte(c.bits[0], t, e);
            },
        };
        try self.bv_simp_aig_cache.put(self.allocator, id, res);
        return res;
    }

    fn lowerBvExprToProp(self: *SmtLibRunner, id: bv_simp_mod.BvExprId) SmtLibError!bv_prop_mod.NodeId {
        if (self.bv_simp_prop_cache.get(id)) |cached| return cached;
        const nd = self.bv_simp.nodes.items[id];
        const res: bv_prop_mod.NodeId = switch (nd.op) {
            .const_ => |c| self.smt.bv_prop.bvConst(c, nd.width) catch return error.OutOfMemory,
            .var_ => |vid| switch (self.bv_simp_leaves.items[vid]) {
                .prop => |pl| pl.node,
                .aig => |al| blk: {
                    const tmp: EvalVal = .{ .bv = .{ .val = al } };
                    const wb = try self.toWideBv(&tmp);
                    break :blk wb.node;
                },
            },
            .bvnot => |a| self.smt.bv_prop.bvNot(try self.lowerBvExprToProp(a)) catch return error.OutOfMemory,
            .bvneg => |a| self.smt.bv_prop.bvNeg(try self.lowerBvExprToProp(a)) catch return error.OutOfMemory,
            .bvadd => |p| self.smt.bv_prop.bvAdd(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvsub => |p| self.smt.bv_prop.bvSub(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvmul => |p| self.smt.bv_prop.bvMul(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvand => |p| self.smt.bv_prop.bvAnd(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvor => |p| self.smt.bv_prop.bvOr(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvxor => |p| self.smt.bv_prop.bvXor(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvshl => |p| self.smt.bv_prop.bvShl(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvlshr => |p| self.smt.bv_prop.bvLshr(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvashr => |p| self.smt.bv_prop.bvAshr(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvudiv => |p| self.smt.bv_prop.bvUdiv(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvurem => |p| self.smt.bv_prop.bvUrem(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvsdiv => |p| self.smt.bv_prop.bvSdiv(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvsrem => |p| self.smt.bv_prop.bvSrem(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvsmod => |p| self.smt.bv_prop.bvSmod(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .concat => |p| self.smt.bv_prop.bvConcat(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .extract => |e| self.smt.bv_prop.bvExtract(try self.lowerBvExprToProp(e.arg), e.hi, e.lo) catch return error.OutOfMemory,
            .zero_extend => |e| self.smt.bv_prop.bvZext(try self.lowerBvExprToProp(e.arg), e.extra) catch return error.OutOfMemory,
            .sign_extend => |e| self.smt.bv_prop.bvSext(try self.lowerBvExprToProp(e.arg), e.extra) catch return error.OutOfMemory,
            .bveq => |p| self.smt.bv_prop.bvEq(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvult => |p| self.smt.bv_prop.bvUlt(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvule => |p| self.smt.bv_prop.bvUle(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvslt => |p| self.smt.bv_prop.bvSlt(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .bvsle => |p| self.smt.bv_prop.bvSle(try self.lowerBvExprToProp(p[0]), try self.lowerBvExprToProp(p[1])) catch return error.OutOfMemory,
            .ite => return error.UnsupportedTerm,
        };
        try self.bv_simp_prop_cache.put(self.allocator, id, res);
        return res;
    }

    fn lowerBvExprToEvalVal(self: *SmtLibRunner, id: bv_simp_mod.BvExprId, def_lit: ?sat.Lit) SmtLibError!EvalVal {
        const w = self.bv_simp.widthOf(id);
        if (self.canLowerBvExprToAig(id)) {
            return .{ .bv = .{ .val = try self.lowerBvExprToAig(id), .simp_id = id, .def_lit = def_lit } };
        }
        const nid = try self.lowerBvExprToProp(id);
        return .{ .bv_wide = .{ .width = w, .node = nid, .simp_id = id, .def_lit = def_lit } };
    }

    fn evalSimplifiedBvEq(self: *SmtLibRunner, sa: SExpr, sb: SExpr, negate: bool) SmtLibError!sat.Lit {
        const ra = try self.evalBvSExpr(sa);
        const rb = try self.evalBvSExpr(sb);
        const comb_def = try self.combineDefLits(ra.def_lit, rb.def_lit);
        if (self.bv_simp.widthOf(ra.id) != self.bv_simp.widthOf(rb.id)) return error.WidthMismatch;
        const eq_id = try self.bv_simp.mkEq(ra.id, rb.id);
        if (self.bv_simp.isConst(eq_id)) |cv| {
            const raw = if (((cv & 1) != 0) != negate) self.true_lit else sat.neg(self.true_lit);
            return (try self.combineDefLits(comb_def, raw)).?;
        }
        const lhs_id, const rhs_id = switch (self.bv_simp.nodes.items[eq_id].op) {
            .bveq => |p| .{ p[0], p[1] },
            else => .{ ra.id, rb.id },
        };
        var va = try self.lowerBvExprToEvalVal(lhs_id, null);
        defer va.deinit(self.allocator);
        var vb = try self.lowerBvExprToEvalVal(rhs_id, null);
        defer vb.deinit(self.allocator);
        const eq_lit = try self.evalEqPair(&va, &vb);
        const raw = if (negate) sat.neg(eq_lit) else eq_lit;
        return (try self.combineDefLits(comb_def, raw)).?;
    }

    fn evalSimplifiedBinaryBvOp(self: *SmtLibRunner, op: []const u8, sa: SExpr, sb: SExpr) SmtLibError!EvalVal {
        const r0 = try self.evalBvSExpr(sa);
        const r1 = try self.evalBvSExpr(sb);
        const comb_def = try self.combineDefLits(r0.def_lit, r1.def_lit);
        const w0 = self.bv_simp.widthOf(r0.id);
        const w1 = self.bv_simp.widthOf(r1.id);
        if (std.mem.eql(u8, op, "concat")) {
            if (@as(u16, w0) + @as(u16, w1) > 128) return error.InvalidWidth;
            const sid = try self.bv_simp.mkConcat(r0.id, r1.id);
            return self.lowerBvExprToEvalVal(sid, comb_def);
        }
        if (w0 != w1) return error.WidthMismatch;

        // Value ops:
        const val_sid: ?bv_simp_mod.BvExprId = if (std.mem.eql(u8, op, "bvadd"))
            try self.bv_simp.mkAdd(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvsub"))
            try self.bv_simp.mkSub(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvmul"))
            try self.bv_simp.mkMul(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvand"))
            try self.bv_simp.mkAnd(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvor"))
            try self.bv_simp.mkOr(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvxor"))
            try self.bv_simp.mkXor(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvshl"))
            try self.bv_simp.mkShl(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvlshr"))
            try self.bv_simp.mkLshr(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvashr"))
            try self.bv_simp.mkAshr(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvudiv"))
            try self.bv_simp.mkUdiv(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvurem"))
            try self.bv_simp.mkUrem(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvsdiv"))
            try self.bv_simp.mkSdiv(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvsrem"))
            try self.bv_simp.mkSrem(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvsmod"))
            try self.bv_simp.mkSmod(r0.id, r1.id)
        else
            null;

        if (val_sid) |sid| {
            return self.lowerBvExprToEvalVal(sid, comb_def);
        }

        // Predicate ops (`bvult`/`bvule`/`bvugt`/`bvuge`/`bvslt`/`bvsle`/`bvsgt`/`bvsge`):
        const pred_id: bv_simp_mod.BvExprId = if (std.mem.eql(u8, op, "bvult"))
            try self.bv_simp.mkUlt(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvule"))
            try self.bv_simp.mkUle(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvugt"))
            try self.bv_simp.mkUlt(r1.id, r0.id)
        else if (std.mem.eql(u8, op, "bvuge"))
            try self.bv_simp.mkUle(r1.id, r0.id)
        else if (std.mem.eql(u8, op, "bvslt"))
            try self.bv_simp.mkSlt(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvsle"))
            try self.bv_simp.mkSle(r0.id, r1.id)
        else if (std.mem.eql(u8, op, "bvsgt"))
            try self.bv_simp.mkSlt(r1.id, r0.id)
        else if (std.mem.eql(u8, op, "bvsge"))
            try self.bv_simp.mkSle(r1.id, r0.id)
        else
            return error.UnsupportedTerm;

        if (self.bv_simp.isConst(pred_id)) |cv| {
            const raw = if ((cv & 1) != 0) self.true_lit else sat.neg(self.true_lit);
            return .{ .bool_ = (try self.combineDefLits(comb_def, raw)).? };
        }

        const raw_pred: sat.Lit = if (self.canLowerBvExprToAig(pred_id)) blk: {
            const pnode = self.bv_simp.nodes.items[pred_id].op;
            const aig_lit: bv_mod.AigLit = switch (pnode) {
                .bvult => |p| try self.smt.bv.bvUlt(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
                .bvule => |p| try self.smt.bv.bvUle(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
                .bvslt => |p| try self.smt.bv.bvSlt(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
                .bvsle => |p| try self.smt.bv.bvSle(try self.lowerBvExprToAig(p[0]), try self.lowerBvExprToAig(p[1])),
                else => unreachable,
            };
            break :blk try self.smt.blastBvPred(aig_lit);
        } else blk: {
            const pnode = try self.lowerBvExprToProp(pred_id);
            break :blk try self.smt.mkBvPropPred(pnode);
        };
        return .{ .bool_ = (try self.combineDefLits(comb_def, raw_pred)).? };
    }

    fn tryEvalBvOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!?EvalVal {
        if (std.mem.eql(u8, op, "bv2nat") or std.mem.eql(u8, op, "bv2int")) {
            if (args.len != 1) return error.ArityMismatch;
            return try self.evalBv2Nat(args[0]);
        }
        const is_unary = std.mem.eql(u8, op, "bvnot") or std.mem.eql(u8, op, "bvneg");
        const is_bin = std.mem.eql(u8, op, "concat") or
            std.mem.eql(u8, op, "bvadd") or std.mem.eql(u8, op, "bvsub") or std.mem.eql(u8, op, "bvmul") or
            std.mem.eql(u8, op, "bvudiv") or std.mem.eql(u8, op, "bvurem") or
            std.mem.eql(u8, op, "bvsdiv") or std.mem.eql(u8, op, "bvsrem") or std.mem.eql(u8, op, "bvsmod") or
            std.mem.eql(u8, op, "bvand") or std.mem.eql(u8, op, "bvor") or std.mem.eql(u8, op, "bvxor") or
            std.mem.eql(u8, op, "bvshl") or std.mem.eql(u8, op, "bvlshr") or std.mem.eql(u8, op, "bvashr") or
            std.mem.eql(u8, op, "bvult") or std.mem.eql(u8, op, "bvule") or std.mem.eql(u8, op, "bvugt") or std.mem.eql(u8, op, "bvuge") or
            std.mem.eql(u8, op, "bvslt") or std.mem.eql(u8, op, "bvsle") or std.mem.eql(u8, op, "bvsgt") or std.mem.eql(u8, op, "bvsge");
        if (!is_unary and !is_bin) return null;

        if (is_unary) {
            if (args.len != 1) return error.ArityMismatch;
            if (self.enable_bv_simplify) {
                const sub = try self.evalBvSExpr(args[0]);
                const sid = if (std.mem.eql(u8, op, "bvnot"))
                    try self.bv_simp.mkNot(sub.id)
                else
                    try self.bv_simp.mkNeg(sub.id);
                return try self.lowerBvExprToEvalVal(sid, sub.def_lit);
            }
            var a0 = try self.evalTerm(args[0]);
            defer a0.deinit(self.allocator);
            if (a0 == .bv_wide) return try self.tryEvalWideBvOp(op, &a0, null);
            if (a0 != .bv) return error.TypeMismatch;
            if (std.mem.eql(u8, op, "bvnot")) return .{ .bv = .{ .val = self.smt.bv.bvNot(a0.bv.val), .def_lit = a0.bv.def_lit } };
            return .{ .bv = .{ .val = try self.smt.bv.bvNeg(a0.bv.val), .def_lit = a0.bv.def_lit } };
        }

        if (args.len != 2) return error.ArityMismatch;
        if (self.enable_bv_simplify) {
            return try self.evalSimplifiedBinaryBvOp(op, args[0], args[1]);
        }
        var a0 = try self.evalTerm(args[0]);
        defer a0.deinit(self.allocator);
        var a1 = try self.evalTerm(args[1]);
        defer a1.deinit(self.allocator);
        if (a0 == .bv_wide or a1 == .bv_wide or
            (std.mem.eql(u8, op, "concat") and a0 == .bv and a1 == .bv and @as(u16, a0.bv.val.width) + @as(u16, a1.bv.val.width) > 64))
        {
            return try self.tryEvalWideBvOp(op, &a0, &a1);
        }
        if (a0 != .bv or a1 != .bv) return error.TypeMismatch;
        const comb_def = try self.combineDefLits(a0.bv.def_lit, a1.bv.def_lit);
        const x = a0.bv.val;
        const y = a1.bv.val;
        if (std.mem.eql(u8, op, "concat")) return .{ .bv = .{ .val = try bv_mod.BvBuilder.bvConcat(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvadd")) return .{ .bv = .{ .val = try self.smt.bv.bvAdd(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsub")) return .{ .bv = .{ .val = try self.smt.bv.bvSub(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvmul")) return .{ .bv = .{ .val = try self.smt.bv.bvMul(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvudiv")) return .{ .bv = .{ .val = try self.smt.bv.bvUdiv(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvurem")) return .{ .bv = .{ .val = try self.smt.bv.bvUrem(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsdiv")) return .{ .bv = .{ .val = try self.smt.bv.bvSdiv(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsrem")) return .{ .bv = .{ .val = try self.smt.bv.bvSrem(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvsmod")) return .{ .bv = .{ .val = try self.smt.bv.bvSmod(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvand")) return .{ .bv = .{ .val = try self.smt.bv.bvAnd(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvor")) return .{ .bv = .{ .val = try self.smt.bv.bvOr(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvxor")) return .{ .bv = .{ .val = try self.smt.bv.bvXor(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvshl")) return .{ .bv = .{ .val = try self.smt.bv.bvShl(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvlshr")) return .{ .bv = .{ .val = try self.smt.bv.bvLshr(x, y), .def_lit = comb_def } };
        if (std.mem.eql(u8, op, "bvashr")) return .{ .bv = .{ .val = try self.smt.bv.bvAshr(x, y), .def_lit = comb_def } };
        const raw_pred: sat.Lit = if (std.mem.eql(u8, op, "bvult"))
            try self.smt.blastBvPred(try self.smt.bv.bvUlt(x, y))
        else if (std.mem.eql(u8, op, "bvule"))
            try self.smt.blastBvPred(try self.smt.bv.bvUle(x, y))
        else if (std.mem.eql(u8, op, "bvugt"))
            try self.smt.blastBvPred(try self.smt.bv.bvUgt(x, y))
        else if (std.mem.eql(u8, op, "bvuge"))
            try self.smt.blastBvPred(try self.smt.bv.bvUge(x, y))
        else if (std.mem.eql(u8, op, "bvslt"))
            try self.smt.blastBvPred(try self.smt.bv.bvSlt(x, y))
        else if (std.mem.eql(u8, op, "bvsle"))
            try self.smt.blastBvPred(try self.smt.bv.bvSle(x, y))
        else if (std.mem.eql(u8, op, "bvsgt"))
            try self.smt.blastBvPred(try self.smt.bv.bvSgt(x, y))
        else if (std.mem.eql(u8, op, "bvsge"))
            try self.smt.blastBvPred(try self.smt.bv.bvSle(y, x))
        else
            return null;
        return .{ .bool_ = (try self.combineDefLits(comb_def, raw_pred)).? };
    }

    fn evalUfApp(self: *SmtLibRunner, fidx: usize, args: []const SExpr) SmtLibError!EvalVal {
        const decl = self.fun_list.items[fidx];
        if (args.len != decl.arg_sorts.len) return error.ArityMismatch;

        switch (decl.dt_role) {
            .tester => |t| {
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .datatype or av.datatype.sort_id != t.dt_id) return error.TypeMismatch;
                const raw = try self.smt.mkDtTester(t.dt_id, t.ctor_idx, av.datatype.term);
                return .{ .bool_ = (try self.combineDefLits(av.defLit(), raw)).? };
            },
            .selector => |s| {
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .datatype or av.datatype.sort_id != s.dt_id) return error.TypeMismatch;
                const sel_t = try self.smt.mkDtSelect(s.dt_id, s.ctor_idx, s.field_idx, av.datatype.term);
                var out = try self.dtFieldTermToVal(sel_t, decl.ret_sort);
                errdefer out.deinit(self.allocator);
                try self.attachDefLit(&out, av.defLit());
                return out;
            },
            .ctor => |c| {
                const euf_args = try self.allocator.alloc(euf_mod.TermId, args.len);
                defer self.allocator.free(euf_args);
                var comb_def: ?sat.Lit = null;
                for (args, decl.arg_sorts, 0..) |arg, expected_sort, idx| {
                    var v = try self.evalTerm(arg);
                    defer v.deinit(self.allocator);
                    if (!v.sortOf().eql(expected_sort)) return error.TypeMismatch;
                    comb_def = try self.combineDefLits(comb_def, v.defLit());
                    euf_args[idx] = try self.valToDtFieldTerm(&v);
                }
                const ctor_t = try self.smt.mkDtConstruct(c.dt_id, c.ctor_idx, euf_args);
                return .{ .datatype = .{ .sort_id = c.dt_id, .term = ctor_t, .def_lit = comb_def } };
            },
            .none => {},
        }

        const euf_args = try self.allocator.alloc(euf_mod.TermId, args.len);
        defer self.allocator.free(euf_args);

        var comb_def: ?sat.Lit = null;
        for (args, decl.arg_sorts, 0..) |arg, expected_sort, idx| {
            var v = try self.evalTerm(arg);
            defer v.deinit(self.allocator);
            if (!v.sortOf().eql(expected_sort)) return error.TypeMismatch;
            comb_def = try self.combineDefLits(comb_def, v.defLit());
            euf_args[idx] = try self.valToDtFieldTerm(&v);
        }

        const app_term = try self.smt.mkEufApp(decl.func_id, euf_args);
        var out = try self.dtFieldTermToVal(app_term, decl.ret_sort);
        errdefer out.deinit(self.allocator);
        try self.attachDefLit(&out, comb_def);
        return out;
    }

    fn evalEqPair(self: *SmtLibRunner, a: *const EvalVal, b: *const EvalVal) SmtLibError!sat.Lit {
        if (a.* == .real and b.* == .int) {
            var br = try self.intToReal(&b.int);
            defer br.deinit(self.allocator);
            return self.evalRealEq(&a.real, &br);
        }
        if (a.* == .int and b.* == .real) {
            var ar = try self.intToReal(&a.int);
            defer ar.deinit(self.allocator);
            return self.evalRealEq(&ar, &b.real);
        }
        if (!a.sortOf().eql(b.sortOf())) return error.TypeMismatch;
        if (a.* == .real) return self.evalRealEq(&a.real, &b.real);
        const comb_def = try self.combineDefLits(a.defLit(), b.defLit());
        if (comb_def == sat.neg(self.true_lit)) return comb_def.?;
        const raw_eq: sat.Lit = switch (a.*) {
            .bool_ => |la| try self.smt.mkIff(la, b.bool_),
            .uf => |ua| try self.smt.mkEufEq(ua.term, b.uf.term),
            .array => |aa| try self.smt.mkEufEq(
                try self.materializeArrayVal(aa.term, aa.word_arr),
                try self.materializeArrayVal(b.array.term, b.array.word_arr),
            ),
            .datatype => |da| try self.smt.mkEufEq(da.term, b.datatype.term),
            .string => |sa| try self.smt.mkEufEq(sa.term, b.string.term),
            .reglan => return error.UnsupportedTerm,
            .fp => |fa| try self.mkFpAtomLit(.smt_eq, fa.node, b.fp.node),
            .rounding_mode => |rma| try self.evalRmEq(rma.id, b.rounding_mode.id),
            .real => unreachable,
            .bv => |ba| if (b.* == .bv_wide) blk: {
                const wa = try self.toWideBv(a);
                if (wa.width != b.bv_wide.width) return error.WidthMismatch;
                const eq_bv_lit = try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(wa.node, b.bv_wide.node) catch return error.OutOfMemory);
                try self.tryEagerLinkSharedBvPropEq(wa.width, wa.node, b.bv_wide.node, eq_bv_lit);
                break :blk eq_bv_lit;
            } else blk: {
                const eq_bv_lit = try self.smt.blastBvPred(try self.smt.bv.bvEq(ba.val, b.bv.val));
                try self.tryEagerLinkSharedBvEq(ba.val, b.bv.val, eq_bv_lit);
                break :blk eq_bv_lit;
            },
            .bv_wide => |bwa| blk: {
                const wb = try self.toWideBv(b);
                if (bwa.width != wb.width) return error.WidthMismatch;
                const eq_bv_lit = try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(bwa.node, wb.node) catch return error.OutOfMemory);
                try self.tryEagerLinkSharedBvPropEq(bwa.width, bwa.node, wb.node, eq_bv_lit);
                break :blk eq_bv_lit;
            },
            .int => |*ia| blk: {
                var diff = try ia.clone(self.allocator);
                defer diff.deinit(self.allocator);
                try diff.addScaled(self.allocator, &b.int, -1);
                const rhs = expr.checkedSub(0, diff.constant) orelse return error.Overflow;
                const lia_eq = try self.smt.mkLiaEq(diff.terms.items, rhs);
                // If both sides are EUF-tracked shared Int terms, link EUF equality <=> LIA equality!
                if (ia.euf_term != null and b.int.euf_term != null) {
                    const euf_eq = try self.smt.mkEufEq(ia.euf_term.?, b.int.euf_term.?);
                    try self.smt.assertClause(&.{ sat.neg(euf_eq), lia_eq });
                    try self.smt.assertClause(&.{ sat.neg(lia_eq), euf_eq });
                }
                break :blk lia_eq;
            },
        };
        return (try self.combineDefLits(comb_def, raw_eq)).?;
    }

    fn evalBool(self: *SmtLibRunner, s: SExpr) SmtLibError!sat.Lit {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .bool_) return error.TypeMismatch;
        return v.bool_;
    }

    fn evalInt(self: *SmtLibRunner, s: SExpr) SmtLibError!LinearInt {
        var v = try self.evalTerm(s);
        if (v != .int) {
            v.deinit(self.allocator);
            return error.TypeMismatch;
        }
        return v.int;
    }

    fn evalBv(self: *SmtLibRunner, s: SExpr) SmtLibError!bv_mod.BvVal {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .bv) return error.TypeMismatch;
        return v.bv.val;
    }

    fn findNamedAssertionLit(self: *const SmtLibRunner, name: []const u8) ?sat.Lit {
        var i = self.named_assertions.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, self.named_assertions.items[i].name, name)) {
                return self.named_assertions.items[i].lit;
            }
        }
        return null;
    }

    fn recordReplayCmd(self: *SmtLibRunner, cmd: SExpr) Allocator.Error!void {
        if (self.in_core_replay) return;
        if (!self.opt_produce_proofs and !self.smt.enable_proof_log) return;
        var buf: std.ArrayList(u8) = .empty;
        errdefer buf.deinit(self.allocator);
        var lw = ListWriter{ .allocator = self.allocator, .list = &buf };
        try writeSExpr(&lw, cmd);
        const text = try buf.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(text);
        try self.replay_log.append(self.allocator, .{
            .scope_depth = self.smt.sat.scope_lits.items.len,
            .is_assert = false,
            .named_label = null,
            .text = text,
        });
    }

    fn recordReplayAssertion(self: *SmtLibRunner, inner_body: SExpr, named_opt: ?[]const u8) Allocator.Error!void {
        if (self.in_core_replay) return;
        var buf: std.ArrayList(u8) = .empty;
        errdefer buf.deinit(self.allocator);
        var lw = ListWriter{ .allocator = self.allocator, .list = &buf };
        try writeSExpr(&lw, inner_body);
        const text = try buf.toOwnedSlice(self.allocator);
        errdefer self.allocator.free(text);
        const lbl_copy: ?[]u8 = if (named_opt) |nm| try self.allocator.dupe(u8, nm) else null;
        errdefer if (lbl_copy) |lc| self.allocator.free(lc);
        try self.replay_log.append(self.allocator, .{
            .scope_depth = self.smt.sat.scope_lits.items.len,
            .is_assert = true,
            .named_label = lbl_copy,
            .text = text,
        });
    }

    fn assertBodyFlat(self: *SmtLibRunner, body: SExpr) SmtLibError!void {
        if (body == .list and body.list.len > 0 and body.list[0] == .atom) {
            const op = body.list[0].atom;
            const args = body.list[1..];
            if (std.mem.eql(u8, op, "and")) {
                for (args) |a| try self.assertBodyFlat(a);
                return;
            }
            if (std.mem.eql(u8, op, "=") and args.len == 2 and self.smt.euf.arg_pool.items.len == 0) {
                var va = try self.evalTerm(args[0]);
                defer va.deinit(self.allocator);
                var vb = try self.evalTerm(args[1]);
                defer vb.deinit(self.allocator);
                if (va == .int and vb == .int and va.int.def_lit == null and vb.int.def_lit == null) {
                    var diff = try va.int.clone(self.allocator);
                    defer diff.deinit(self.allocator);
                    try diff.addScaled(self.allocator, &vb.int, -1);
                    const rhs = expr.checkedSub(0, diff.constant) orelse return error.Overflow;
                    try self.smt.assertLit(try self.smt.mkLiaLe(diff.terms.items, rhs));
                    try self.smt.assertLit(try self.smt.mkLiaGe(diff.terms.items, rhs));
                    return;
                }
                const eq_lit = try self.evalEqPair(&va, &vb);
                try self.smt.assertLit(eq_lit);
                return;
            }
        }
        var v = try self.evalTerm(body);
        defer v.deinit(self.allocator);
        if (v != .bool_) return error.TypeMismatch;
        try self.smt.assertLit(v.bool_);
    }

    fn handleAssert(self: *SmtLibRunner, body: SExpr) SmtLibError!void {
        if (self.smt.last_opt_sat_model != null) self.last_result = null;
        try self.flushRetiredAssumptionGuards();
        self.smt.backtrackToRoot();
        if (body == .list and body.list.len >= 4 and body.list[0] == .atom and std.mem.eql(u8, body.list[0].atom, "!")) {
            const before_named = self.named_assertions.items.len;
            var v = try self.evalTerm(body);
            defer v.deinit(self.allocator);
            if (v != .bool_) return error.TypeMismatch;
            if (!self.in_core_replay and self.named_assertions.items.len > before_named) {
                const last_idx = self.named_assertions.items.len - 1;
                if (self.named_assertions.items[last_idx].lit == v.bool_) {
                    self.named_assertions.items[last_idx].tracked_in_core = true;
                    try self.recordReplayAssertion(body.list[1], self.named_assertions.items[last_idx].name);
                    return;
                }
            }
            try self.recordReplayAssertion(body, null);
            try self.smt.assertLit(v.bool_);
            return;
        }
        try self.recordReplayAssertion(body, null);
        try self.assertBodyFlat(body);
    }

    fn handleDefineFun(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        try self.flushRetiredAssumptionGuards();
        if (args.len != 4 or args[0] != .atom or args[1] != .list) return error.ParseError;
        const fname = args[0].atom;
        const binders = args[1].list;
        const ret_s = try self.parseSort(args[2]);

        var owns_parts = true;
        const name_copy = try self.allocator.dupe(u8, fname);
        errdefer if (owns_parts) self.allocator.free(name_copy);
        const pnames = try self.allocator.alloc([]u8, binders.len);
        var pbuilt: usize = 0;
        errdefer if (owns_parts) {
            for (pnames[0..pbuilt]) |pn| self.allocator.free(pn);
            self.allocator.free(pnames);
        };
        const psorts = try self.allocator.alloc(Sort, binders.len);
        errdefer if (owns_parts) self.allocator.free(psorts);

        for (binders, 0..) |b, i| {
            if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
            pnames[i] = try self.allocator.dupe(u8, b.list[0].atom);
            pbuilt = i + 1;
            psorts[i] = try self.parseSort(b.list[1]);
        }
        var body_owned = try OwnedSExpr.fromBorrowed(self.allocator, args[3]);
        errdefer if (owns_parts) body_owned.deinit(self.allocator);

        var init_cache: ?EvalVal = null;
        errdefer if (init_cache) |*ic| ic.deinit(self.allocator);
        var cached_nra_atoms_len: usize = 0;
        var cached_nra_vars_len: usize = 0;
        if (binders.len == 0 and self.smt.sat.scope_lits.items.len == 0 and self.let_env.items.len == 0 and
            !self.hasNraState() and self.pending_assumption_nra_snap == null and !self.is_trans_logic and ret_s != .real)
        {
            if (self.evalTerm(args[3])) |ev_raw| {
                var ev = ev_raw;
                if (ret_s == .real and ev == .int) {
                    if (self.intToReal(&ev.int)) |rv| {
                        ev.deinit(self.allocator);
                        ev = .{ .real = rv };
                        init_cache = ev;
                    } else |err| {
                        ev.deinit(self.allocator);
                        if (err == error.OutOfMemory) return error.OutOfMemory;
                    }
                } else {
                    init_cache = ev;
                }
                if (init_cache != null) {
                    cached_nra_atoms_len = self.nra_atoms.items.len;
                    cached_nra_vars_len = self.nra_solver.vars.items.len;
                }
            } else |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
            }
        }

        const idx = self.defined_fun_list.items.len;
        try self.defined_fun_list.append(self.allocator, .{
            .name = name_copy,
            .params = pnames,
            .param_sorts = psorts,
            .ret_sort = ret_s,
            .body = body_owned,
            .cached_val = init_cache,
            .cached_nra_atoms_len = cached_nra_atoms_len,
            .cached_nra_vars_len = cached_nra_vars_len,
        });
        owns_parts = false;
        init_cache = null;
        errdefer {
            var popped = self.defined_fun_list.pop().?;
            popped.deinit(self.allocator);
        }
        try self.defined_funs.put(self.allocator, name_copy, idx);
    }

    fn evalDefinedFun(self: *SmtLibRunner, df_idx: usize, args: []const SExpr) SmtLibError!EvalVal {
        const df = self.defined_fun_list.items[df_idx];
        if (args.len != df.params.len) return error.ArityMismatch;
        if (args.len == 0) {
            if (df.cached_val) |*cv| {
                return cv.clone(self.allocator);
            }
        }
        // Evaluate all arguments in the caller's lexical `self.let_env` FIRST!
        var evaled: std.ArrayList(struct { name: []const u8, val: EvalVal }) = .empty;
        defer {
            for (evaled.items) |*e| e.val.deinit(self.allocator);
            evaled.deinit(self.allocator);
        }
        var arg_def: ?sat.Lit = null;
        for (args, 0..) |arg_s, i| {
            var v = try self.evalTerm(arg_s);
            errdefer v.deinit(self.allocator);
            if (df.param_sorts[i] == .real and v == .int) {
                const rv = try self.intToReal(&v.int);
                v.deinit(self.allocator);
                v = .{ .real = rv };
            }
            if (!v.sortOf().eql(df.param_sorts[i])) return error.TypeMismatch;
            arg_def = try self.combineDefLits(arg_def, v.defLit());
            try evaled.append(self.allocator, .{ .name = df.params[i], .val = v });
        }

        // Strict SMT-LIB2 lexical scoping: hide caller's `let_env` while evaluating `df.body`!
        const saved_let_env = self.let_env;
        self.let_env = .empty;
        const bg_mark = self.nra_branch_guards.items.len;
        defer {
            self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
            for (self.let_env.items) |*e| e.val.deinit(self.allocator);
            self.let_env.deinit(self.allocator);
            self.let_env = saved_let_env;
        }
        while (evaled.items.len > 0) {
            var b = evaled.orderedRemove(0);
            errdefer b.val.deinit(self.allocator);
            try self.let_env.append(self.allocator, .{ .name = b.name, .val = b.val });
        }
        if (arg_def) |ad| try self.pushUniqueBranchGuard(ad);
        var borrowed = try df.body.toBorrowed(self.allocator);
        defer borrowed.deinit(self.allocator);
        var out = try self.evalTerm(borrowed);
        errdefer out.deinit(self.allocator);
        self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
        if (df.ret_sort == .real and out == .int) {
            const rv = try self.intToReal(&out.int);
            out.deinit(self.allocator);
            out = .{ .real = rv };
        }
        try self.attachDefLit(&out, arg_def);
        return out;
    }

    /// `(define-fun-rec fname ((x1 S1) ...) Ret body)` -> declares UF `fname` + universal MBQI/E-matching axiom!
    fn handleDefineFunRec(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        try self.flushRetiredAssumptionGuards();
        if (args.len != 4 or args[0] != .atom or args[1] != .list) return error.ParseError;
        const fname = args[0].atom;
        const binders = args[1].list;
        const arg_sorts = try self.allocator.alloc(Sort, binders.len);
        defer self.allocator.free(arg_sorts);
        for (binders, 0..) |b, i| {
            if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
            arg_sorts[i] = try self.parseSort(b.list[1]);
        }
        const ret_s = try self.parseSort(args[2]);
        try self.declareFun(fname, arg_sorts, ret_s);
        try self.assertRecFunBody(fname, binders, args[3]);
    }

    /// `(define-funs-rec ((f1 ((x S)) R) ...) (body1 ...))`
    fn handleDefineFunsRec(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        try self.flushRetiredAssumptionGuards();
        if (args.len != 2 or args[0] != .list or args[1] != .list) return error.ParseError;
        const decls = args[0].list;
        const bodies = args[1].list;
        if (decls.len != bodies.len) return error.ParseError;
        for (decls) |d| {
            if (d != .list or d.list.len != 3 or d.list[0] != .atom or d.list[1] != .list) return error.ParseError;
            const binders = d.list[1].list;
            const arg_sorts = try self.allocator.alloc(Sort, binders.len);
            defer self.allocator.free(arg_sorts);
            for (binders, 0..) |b, i| {
                if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
                arg_sorts[i] = try self.parseSort(b.list[1]);
            }
            const ret_s = try self.parseSort(d.list[2]);
            try self.declareFun(d.list[0].atom, arg_sorts, ret_s);
        }
        for (decls, bodies) |d, body| {
            try self.assertRecFunBody(d.list[0].atom, d.list[1].list, body);
        }
    }

    fn assertRecFunBody(self: *SmtLibRunner, fname: []const u8, binders: []const SExpr, body: SExpr) SmtLibError!void {
        if (binders.len == 0) {
            const eq_items = try self.allocator.alloc(SExpr, 3);
            defer self.allocator.free(eq_items);
            eq_items[0] = .{ .atom = "=" };
            eq_items[1] = .{ .atom = fname };
            eq_items[2] = body;
            const lit = try self.evalBool(.{ .list = eq_items });
            try self.smt.assertLit(lit);
            return;
        }
        const call_items = try self.allocator.alloc(SExpr, binders.len + 1);
        defer self.allocator.free(call_items);
        call_items[0] = .{ .atom = fname };
        for (binders, 0..) |b, i| call_items[i + 1] = .{ .atom = b.list[0].atom };

        var eq_items = [_]SExpr{ .{ .atom = "=" }, .{ .list = call_items }, body };
        var trig_inner = [_]SExpr{.{ .list = call_items }};
        var ann_items = [_]SExpr{ .{ .atom = "!" }, .{ .list = &eq_items }, .{ .atom = ":pattern" }, .{ .list = &trig_inner } };
        var forall_args = [_]SExpr{ .{ .list = @constCast(binders) }, .{ .list = &ann_items } };
        var qv = try self.evalForall(&forall_args);
        defer qv.deinit(self.allocator);
        try self.smt.assertLit(qv.bool_);
    }

    // --- MBQI Quantified Body Lowering ---

    fn inferMbqiSort(self: *SmtLibRunner, s: SExpr, bvars: []const []const u8, bsorts: []const mbqi_mod.MbqiSort) SmtLibError!mbqi_mod.MbqiSort {
        switch (s) {
            .str_lit => return error.UnsupportedTerm,
            .atom => |a| {
                if (std.mem.eql(u8, a, "true") or std.mem.eql(u8, a, "false")) return .bool_;
                for (bvars, 0..) |bn, i| if (std.mem.eql(u8, bn, a)) return bsorts[i];
                if (a.len >= 3 and a[0] == '#' and (a[1] == 'x' or a[1] == 'b')) {
                    const is_hex = a[1] == 'x';
                    const w: u8 = @intCast(if (is_hex) (a.len - 2) * 4 else (a.len - 2));
                    return .{ .bv = w };
                }
                if (a.len > 0 and a[0] >= '0' and a[0] <= '9') return .int;
                var idx = self.let_env.items.len;
                while (idx > 0) {
                    idx -= 1;
                    if (std.mem.eql(u8, self.let_env.items[idx].name, a)) {
                        return sortToMbqiSort(self.let_env.items[idx].val.sortOf()) orelse error.UnsupportedTerm;
                    }
                }
                if (self.funs.get(a)) |fidx| {
                    return sortToMbqiSort(self.fun_list.items[fidx].ret_sort) orelse error.UnsupportedTerm;
                }
                return error.UnknownSymbol;
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;
                if (items[0] == .atom and std.mem.eql(u8, items[0].atom, "_")) {
                    if (items.len == 3 and items[2] == .atom) {
                        const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                        return .{ .bv = w };
                    }
                    return error.UnsupportedTerm;
                }
                if (items[0] != .atom) return error.UnsupportedTerm;
                const op = items[0].atom;
                if (std.mem.eql(u8, op, "!") and items.len >= 2) return self.inferMbqiSort(items[1], bvars, bsorts);
                if (std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct") or
                    std.mem.eql(u8, op, "not") or std.mem.eql(u8, op, "and") or
                    std.mem.eql(u8, op, "or") or std.mem.eql(u8, op, "=>") or
                    std.mem.eql(u8, op, "<=") or std.mem.eql(u8, op, "<") or
                    std.mem.eql(u8, op, ">=") or std.mem.eql(u8, op, ">") or
                    std.mem.eql(u8, op, "bvult")) return .bool_;
                if (std.mem.eql(u8, op, "+") or std.mem.eql(u8, op, "-") or std.mem.eql(u8, op, "*")) return .int;
                if (std.mem.eql(u8, op, "bvadd") and items.len == 3) return self.inferMbqiSort(items[1], bvars, bsorts);
                if (std.mem.eql(u8, op, "ite") and items.len == 4) return self.inferMbqiSort(items[2], bvars, bsorts);
                if (std.mem.eql(u8, op, "select") and items.len == 3 and !self.funs.contains("select")) {
                    if (!sexprUsesBVar(items[1], bvars)) {
                        var arr_v = try self.evalTerm(items[1]);
                        defer arr_v.deinit(self.allocator);
                        if (arr_v == .array) {
                            const info = self.smt.arrays.sortInfo(arr_v.array.sort_id);
                            return switch (info.spec.elem_kind) {
                                .uf => .{ .uninterpreted = info.spec.elem_param },
                                .int => .int,
                                .bv, .bv_prop => .{ .bv = @intCast(info.spec.elem_param) },
                            };
                        }
                    }
                    return error.UnsupportedTerm;
                }
                if (self.funs.get(op)) |fidx| {
                    return sortToMbqiSort(self.fun_list.items[fidx].ret_sort) orelse error.UnsupportedTerm;
                }
                return error.UnsupportedTerm;
            },
        }
    }

    fn buildMbqiTerm(
        self: *SmtLibRunner,
        s: SExpr,
        bvars: []const []const u8,
        bsorts: []const mbqi_mod.MbqiSort,
        expected_opt: ?mbqi_mod.MbqiSort,
    ) SmtLibError!mbqi_mod.MbqiTermId {
        _ = expected_opt;
        switch (s) {
            .str_lit => return error.UnsupportedTerm,
            .atom => |a| {
                if (std.mem.eql(u8, a, "true")) return self.smt.mbqi.addTerm(.{ .bool_const = true });
                if (std.mem.eql(u8, a, "false")) return self.smt.mbqi.addTerm(.{ .bool_const = false });
                for (bvars, 0..) |bn, idx| {
                    if (std.mem.eql(u8, bn, a)) return self.smt.mbqi.addTerm(.{ .bvar = @intCast(idx) });
                }
                if (a.len >= 3 and a[0] == '#' and (a[1] == 'x' or a[1] == 'b')) {
                    const is_hex = a[1] == 'x';
                    const digits = a[2..];
                    const w: u8 = @intCast(if (is_hex) digits.len * 4 else digits.len);
                    const val = std.fmt.parseInt(u64, digits, if (is_hex) 16 else 2) catch return error.ParseError;
                    return self.smt.mbqi.addTerm(.{ .bv_const = .{ .width = w, .val = val } });
                }
                if (a.len > 0 and a[0] >= '0' and a[0] <= '9') {
                    const num = std.fmt.parseInt(i128, a, 10) catch return error.ParseError;
                    return self.smt.mbqi.addTerm(.{ .int_const = num });
                }
                var v = try self.evalTerm(s);
                defer v.deinit(self.allocator);
                if (v.defLit() != null) return error.UnsupportedTerm;
                return switch (v) {
                    .bool_ => |l| self.smt.mbqi.addTerm(.{ .ground_bool = l }),
                    .bv => |b| self.smt.mbqi.addTerm(.{ .ground_bv = b.val }),
                    .uf => |u| self.smt.mbqi.addTerm(.{ .ground_uf = .{ .sort_id = u.sort_id, .term = u.term } }),
                    .int => |*li| blk: {
                        if (li.isConst()) |c| break :blk try self.smt.mbqi.addTerm(.{ .int_const = c });
                        if (li.terms.items.len == 1 and li.terms.items[0].coeff == 1 and li.constant == 0) {
                            break :blk try self.smt.mbqi.addTerm(.{ .ground_int = li.terms.items[0].var_id });
                        }
                        const pv = try self.intToLiaVar(s);
                        if (pv.def_lit != null) return error.UnsupportedTerm;
                        break :blk try self.smt.mbqi.addTerm(.{ .ground_int = pv.var_id });
                    },
                    else => error.UnsupportedTerm,
                };
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;
                if (items[0] == .atom and std.mem.eql(u8, items[0].atom, "_")) {
                    if (items.len == 3 and items[1] == .atom and items[2] == .atom and std.mem.startsWith(u8, items[1].atom, "bv")) {
                        const val = std.fmt.parseInt(u64, items[1].atom[2..], 10) catch return error.ParseError;
                        const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                        return self.smt.mbqi.addTerm(.{ .bv_const = .{ .width = w, .val = val } });
                    }
                    return error.UnsupportedTerm;
                }
                if (items[0] != .atom) return error.UnsupportedTerm;
                const op = items[0].atom;
                const args = items[1..];

                if (std.mem.eql(u8, op, "!")) {
                    if (args.len < 1) return error.ParseError;
                    return self.buildMbqiTerm(args[0], bvars, bsorts, null);
                }
                if (std.mem.eql(u8, op, "not")) {
                    if (args.len != 1) return error.ArityMismatch;
                    return self.smt.mbqi.addTerm(.{ .not_ = try self.buildMbqiTerm(args[0], bvars, bsorts, .bool_) });
                }
                if (std.mem.eql(u8, op, "and")) {
                    if (args.len == 0) return self.smt.mbqi.addTerm(.{ .bool_const = true });
                    var acc = try self.buildMbqiTerm(args[0], bvars, bsorts, .bool_);
                    for (args[1..]) |a| acc = try self.smt.mbqi.addTerm(.{ .and_ = .{ .lhs = acc, .rhs = try self.buildMbqiTerm(a, bvars, bsorts, .bool_) } });
                    return acc;
                }
                if (std.mem.eql(u8, op, "or")) {
                    if (args.len == 0) return self.smt.mbqi.addTerm(.{ .bool_const = false });
                    var acc = try self.buildMbqiTerm(args[0], bvars, bsorts, .bool_);
                    for (args[1..]) |a| acc = try self.smt.mbqi.addTerm(.{ .or_ = .{ .lhs = acc, .rhs = try self.buildMbqiTerm(a, bvars, bsorts, .bool_) } });
                    return acc;
                }
                if (std.mem.eql(u8, op, "=>")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.buildMbqiTerm(args[args.len - 1], bvars, bsorts, .bool_);
                    var i = args.len - 1;
                    while (i > 0) {
                        i -= 1;
                        acc = try self.smt.mbqi.addTerm(.{ .implies = .{ .lhs = try self.buildMbqiTerm(args[i], bvars, bsorts, .bool_), .rhs = acc } });
                    }
                    return acc;
                }
                if (std.mem.eql(u8, op, "=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    const srt = try self.inferMbqiSort(args[0], bvars, bsorts);
                    const la = try self.buildMbqiTerm(args[0], bvars, bsorts, srt);
                    const rb = try self.buildMbqiTerm(args[1], bvars, bsorts, srt);
                    return self.smt.mbqi.addTerm(.{ .eq = .{ .lhs = la, .rhs = rb, .sort = srt } });
                }
                if (std.mem.eql(u8, op, "distinct")) {
                    if (args.len < 2) return error.ArityMismatch;
                    const srt = try self.inferMbqiSort(args[0], bvars, bsorts);
                    var tids = try self.allocator.alloc(mbqi_mod.MbqiTermId, args.len);
                    defer self.allocator.free(tids);
                    for (args, 0..) |a, i| tids[i] = try self.buildMbqiTerm(a, bvars, bsorts, srt);
                    var acc: ?mbqi_mod.MbqiTermId = null;
                    for (0..tids.len) |i| {
                        for (i + 1..tids.len) |j| {
                            const neq = try self.smt.mbqi.addTerm(.{ .neq = .{ .lhs = tids[i], .rhs = tids[j], .sort = srt } });
                            acc = if (acc) |prev| try self.smt.mbqi.addTerm(.{ .and_ = .{ .lhs = prev, .rhs = neq } }) else neq;
                        }
                    }
                    return acc.?;
                }
                if (std.mem.eql(u8, op, "ite")) {
                    if (args.len != 3) return error.ArityMismatch;
                    const srt = try self.inferMbqiSort(args[1], bvars, bsorts);
                    const c = try self.buildMbqiTerm(args[0], bvars, bsorts, .bool_);
                    const tv = try self.buildMbqiTerm(args[1], bvars, bsorts, srt);
                    const ev = try self.buildMbqiTerm(args[2], bvars, bsorts, srt);
                    return self.smt.mbqi.addTerm(.{ .ite = .{ .cond = c, .t = tv, .e = ev, .sort = srt } });
                }
                if (std.mem.eql(u8, op, "+")) {
                    if (args.len == 0) return error.ArityMismatch;
                    var acc = try self.buildMbqiTerm(args[0], bvars, bsorts, .int);
                    for (args[1..]) |a| acc = try self.smt.mbqi.addTerm(.{ .int_add = .{ .lhs = acc, .rhs = try self.buildMbqiTerm(a, bvars, bsorts, .int) } });
                    return acc;
                }
                if (std.mem.eql(u8, op, "-")) {
                    if (args.len == 0) return error.ArityMismatch;
                    if (args.len == 1) {
                        const a = try self.buildMbqiTerm(args[0], bvars, bsorts, .int);
                        return self.smt.mbqi.addTerm(.{ .int_scale = .{ .coeff = -1, .inner = a } });
                    }
                    var acc = try self.buildMbqiTerm(args[0], bvars, bsorts, .int);
                    for (args[1..]) |a| acc = try self.smt.mbqi.addTerm(.{ .int_sub = .{ .lhs = acc, .rhs = try self.buildMbqiTerm(a, bvars, bsorts, .int) } });
                    return acc;
                }
                if (std.mem.eql(u8, op, "*")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.buildMbqiTerm(args[0], bvars, bsorts, .int);
                    for (args[1..]) |a| acc = try self.smt.mbqi.addTerm(.{ .int_mul = .{ .lhs = acc, .rhs = try self.buildMbqiTerm(a, bvars, bsorts, .int) } });
                    return acc;
                }
                if (std.mem.eql(u8, op, "<=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.mbqi.addTerm(.{ .int_le = .{ .lhs = try self.buildMbqiTerm(args[0], bvars, bsorts, .int), .rhs = try self.buildMbqiTerm(args[1], bvars, bsorts, .int) } });
                }
                if (std.mem.eql(u8, op, "<")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.mbqi.addTerm(.{ .int_lt = .{ .lhs = try self.buildMbqiTerm(args[0], bvars, bsorts, .int), .rhs = try self.buildMbqiTerm(args[1], bvars, bsorts, .int) } });
                }
                if (std.mem.eql(u8, op, ">=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.mbqi.addTerm(.{ .int_le = .{ .lhs = try self.buildMbqiTerm(args[1], bvars, bsorts, .int), .rhs = try self.buildMbqiTerm(args[0], bvars, bsorts, .int) } });
                }
                if (std.mem.eql(u8, op, ">")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.mbqi.addTerm(.{ .int_lt = .{ .lhs = try self.buildMbqiTerm(args[1], bvars, bsorts, .int), .rhs = try self.buildMbqiTerm(args[0], bvars, bsorts, .int) } });
                }
                if (std.mem.eql(u8, op, "bvadd")) {
                    if (args.len != 2) return error.ArityMismatch;
                    const srt = try self.inferMbqiSort(args[0], bvars, bsorts);
                    if (srt != .bv) return error.TypeMismatch;
                    return self.smt.mbqi.addTerm(.{ .bv_add = .{
                        .lhs = try self.buildMbqiTerm(args[0], bvars, bsorts, srt),
                        .rhs = try self.buildMbqiTerm(args[1], bvars, bsorts, srt),
                        .width = srt.bv,
                    } });
                }
                if (std.mem.eql(u8, op, "bvult")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.mbqi.addTerm(.{ .bv_ult = .{
                        .lhs = try self.buildMbqiTerm(args[0], bvars, bsorts, null),
                        .rhs = try self.buildMbqiTerm(args[1], bvars, bsorts, null),
                    } });
                }
                if (std.mem.eql(u8, op, "select") and !self.funs.contains("select")) {
                    if (args.len != 2) return error.ArityMismatch;
                    if (sexprUsesBVar(args[0], bvars)) return error.UnsupportedTerm;
                    var arr_v = try self.evalTerm(args[0]);
                    defer arr_v.deinit(self.allocator);
                    if (arr_v != .array) return error.TypeMismatch;
                    if (arr_v.defLit() != null) return error.UnsupportedTerm;
                    const sort_id = arr_v.array.sort_id;
                    const info = self.smt.arrays.sortInfo(sort_id);
                    const idx_ms: mbqi_mod.MbqiSort = switch (info.spec.idx_kind) {
                        .uf => .{ .uninterpreted = info.spec.idx_param },
                        .int => .int,
                        .bv, .bv_prop => .{ .bv = @intCast(info.spec.idx_param) },
                    };
                    const elem_ms: mbqi_mod.MbqiSort = switch (info.spec.elem_kind) {
                        .uf => .{ .uninterpreted = info.spec.elem_param },
                        .int => .int,
                        .bv, .bv_prop => .{ .bv = @intCast(info.spec.elem_param) },
                    };
                    const idx_tid = try self.buildMbqiTerm(args[1], bvars, bsorts, idx_ms);
                    return self.smt.mbqi.addTerm(.{ .array_select = .{
                        .sort_id = sort_id,
                        .arr_term = try self.materializeArrayVal(arr_v.array.term, arr_v.array.word_arr),
                        .idx = idx_tid,
                        .idx_sort = idx_ms,
                        .elem_sort = elem_ms,
                    } });
                }
                if (self.funs.get(op)) |fidx| {
                    const decl = self.fun_list.items[fidx];
                    if (args.len != decl.arg_sorts.len) return error.ArityMismatch;
                    const ret_ms = sortToMbqiSort(decl.ret_sort) orelse return error.UnsupportedTerm;
                    var margs = try self.allocator.alloc(mbqi_mod.MbqiTermId, args.len);
                    defer self.allocator.free(margs);
                    for (args, 0..) |a, i| {
                        const ams = sortToMbqiSort(decl.arg_sorts[i]) orelse return error.UnsupportedTerm;
                        margs[i] = try self.buildMbqiTerm(a, bvars, bsorts, ams);
                    }
                    return self.smt.mbqi.mkUfApp(decl.func_id, ret_ms, margs);
                }
                return error.UnsupportedTerm;
            },
        }
    }

    // --- Real / QF_NRA Helpers ---

    fn getOrCreateRealForInt(self: *SmtLibRunner, lia_var: u32) Allocator.Error!u32 {
        if (self.int_to_real_var.get(lia_var)) |existing| return existing;
        const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
        try self.int_to_real_var.put(self.allocator, lia_var, rv);
        errdefer _ = self.int_to_real_var.remove(lia_var);
        try self.real_var_is_int.put(self.allocator, rv, lia_var);
        return rv;
    }

    fn recordExactLinearEq(self: *SmtLibRunner, owner_var: u32, aux_prod_var: ?u32, diff: *const LinearReal) Allocator.Error!void {
        if (!diff.has_exact_rat) {
            self.exact_nra_valid = false;
            return;
        }
        const terms = try self.allocator.alloc(rat_simplex.Term, diff.rat_terms.items.len);
        var built: usize = 0;
        var owned = true;
        errdefer if (owned) {
            for (terms[0..built]) |*t| t.deinit();
            if (terms.len > 0) self.allocator.free(terms);
        };
        for (diff.rat_terms.items, 0..) |*t, i| {
            terms[i] = try t.clone(self.allocator);
            built = i + 1;
        }
        var rhs = try diff.rat_const.neg(self.allocator);
        errdefer rhs.deinit();
        try self.exact_nra_eqs.append(self.allocator, .{
            .owner_var = owner_var,
            .aux_prod_var = aux_prod_var,
            .terms = terms,
            .rhs = rhs,
        });
        owned = false;
    }

    /// Returns the exact arbitrary-precision `BigRat` witness value for a declared Real constant
    /// after an exact `RationalSimplex` SAT result (or `null` if unavailable).
    pub fn getExactRealModelValue(self: *const SmtLibRunner, name: []const u8) ?*const rat_simplex.BigRat {
        const em = self.last_exact_real_model orelse return null;
        const fidx = self.funs.get(name) orelse return null;
        const decl = self.fun_list.items[fidx];
        const rv = decl.const_real_var orelse return null;
        if (rv >= em.len) return null;
        return &em[rv];
    }

    fn intToReal(self: *SmtLibRunner, li: *const LinearInt) SmtLibError!LinearReal {
        var lr: LinearReal = .{
            .constant = @floatFromInt(li.constant),
            .rat_const = try rat_simplex.BigRat.fromInt(self.allocator, li.constant),
            .has_exact_rat = true,
            .def_lit = li.def_lit,
        };
        errdefer lr.deinit(self.allocator);
        for (li.terms.items) |t| {
            if (t.coeff == 0) continue;
            const rv = try self.getOrCreateRealForInt(t.var_id);
            var rc = try rat_simplex.BigRat.fromInt(self.allocator, t.coeff);
            defer rc.deinit();
            try lr.appendVar(self.allocator, rv, @floatFromInt(t.coeff), &rc);
        }
        if (!(try lr.matchesF64Exact(self.allocator))) {
            self.had_inexact_real_split = true;
        }
        return lr;
    }

    fn evalAsReal(self: *SmtLibRunner, s: SExpr) SmtLibError!LinearReal {
        var v = try self.evalTerm(s);
        if (v == .real) return v.real;
        defer v.deinit(self.allocator);
        if (v == .int) return self.intToReal(&v.int);
        return error.TypeMismatch;
    }

    fn realToFreshVar(self: *SmtLibRunner, lr: *const LinearReal) SmtLibError!u32 {
        if (!(try lr.matchesF64Exact(self.allocator))) {
            self.had_inexact_real_split = true;
        }
        const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
        var eq_t: std.ArrayList(nia_mod.NraSolver.Term) = .empty;
        defer eq_t.deinit(self.allocator);
        try eq_t.append(self.allocator, .{ .var_id = rv, .coeff = 1.0 });
        for (lr.terms.items) |t| try eq_t.append(self.allocator, .{ .var_id = t.var_id, .coeff = -t.coeff });
        try self.nra_solver.addEq(eq_t.items, lr.constant);
        if (lr.has_exact_rat) {
            // `rv - lr == 0` <=> `1*rv - sum(lr.rat_terms) == lr.rat_const`!
            var eq_lr: LinearReal = .{};
            defer eq_lr.deinit(self.allocator);
            try eq_lr.appendUnitVar(self.allocator, rv);
            try eq_lr.addScaledWithRat(self.allocator, lr, -1.0, &rat_simplex.BigRat.neg_one);
            try self.recordExactLinearEq(rv, null, &eq_lr);
        } else {
            self.exact_nra_valid = false;
        }
        return rv;
    }

    fn realToVar(self: *SmtLibRunner, lr: *const LinearReal) SmtLibError!u32 {
        const f64_unit = lr.terms.items.len == 1 and lr.terms.items[0].coeff == 1.0 and lr.constant == 0.0;
        const rat_unit = !lr.has_exact_rat or (lr.rat_terms.items.len == 1 and lr.rat_terms.items[0].coeff.isOne() and lr.rat_const.isZero() and lr.rat_terms.items[0].var_id == lr.terms.items[0].var_id);
        if (f64_unit and rat_unit) {
            return lr.terms.items[0].var_id;
        }
        return self.realToFreshVar(lr);
    }

    fn internNraProd(self: *SmtLibRunner, a: u32, b: u32) Allocator.Error!u32 {
        const lo_v = @min(a, b);
        const hi_v = @max(a, b);
        const key = (@as(u64, lo_v) << 32) | @as(u64, hi_v);
        if (self.nra_prod_cache.get(key)) |existing| return existing;
        const pv = try self.nra_solver.addProduct(lo_v, hi_v);
        try self.nra_prod_cache.put(self.allocator, key, pv);
        return pv;
    }

    fn evalArithOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len == 0) return error.ArityMismatch;
        var vals = try self.allocator.alloc(EvalVal, args.len);
        var built: usize = 0;
        defer {
            for (vals[0..built]) |*v| v.deinit(self.allocator);
            self.allocator.free(vals);
        }
        var any_real = false;
        for (args, 0..) |a, i| {
            vals[i] = try self.evalTerm(a);
            built = i + 1;
            if (vals[i] == .real) any_real = true;
        }

        if (any_real) {
            if (std.mem.eql(u8, op, "+")) {
                var acc = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
                errdefer acc.deinit(self.allocator);
                for (vals[1..]) |*v| {
                    var rv = if (v.* == .real) try v.real.clone(self.allocator) else if (v.* == .int) try self.intToReal(&v.int) else return error.TypeMismatch;
                    defer rv.deinit(self.allocator);
                    if (acc.has_exact_rat and rv.has_exact_rat) {
                        try acc.addScaled(self.allocator, &rv, 1.0);
                        if (!(try acc.matchesF64Exact(self.allocator))) {
                            self.had_inexact_real_split = true;
                        }
                    } else if (acc.canAddScaledExact(&rv, 1.0) and
                        (try acc.matchesF64Exact(self.allocator)) and
                        (try rv.matchesF64Exact(self.allocator)))
                    {
                        try acc.addScaled(self.allocator, &rv, 1.0);
                    } else {
                        self.had_inexact_real_split = true;
                        const fv = try self.realToFreshVar(&rv);
                        try acc.appendVar(self.allocator, fv, 1.0, &rat_simplex.BigRat.one);
                    }
                    acc.def_lit = try self.combineDefLits(acc.def_lit, rv.def_lit);
                }
                return .{ .real = acc };
            }
            if (std.mem.eql(u8, op, "-")) {
                if (vals.len == 1) {
                    var a = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
                    defer a.deinit(self.allocator);
                    var out: LinearReal = .{ .def_lit = a.def_lit };
                    errdefer out.deinit(self.allocator);
                    try out.addScaled(self.allocator, &a, -1.0);
                    if (!(try out.matchesF64Exact(self.allocator))) {
                        self.had_inexact_real_split = true;
                    }
                    return .{ .real = out };
                }
                var acc = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
                errdefer acc.deinit(self.allocator);
                for (vals[1..]) |*v| {
                    var rv = if (v.* == .real) try v.real.clone(self.allocator) else if (v.* == .int) try self.intToReal(&v.int) else return error.TypeMismatch;
                    defer rv.deinit(self.allocator);
                    if (acc.has_exact_rat and rv.has_exact_rat) {
                        try acc.addScaled(self.allocator, &rv, -1.0);
                        if (!(try acc.matchesF64Exact(self.allocator))) {
                            self.had_inexact_real_split = true;
                        }
                    } else if (acc.canAddScaledExact(&rv, -1.0) and
                        (try acc.matchesF64Exact(self.allocator)) and
                        (try rv.matchesF64Exact(self.allocator)))
                    {
                        try acc.addScaled(self.allocator, &rv, -1.0);
                    } else {
                        self.had_inexact_real_split = true;
                        const fv = try self.realToFreshVar(&rv);
                        try acc.appendVar(self.allocator, fv, -1.0, &rat_simplex.BigRat.neg_one);
                    }
                    acc.def_lit = try self.combineDefLits(acc.def_lit, rv.def_lit);
                }
                return .{ .real = acc };
            }
            // `*` over Real (arbitrary degree via bilinear/square variables!)
            if (vals.len < 2) return error.ArityMismatch;
            var acc = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
            errdefer acc.deinit(self.allocator);
            const empty_lr: LinearReal = .{};
            for (vals[1..]) |*v| {
                var nxt = if (v.* == .real) try v.real.clone(self.allocator) else if (v.* == .int) try self.intToReal(&v.int) else return error.TypeMismatch;
                defer nxt.deinit(self.allocator);
                const comb_def = try self.combineDefLits(acc.def_lit, nxt.def_lit);
                const acc_cr = acc.isConstRat();
                const nxt_cr = nxt.isConstRat();
                if (acc_cr != null and nxt_cr != null) {
                    const prod_r = try rat_simplex.BigRat.mul(self.allocator, acc_cr.?, nxt_cr.?);
                    acc.deinit(self.allocator);
                    acc = .{
                        .constant = prod_r.toF64Approx(),
                        .rat_const = prod_r,
                        .has_exact_rat = true,
                        .def_lit = comb_def,
                    };
                    if (!(try acc.matchesF64Exact(self.allocator))) {
                        self.had_inexact_real_split = true;
                    }
                } else if (acc_cr != null and nxt.has_exact_rat) {
                    const r = acc_cr.?;
                    if (r.isZero()) {
                        acc.deinit(self.allocator);
                        acc = .{ .constant = 0.0, .def_lit = comb_def };
                    } else {
                        const ca = r.toF64Approx();
                        var res: LinearReal = .{ .def_lit = comb_def };
                        errdefer res.deinit(self.allocator);
                        try res.addScaledWithRat(self.allocator, &nxt, ca, r);
                        if (!(try res.matchesF64Exact(self.allocator))) {
                            self.had_inexact_real_split = true;
                        }
                        acc.deinit(self.allocator);
                        acc = res;
                    }
                } else if (nxt_cr != null and acc.has_exact_rat) {
                    const r = nxt_cr.?;
                    if (r.isZero()) {
                        acc.deinit(self.allocator);
                        acc = .{ .constant = 0.0, .def_lit = comb_def };
                    } else {
                        const cb = r.toF64Approx();
                        var res: LinearReal = .{ .def_lit = comb_def };
                        errdefer res.deinit(self.allocator);
                        try res.addScaledWithRat(self.allocator, &acc, cb, r);
                        if (!(try res.matchesF64Exact(self.allocator))) {
                            self.had_inexact_real_split = true;
                        }
                        acc.deinit(self.allocator);
                        acc = res;
                    }
                } else if (acc.isConst()) |ca| {
                    const acc_zero = if (acc_cr) |r| r.isZero() else (ca == 0.0);
                    const can_scale_underflow = (ca != 0.0) or (acc_cr != null and nxt.has_exact_rat);
                    if (acc_zero) {
                        acc.deinit(self.allocator);
                        acc = .{ .constant = 0.0, .def_lit = comb_def };
                    } else if (can_scale_underflow and empty_lr.canAddScaledExact(&nxt, ca) and
                        (try acc.matchesF64Exact(self.allocator)) and
                        (try nxt.matchesF64Exact(self.allocator)))
                    {
                        var res: LinearReal = .{ .def_lit = comb_def };
                        errdefer res.deinit(self.allocator);
                        if (acc_cr) |r| {
                            try res.addScaledWithRat(self.allocator, &nxt, ca, r);
                        } else {
                            try res.addScaled(self.allocator, &nxt, ca);
                        }
                        acc.deinit(self.allocator);
                        acc = res;
                    } else {
                        self.had_inexact_real_split = true;
                        const va = try self.realToVar(&acc);
                        const vb = try self.realToVar(&nxt);
                        const pv = try self.internNraProd(va, vb);
                        acc.deinit(self.allocator);
                        acc = .{ .def_lit = comb_def };
                        try acc.appendUnitVar(self.allocator, pv);
                    }
                } else if (nxt.isConst()) |cb| {
                    const nxt_zero = if (nxt_cr) |r| r.isZero() else (cb == 0.0);
                    const can_scale_underflow = (cb != 0.0) or (nxt_cr != null and acc.has_exact_rat);
                    if (nxt_zero) {
                        acc.deinit(self.allocator);
                        acc = .{ .constant = 0.0, .def_lit = comb_def };
                    } else if (can_scale_underflow and empty_lr.canAddScaledExact(&acc, cb) and
                        (try acc.matchesF64Exact(self.allocator)) and
                        (try nxt.matchesF64Exact(self.allocator)))
                    {
                        var res: LinearReal = .{ .def_lit = comb_def };
                        errdefer res.deinit(self.allocator);
                        if (nxt_cr) |r| {
                            try res.addScaledWithRat(self.allocator, &acc, cb, r);
                        } else {
                            try res.addScaled(self.allocator, &acc, cb);
                        }
                        acc.deinit(self.allocator);
                        acc = res;
                    } else {
                        self.had_inexact_real_split = true;
                        const va = try self.realToVar(&acc);
                        const vb = try self.realToVar(&nxt);
                        const pv = try self.internNraProd(va, vb);
                        acc.deinit(self.allocator);
                        acc = .{ .def_lit = comb_def };
                        try acc.appendUnitVar(self.allocator, pv);
                    }
                } else {
                    const va = try self.realToVar(&acc);
                    const vb = try self.realToVar(&nxt);
                    const pv = try self.internNraProd(va, vb);
                    acc.deinit(self.allocator);
                    acc = .{ .def_lit = comb_def };
                    try acc.appendUnitVar(self.allocator, pv);
                }
            }
            return .{ .real = acc };
        }

        // Pure Integer LIA path:
        for (vals) |v| if (v != .int) return error.TypeMismatch;
        if (std.mem.eql(u8, op, "+")) {
            var acc = try vals[0].int.clone(self.allocator);
            errdefer acc.deinit(self.allocator);
            for (vals[1..]) |*v| {
                try acc.addScaled(self.allocator, &v.int, 1);
                acc.def_lit = try self.combineDefLits(acc.def_lit, v.int.def_lit);
            }
            return .{ .int = acc };
        }
        if (std.mem.eql(u8, op, "-")) {
            if (vals.len == 1) {
                var zero: LinearInt = .{ .def_lit = vals[0].int.def_lit };
                errdefer zero.deinit(self.allocator);
                try zero.addScaled(self.allocator, &vals[0].int, -1);
                return .{ .int = zero };
            }
            var acc = try vals[0].int.clone(self.allocator);
            errdefer acc.deinit(self.allocator);
            for (vals[1..]) |*v| {
                try acc.addScaled(self.allocator, &v.int, -1);
                acc.def_lit = try self.combineDefLits(acc.def_lit, v.int.def_lit);
            }
            return .{ .int = acc };
        }
        if (vals.len < 2) return error.ArityMismatch;
        var acc = try vals[0].int.clone(self.allocator);
        errdefer acc.deinit(self.allocator);
        for (vals[1..]) |*v| {
            const comb_def = try self.combineDefLits(acc.def_lit, v.int.def_lit);
            if (acc.isConst()) |c| {
                var res: LinearInt = .{ .def_lit = comb_def };
                errdefer res.deinit(self.allocator);
                try res.addScaled(self.allocator, &v.int, c);
                acc.deinit(self.allocator);
                acc = res;
            } else if (v.int.isConst()) |c| {
                var res: LinearInt = .{ .def_lit = comb_def };
                errdefer res.deinit(self.allocator);
                try res.addScaled(self.allocator, &acc, c);
                acc.deinit(self.allocator);
                acc = res;
            } else {
                return error.NonLinearInt;
            }
        }
        return .{ .int = acc };
    }

    fn appendUniqueU32(list: *std.ArrayList(u32), allocator: Allocator, v: u32) Allocator.Error!void {
        for (list.items) |ex| {
            if (ex == v) return;
        }
        try list.append(allocator, v);
    }

    fn appendUniqueLit(list: *std.ArrayList(sat.Lit), allocator: Allocator, lit: sat.Lit) Allocator.Error!void {
        for (list.items) |ex| {
            if (ex == lit) return;
        }
        try list.append(allocator, lit);
    }

    fn pushUniqueBranchGuard(self: *SmtLibRunner, gl: sat.Lit) Allocator.Error!void {
        if (gl == self.true_lit) return;
        try appendUniqueLit(&self.nra_branch_guards, self.allocator, gl);
    }

    fn combineDefLits(self: *SmtLibRunner, a: ?sat.Lit, b: ?sat.Lit) SmtLibError!?sat.Lit {
        const la = a orelse return b;
        const lb = b orelse return la;
        if (la == lb) return la;
        if (la == self.true_lit) return lb;
        if (lb == self.true_lit) return la;
        const false_lit = sat.neg(self.true_lit);
        if (la == false_lit or lb == false_lit) return false_lit;
        return try self.smt.mkAnd(la, lb);
    }

    fn attachDefLit(self: *SmtLibRunner, v: *EvalVal, extra: ?sat.Lit) SmtLibError!void {
        const ld = extra orelse return;
        switch (v.*) {
            .bool_ => |*bl| bl.* = (try self.combineDefLits(ld, bl.*)).?,
            .int => |*li| li.def_lit = try self.combineDefLits(ld, li.def_lit),
            .real => |*lr| lr.def_lit = try self.combineDefLits(ld, lr.def_lit),
            .bv => |*b| b.def_lit = try self.combineDefLits(ld, b.def_lit),
            .bv_wide => |*bw| bw.def_lit = try self.combineDefLits(ld, bw.def_lit),
            .fp => |*f| f.def_lit = try self.combineDefLits(ld, f.def_lit),
            .rounding_mode => |*rm| rm.def_lit = try self.combineDefLits(ld, rm.def_lit),
            .uf => |*u| u.def_lit = try self.combineDefLits(ld, u.def_lit),
            .array => |*a| a.def_lit = try self.combineDefLits(ld, a.def_lit),
            .datatype => |*d| d.def_lit = try self.combineDefLits(ld, d.def_lit),
            .string => |*s| s.def_lit = try self.combineDefLits(ld, s.def_lit),
            .reglan => |*r| r.def_lit = try self.combineDefLits(ld, r.def_lit),
        }
    }

    fn assertGuardedByActiveBranches(self: *SmtLibRunner, body_lit: sat.Lit) SmtLibError!void {
        if (self.nra_branch_guards.items.len == 0) {
            try self.smt.assertLit(body_lit);
            return;
        }
        var cl: std.ArrayList(sat.Lit) = .empty;
        defer cl.deinit(self.allocator);
        try cl.ensureTotalCapacity(self.allocator, self.nra_branch_guards.items.len + 1);
        for (self.nra_branch_guards.items) |gl| {
            try appendUniqueLit(&cl, self.allocator, sat.neg(gl));
        }
        try appendUniqueLit(&cl, self.allocator, body_lit);
        try self.smt.assertClause(cl.items);
    }

    fn flushPendingAssumptionNraSnap(self: *SmtLibRunner) void {
        if (self.pending_assumption_nra_snap) |snap| {
            self.pending_assumption_nra_snap = null;
            self.restoreNraScopeSnap(snap);
        }
    }

    fn flushRetiredAssumptionGuards(self: *SmtLibRunner) SmtLibError!void {
        if (self.retired_assumption_guards.items.len == 0 and self.pending_assumption_nra_snap == null) return;
        if (self.retired_assumption_guards.items.len > 0) {
            self.smt.backtrackToRoot();
            const saved_scopes = self.smt.sat.scope_lits.items.len;
            self.smt.sat.scope_lits.items.len = 0;
            defer self.smt.sat.scope_lits.items.len = saved_scopes;
            while (self.retired_assumption_guards.items.len > 0) {
                const gl = self.retired_assumption_guards.items[self.retired_assumption_guards.items.len - 1];
                try self.smt.assertLit(sat.neg(gl));
                _ = self.retired_assumption_guards.pop();
            }
        }
        self.flushPendingAssumptionNraSnap();
    }

    fn collectNraReqVars(self: *const SmtLibRunner, a: *const LinearReal, b: *const LinearReal) Allocator.Error![]u32 {
        var req: std.ArrayList(u32) = .empty;
        errdefer req.deinit(self.allocator);
        for (a.terms.items) |t| try appendUniqueU32(&req, self.allocator, t.var_id);
        for (b.terms.items) |t| try appendUniqueU32(&req, self.allocator, t.var_id);
        if (a.has_exact_rat) {
            for (a.rat_terms.items) |t| try appendUniqueU32(&req, self.allocator, t.var_id);
        }
        if (b.has_exact_rat) {
            for (b.rat_terms.items) |t| try appendUniqueU32(&req, self.allocator, t.var_id);
        }
        if (req.items.len == 0) return &.{};
        return req.toOwnedSlice(self.allocator);
    }

    fn mkNraAtomWithReqExact(
        self: *SmtLibRunner,
        terms: []const nia_mod.NraSolver.Term,
        rhs: f64,
        strict_pos: bool,
        strict_neg: bool,
        req_vars: []const u32,
        rat_terms: []const rat_simplex.Term,
        rat_rhs: *const rat_simplex.BigRat,
        has_exact_rat: bool,
    ) SmtLibError!sat.Lit {
        const lit = try self.smt.newBoolVar();
        const copy = try self.allocator.dupe(nia_mod.NraSolver.Term, terms);
        errdefer self.allocator.free(copy);
        const req_copy: []u32 = if (req_vars.len > 0) try self.allocator.dupe(u32, req_vars) else &.{};
        errdefer if (req_copy.len > 0) self.allocator.free(req_copy);
        const bg_copy: []sat.Lit = if (self.nra_branch_guards.items.len > 0)
            try self.allocator.dupe(sat.Lit, self.nra_branch_guards.items)
        else
            &.{};
        errdefer if (bg_copy.len > 0) self.allocator.free(bg_copy);

        var rt_copy: []rat_simplex.Term = &.{};
        var rt_built: usize = 0;
        var rt_owned = true;
        errdefer if (rt_owned) {
            for (rt_copy[0..rt_built]) |*t| t.deinit();
            if (rt_copy.len > 0) self.allocator.free(rt_copy);
        };
        var rr_copy = rat_simplex.BigRat.zero;
        errdefer rr_copy.deinit();
        if (has_exact_rat) {
            if (rat_terms.len > 0) {
                rt_copy = try self.allocator.alloc(rat_simplex.Term, rat_terms.len);
                for (rat_terms, 0..) |*t, i| {
                    rt_copy[i] = try t.clone(self.allocator);
                    rt_built = i + 1;
                }
            }
            rr_copy = try rat_rhs.clone(self.allocator);
        }
        try self.nra_atoms.append(self.allocator, .{
            .pos_lit = lit,
            .terms = copy,
            .rhs = rhs,
            .strict_pos = strict_pos,
            .strict_neg = strict_neg,
            .req_vars = req_copy,
            .branch_guards = bg_copy,
            .rat_terms = rt_copy,
            .rat_rhs = rr_copy,
            .has_exact_rat = has_exact_rat,
        });
        rt_owned = false;
        return lit;
    }

    fn mkNraAtomWithReq(
        self: *SmtLibRunner,
        terms: []const nia_mod.NraSolver.Term,
        rhs: f64,
        strict_pos: bool,
        strict_neg: bool,
        req_vars: []const u32,
    ) SmtLibError!sat.Lit {
        return self.mkNraAtomWithReqExact(terms, rhs, strict_pos, strict_neg, req_vars, &.{}, &rat_simplex.BigRat.zero, false);
    }

    fn mkNraAtom(self: *SmtLibRunner, terms: []const nia_mod.NraSolver.Term, rhs: f64, strict_pos: bool, strict_neg: bool) SmtLibError!sat.Lit {
        return self.mkNraAtomWithReq(terms, rhs, strict_pos, strict_neg, &.{});
    }

    fn mkRawNraEqVar(self: *SmtLibRunner, lr: *const LinearReal, rv: u32) SmtLibError!sat.Lit {
        var vr: LinearReal = .{};
        defer vr.deinit(self.allocator);
        try vr.appendUnitVar(self.allocator, rv);
        const le = try self.mkRawRealCmp("<=", lr, &vr);
        const ge = try self.mkRawRealCmp(">=", lr, &vr);
        return self.smt.mkAnd(le, ge);
    }

    fn mkRawRealCmp(self: *SmtLibRunner, op: []const u8, a: *const LinearReal, b: *const LinearReal) SmtLibError!sat.Lit {
        const req_vars = try self.collectNraReqVars(a, b);
        defer if (req_vars.len > 0) self.allocator.free(req_vars);
        var diff = try a.clone(self.allocator);
        defer diff.deinit(self.allocator);
        if (diff.has_exact_rat and b.has_exact_rat) {
            try diff.addScaled(self.allocator, b, -1.0); // a - b
        } else if (diff.canAddScaledExact(b, -1.0) and
            (try diff.matchesF64Exact(self.allocator)) and
            (try b.matchesF64Exact(self.allocator)))
        {
            try diff.addScaled(self.allocator, b, -1.0); // a - b
        } else {
            self.had_inexact_real_split = true;
            const fv = try self.realToFreshVar(b);
            try diff.appendVar(self.allocator, fv, -1.0, &rat_simplex.BigRat.neg_one);
        }
        // Fold variable-free exact-rational (and finite constant) comparisons directly to `true_lit` / `false_lit`!
        if (diff.isConstRat()) |rc| {
            const holds = if (std.mem.eql(u8, op, "<="))
                !rc.isPos()
            else if (std.mem.eql(u8, op, "<"))
                rc.isNeg()
            else if (std.mem.eql(u8, op, ">="))
                !rc.isNeg()
            else
                rc.isPos();
            return if (holds) self.true_lit else sat.neg(self.true_lit);
        } else if (diff.isConst()) |c| {
            if (std.math.isFinite(c)) {
                const holds = if (std.mem.eql(u8, op, "<="))
                    c <= 0.0
                else if (std.mem.eql(u8, op, "<"))
                    c < 0.0
                else if (std.mem.eql(u8, op, ">="))
                    c >= 0.0
                else
                    c > 0.0;
                return if (holds) self.true_lit else sat.neg(self.true_lit);
            }
        }
        if (!(try diff.matchesF64Exact(self.allocator))) {
            self.had_inexact_real_split = true;
        }
        if (std.mem.eql(u8, op, "<=") or std.mem.eql(u8, op, "<")) {
            const eff_exact = diff.has_exact_rat or (diff.terms.items.len == 0 and diff.constant == 0.0);
            var neg_rc = if (diff.has_exact_rat) try diff.rat_const.neg(self.allocator) else rat_simplex.BigRat.zero;
            defer neg_rc.deinit();
            const is_strict = std.mem.eql(u8, op, "<");
            return self.mkNraAtomWithReqExact(diff.terms.items, -diff.constant, is_strict, !is_strict, req_vars, if (diff.has_exact_rat) diff.rat_terms.items else &.{}, &neg_rc, eff_exact);
        }
        var neg_d: LinearReal = .{};
        defer neg_d.deinit(self.allocator);
        try neg_d.addScaled(self.allocator, &diff, -1.0);
        const eff_exact = neg_d.has_exact_rat or (neg_d.terms.items.len == 0 and neg_d.constant == 0.0);
        var neg_rc = if (neg_d.has_exact_rat) try neg_d.rat_const.neg(self.allocator) else rat_simplex.BigRat.zero;
        defer neg_rc.deinit();
        const is_strict = std.mem.eql(u8, op, ">");
        return self.mkNraAtomWithReqExact(neg_d.terms.items, -neg_d.constant, is_strict, !is_strict, req_vars, if (neg_d.has_exact_rat) neg_d.rat_terms.items else &.{}, &neg_rc, eff_exact);
    }

    fn evalRealEq(self: *SmtLibRunner, a: *const LinearReal, b: *const LinearReal) SmtLibError!sat.Lit {
        const comb_def = try self.combineDefLits(a.def_lit, b.def_lit);
        if (comb_def) |dl| {
            if (dl == sat.neg(self.true_lit)) return dl;
            const bg_mark = self.nra_branch_guards.items.len;
            defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
            try self.pushUniqueBranchGuard(dl);
            const le = try self.mkRawRealCmp("<=", a, b);
            const ge = try self.mkRawRealCmp(">=", a, b);
            const rel = try self.smt.mkAnd(le, ge);
            return self.smt.mkAnd(dl, rel);
        }
        const le = try self.mkRawRealCmp("<=", a, b);
        const ge = try self.mkRawRealCmp(">=", a, b);
        return self.smt.mkAnd(le, ge);
    }

    fn evalRealCmp(self: *SmtLibRunner, op: []const u8, a: *const LinearReal, b: *const LinearReal) SmtLibError!sat.Lit {
        const comb_def = try self.combineDefLits(a.def_lit, b.def_lit);
        if (comb_def) |dl| {
            if (dl == sat.neg(self.true_lit)) return dl;
            const bg_mark = self.nra_branch_guards.items.len;
            defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
            try self.pushUniqueBranchGuard(dl);
            const rel = try self.mkRawRealCmp(op, a, b);
            return self.smt.mkAnd(dl, rel);
        }
        return self.mkRawRealCmp(op, a, b);
    }

    // --- `check-sat`, `check-sat-assuming`, Portfolio, QF_NRA, & UNSAT Core ---

    fn handleCheckSatAssuming(self: *SmtLibRunner, items: []const SExpr) SmtLibError!smt_mod.SolveResult {
        try self.flushRetiredAssumptionGuards();
        self.smt.backtrackToRoot();
        var assumps: std.ArrayList(sat.Lit) = .empty;
        defer assumps.deinit(self.allocator);
        try assumps.ensureTotalCapacity(self.allocator, items.len);
        try self.retired_assumption_guards.ensureUnusedCapacity(self.allocator, items.len);

        const assume_snap = self.captureNraScopeSnap();
        var guards_queued = false;
        var snap_handed_off = false;
        errdefer {
            if (!guards_queued) {
                self.retired_assumption_guards.appendSliceAssumeCapacity(assumps.items);
            }
            if (!snap_handed_off) {
                self.restoreNraScopeSnap(assume_snap);
            }
        }

        const bg_mark = self.nra_branch_guards.items.len;
        defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);

        for (items) |it| {
            const guard_lit = try self.smt.newBoolVar();
            self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
            try self.nra_branch_guards.append(self.allocator, guard_lit);
            const body_lit = try self.evalBool(it);
            self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
            try self.smt.assertClause(&.{ sat.neg(guard_lit), body_lit });
            self.smt.sat.freezeVar(sat.varOf(guard_lit));
            assumps.appendAssumeCapacity(guard_lit);
        }

        const res = try self.runCheckSatOrOptimizeWithSExprAssumptions(assumps.items, items);
        if (res != .unsat or items.len == 0) {
            self.pending_assumption_nra_snap = assume_snap;
            snap_handed_off = true;
            self.retired_assumption_guards.appendSliceAssumeCapacity(assumps.items);
            guards_queued = true;
            if (res != .sat) {
                try self.flushRetiredAssumptionGuards();
            }
            return res;
        }

        // Fast conflict-driven core pruning via `sat.unsatCore()` (`analyzeFinal` — `0` extra solves!):
        const raw_core = self.smt.sat.unsatCore();
        var cand_assumps: std.ArrayList(sat.Lit) = .empty;
        defer cand_assumps.deinit(self.allocator);
        for (assumps.items) |al| {
            var hit = (raw_core.len == 0);
            for (raw_core) |cl| if (cl == al) {
                hit = true;
                break;
            };
            if (!hit) continue;
            var dup = false;
            for (cand_assumps.items) |prev| if (prev == al) {
                dup = true;
                break;
            };
            if (!dup) try cand_assumps.append(self.allocator, al);
        }

        var min_extra: std.ArrayList(sat.Lit) = .empty;
        defer min_extra.deinit(self.allocator);

        if (cand_assumps.items.len == 1 and raw_core.len == 1 and !self.smt.sat.unsat_at_root and self.named_assertions.items.len == 0) {
            // Single conflict assumption from `analyzeFinal` at non-root level is provably 1-minimal (`0` extra solves!)!
            try min_extra.append(self.allocator, cand_assumps.items[0]);
        } else if (cand_assumps.items.len > 0) {
            var bg_named: std.ArrayList(sat.Lit) = .empty;
            defer bg_named.deinit(self.allocator);
            for (self.named_assertions.items) |na| {
                if (!na.tracked_in_core) continue;
                for (self.last_unsat_core_names.items) |cnm| {
                    if (std.mem.eql(u8, na.name, cnm)) {
                        try bg_named.append(self.allocator, na.lit);
                        break;
                    }
                }
            }
            const saved_bv_conf = try self.allocator.dupe(smt_mod.BvPropNodeId, self.smt.last_bv_prop_conflict_nodes.items);
            defer self.allocator.free(saved_bv_conf);
            if ((try self.runCheckSatRaw(bg_named.items)) != .unsat) {
                if (cand_assumps.items.len == 1) {
                    try min_extra.append(self.allocator, cand_assumps.items[0]);
                } else {
                    try self.quickXplainRunnerRec(&bg_named, cand_assumps.items, &min_extra);
                }
            }
            if (self.smt.last_bv_prop_conflict_nodes.items.len == 0 and saved_bv_conf.len > 0) {
                try self.smt.last_bv_prop_conflict_nodes.appendSlice(self.allocator, saved_bv_conf);
            }
        }

        // Format ONLY the assumptions that survived into `min_extra`!
        self.smt.last_unsat_assumptions.clearRetainingCapacity();
        for (min_extra.items) |ml| {
            try self.smt.last_unsat_assumptions.append(self.allocator, ml);
        }
        for (items, 0..) |it, idx| {
            const al = assumps.items[idx];
            var in_core = false;
            for (min_extra.items) |cl| if (cl == al) {
                in_core = true;
                break;
            };
            if (!in_core) continue;

            var label_buf: std.ArrayList(u8) = .empty;
            errdefer label_buf.deinit(self.allocator);
            var lw = ListWriter{ .allocator = self.allocator, .list = &label_buf };
            try writeSExpr(&lw, it);
            const label = try label_buf.toOwnedSlice(self.allocator);
            errdefer self.allocator.free(label);

            var already_assumed = false;
            for (self.last_assuming_core_texts.items) |ex| if (std.mem.eql(u8, ex, label)) {
                already_assumed = true;
                break;
            };
            if (!already_assumed) {
                const copy_a = try self.allocator.dupe(u8, label);
                errdefer self.allocator.free(copy_a);
                try self.last_assuming_core_texts.append(self.allocator, copy_a);
            }

            var already_named = false;
            for (self.last_unsat_core_names.items) |ex| if (std.mem.eql(u8, ex, label)) {
                already_named = true;
                break;
            };
            if (!already_named) {
                try self.last_unsat_core_names.append(self.allocator, label);
            } else {
                self.allocator.free(label);
            }
        }
        self.pending_assumption_nra_snap = assume_snap;
        snap_handed_off = true;
        self.retired_assumption_guards.appendSliceAssumeCapacity(assumps.items);
        guards_queued = true;
        try self.flushRetiredAssumptionGuards();
        return res;
    }

    fn canUsePurePortfolio(self: *const SmtLibRunner, extra_assumps: []const sat.Lit) bool {
        if (self.portfolio_threads <= 1 or extra_assumps.len > 0) return false;
        if (self.opt_produce_unsat_cores) return false;
        if (self.smt.sat.scope_lits.items.len > 0) return false;
        if (self.smt.euf.app_terms.items.len > 0 or self.smt.euf_atoms.items.len > 0) return false;
        if (self.smt.lia_atoms.items.len > 0 or self.smt.shared_int_terms.items.len > 0) return false;
        if (self.smt.quant.hasAxioms() or self.smt.mbqi.hasAxioms()) return false;
        if (self.smt.strings.hasStrings() or self.smt.datatypes.hasDatatypes()) return false;
        if (self.hasNraState() or self.smt.bv_prop_atoms.items.len > 0) return false;
        if (self.fp_engine.atoms.items.len > 0 or self.fp_engine.var_nodes.items.len > 0) return false;
        return true;
    }

    fn runPortfolioCheckSat(self: *SmtLibRunner) SmtLibError!smt_mod.SolveResult {
        try self.smt.syncVarTables();
        const want_proof = self.opt_produce_proofs or self.smt.enable_proof_log;
        if (self.smt.sat.unsat_at_root) return .unsat;
        self.smt.sat.backtrack(0);

        var cnf = portfolio_mod.CnfFormula.init(self.allocator);
        defer cnf.deinit();
        cnf.num_vars = @intCast(self.smt.sat.varCount());
        if (want_proof and self.smt.sat.orig_clauses_log.items.len > 0) {
            for (self.smt.sat.orig_clauses_log.items) |cl| {
                try cnf.addClause(cl);
            }
        } else {
            // Root unit literals on level-0 trail:
            for (self.smt.sat.trail.items) |ulit| {
                try cnf.addClause(&.{ulit});
            }
            // Active original & learned clauses:
            for (self.smt.sat.clauses.items) |hdr| {
                if (hdr.flags.deleted) continue;
                const lits = self.smt.sat.clause_lits.items[hdr.offset..][0..hdr.len];
                try cnf.addClause(lits);
            }
        }

        var pres = (if (want_proof)
            portfolio_mod.PortfolioSolver.solveWithProof(self.allocator, &cnf, self.portfolio_threads)
        else
            portfolio_mod.PortfolioSolver.solve(self.allocator, &cnf, self.portfolio_threads)) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.InvalidVar => return error.InvalidVar,
            else => return error.ResourceLimit,
        };
        defer pres.deinit();
        if (pres.result == .sat) {
            for (pres.model, 0..) |val, v| {
                if (v < self.smt.sat.assigns.items.len) {
                    self.smt.sat.assigns.items[v] = if (val) 1 else 2;
                }
            }
        } else if (pres.result == .unsat and pres.proof_bundle != null) {
            self.last_portfolio_proof = pres.proof_bundle;
            pres.proof_bundle = null;
        }
        return pres.result;
    }

    /// Formats the latest QuickXplain-minimized UNSAT core as `"(a1 a2 ...)"` (without trailing newline).
    pub fn getUnsatCoreToString(self: *const SmtLibRunner, allocator: Allocator) Allocator.Error![]u8 {
        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(allocator);
        try out.append(allocator, '(');
        for (self.last_unsat_core_names.items, 0..) |nm, i| {
            if (i > 0) try out.append(allocator, ' ');
            try out.appendSlice(allocator, nm);
        }
        try out.append(allocator, ')');
        return out.toOwnedSlice(allocator);
    }

    /// Exports the latest UNSAT proof bundle (either from parallel `PortfolioSolver.solveWithProof`,
    /// direct root `SmtSolver.buildProof`, or core-guided root proof replay over the QuickXplain MUS
    /// across `QF_LIA`, `QF_BV`, `QF_ABV`, `QF_SLIA`, and `QF_FP`).
    pub fn buildProof(self: *const SmtLibRunner, allocator: Allocator) (Allocator.Error || error{ProofUnavailable})!proof_io.OwnedProofBundle {
        if (self.last_solve_kind != .standard_smt or self.last_result != .unsat) {
            return error.ProofUnavailable;
        }
        if (self.last_portfolio_proof) |*pb| {
            const bin = try proof_io.serializeBinary(allocator, pb.asProblem(), pb.cert);
            defer allocator.free(bin);
            var out_b = proof_io.deserializeBinary(allocator, bin) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.InvalidFormat, error.UnexpectedEof => return error.ProofUnavailable,
            };
            errdefer out_b.deinit();
            if (!(try out_b.verifyChecked())) return error.ProofUnavailable;
            return out_b;
        }
        var direct = try self.smt.buildProof(allocator);
        var owns_direct = true;
        errdefer if (owns_direct) direct.deinit();
        if (try direct.verifyChecked()) {
            owns_direct = false;
            return direct;
        }
        if (self.in_core_replay or self.replay_log.items.len == 0) {
            return error.ProofUnavailable;
        }
        owns_direct = false;
        direct.deinit();
        var replayed = try self.replayCoreProof(allocator);
        errdefer replayed.deinit();
        if (!(try replayed.verifyChecked())) return error.ProofUnavailable;
        return replayed;
    }

    fn replayCoreProof(self: *const SmtLibRunner, allocator: Allocator) Allocator.Error!proof_io.OwnedProofBundle {
        var script: std.ArrayList(u8) = .empty;
        defer script.deinit(allocator);
        var lw = ListWriter{ .allocator = allocator, .list = &script };

        for (self.replay_log.items) |entry| {
            if (!entry.is_assert) {
                try lw.writeAll(entry.text);
                try lw.writeAll("\n");
            } else if (entry.named_label) |lbl| {
                var in_core = false;
                for (self.last_unsat_core_names.items) |cnm| {
                    if (std.mem.eql(u8, cnm, lbl)) {
                        in_core = true;
                        break;
                    }
                }
                if (in_core) {
                    try lw.print("(assert {s})\n", .{entry.text});
                }
            } else {
                try lw.print("(assert {s})\n", .{entry.text});
            }
        }
        for (self.last_assuming_core_texts.items) |atext| {
            try lw.print("(assert {s})\n", .{atext});
        }

        var sub = try SmtLibRunner.initWithProofLog(allocator);
        defer sub.deinit();
        sub.in_core_replay = true;
        // Lower `<= 64`-bit `QF_BV` / `QF_ABV` / `QF_BVLIA` to exact AIG Tseitin clauses for 624L `ProofChecker` verification!
        sub.opt_bv_word_prop = false;
        sub.opt_bv_word_prop_explicit = true;
        sub.opt_produce_proofs = true;

        var discard: std.ArrayList(u8) = .empty;
        defer discard.deinit(allocator);
        var dw = ListWriter{ .allocator = allocator, .list = &discard };

        sub.run(script.items, &dw) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return self.smt.buildProof(allocator),
        };
        const r = sub.checkSatDirect() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return self.smt.buildProof(allocator),
        };
        if (r != .unsat) return self.smt.buildProof(allocator);
        return sub.smt.buildProof(allocator);
    }

    fn runCheckSatRaw(self: *SmtLibRunner, assumps: []const sat.Lit) SmtLibError!smt_mod.SolveResult {
        if (self.fp_engine.atoms.items.len > 0 or self.fp_engine.var_nodes.items.len > 0) {
            return self.solveFpLoop(assumps);
        }
        if (self.hasNraState()) {
            return self.solveNraLoop(assumps);
        }
        const prev_simp = self.smt.bv_simp_ref;
        self.smt.bv_simp_ref = if (self.enable_bv_simplify) &self.bv_simp else null;
        defer self.smt.bv_simp_ref = prev_simp;
        return self.smt.checkSatWithAssumptions(assumps);
    }

    fn runCheckSatOrOptimize(self: *SmtLibRunner, extra_assumptions: []const sat.Lit) SmtLibError!smt_mod.SolveResult {
        return self.runCheckSatOrOptimizeWithSExprAssumptions(extra_assumptions, &.{});
    }

    fn runCheckSatOrOptimizeWithSExprAssumptions(
        self: *SmtLibRunner,
        extra_assumptions: []const sat.Lit,
        extra_assumption_sexprs: []const SExpr,
    ) SmtLibError!smt_mod.SolveResult {
        self.smt.clearOptimizationModel();
        self.last_result = null;
        try self.flushRetiredAssumptionGuards();
        self.last_solve_kind = .standard_smt;
        if (self.last_portfolio_proof) |*pb| {
            pb.deinit();
            self.last_portfolio_proof = null;
        }
        self.last_obj_outcomes.clearRetainingCapacity();
        self.last_trans_obj_bounds.clearRetainingCapacity();
        self.last_trans_obj_statuses.clearRetainingCapacity();
        self.last_maxsmt_cost = null;
        for (self.last_unsat_core_names.items) |nm| self.allocator.free(nm);
        self.last_unsat_core_names.clearRetainingCapacity();
        for (self.last_assuming_core_texts.items) |at| self.allocator.free(at);
        self.last_assuming_core_texts.clearRetainingCapacity();
        if (self.last_fp_node_vals) |fv| {
            self.allocator.free(fv);
            self.last_fp_node_vals = null;
        }
        if (self.last_fp_rm_vals) |rv| {
            self.allocator.free(rv);
            self.last_fp_rm_vals = null;
        }
        self.last_fp_from_softfloat = false;
        if (self.last_nra_model) |m| {
            self.allocator.free(m);
            self.last_nra_model = null;
        }
        if (self.last_exact_real_model) |em| {
            for (em) |*v| v.deinit();
            if (em.len > 0) self.allocator.free(em);
            self.last_exact_real_model = null;
        }
        self.clearExactIntModel();

        // Gather tracked `:named` core assumptions + `extra_assumptions`:
        var all_assumps: std.ArrayList(sat.Lit) = .empty;
        defer all_assumps.deinit(self.allocator);
        for (self.named_assertions.items) |na| {
            if (na.tracked_in_core) try all_assumps.append(self.allocator, na.lit);
        }
        try all_assumps.appendSlice(self.allocator, extra_assumptions);

        if (self.trans_objectives.items.len > 0) {
            self.last_solve_kind = .trans_omt;
            if (self.smt.sat.unsat_at_root) {
                for (self.trans_objectives.items) |_| {
                    try self.last_trans_obj_bounds.append(self.allocator, trans_mod.RealInterval.empty_set);
                    try self.last_trans_obj_statuses.append(self.allocator, .unsat);
                }
                return .unsat;
            }
            if (self.trans_objectives.items.len > 1) {
                // Multi-objective transcendental optimization is not jointly/lexicographically coupled;
                // check if the constraint set is provably UNSAT, otherwise fail closed to `unknown`!
                var first_ores = try self.optimizeTranscendentalInternal(
                    self.trans_objectives.items[0].expr_text,
                    self.trans_objectives.items[0].direction,
                    all_assumps.items,
                    extra_assumption_sexprs,
                    null,
                    null,
                );
                defer first_ores.deinit(self.allocator);
                if (first_ores.status == .unsat) {
                    for (self.trans_objectives.items) |_| {
                        try self.last_trans_obj_bounds.append(self.allocator, trans_mod.RealInterval.empty_set);
                        try self.last_trans_obj_statuses.append(self.allocator, .unsat);
                    }
                    if (extra_assumptions.len > 0 or self.named_assertions.items.len > 0) {
                        if ((try self.runCheckSatRaw(all_assumps.items)) == .unsat) {
                            try self.populateMinimizedNamedUnsatCore(extra_assumptions);
                        }
                    }
                    return .unsat;
                }
                for (self.trans_objectives.items) |_| {
                    try self.last_trans_obj_bounds.append(self.allocator, trans_mod.RealInterval.entire);
                    try self.last_trans_obj_statuses.append(self.allocator, .unknown);
                }
                return .unknown;
            }
            const tobj = self.trans_objectives.items[0];
            var ores = try self.optimizeTranscendentalInternal(
                tobj.expr_text,
                tobj.direction,
                all_assumps.items,
                extra_assumption_sexprs,
                null,
                null,
            );
            defer ores.deinit(self.allocator);
            switch (ores.status) {
                .unsat => {
                    try self.last_trans_obj_bounds.append(self.allocator, trans_mod.RealInterval.empty_set);
                    try self.last_trans_obj_statuses.append(self.allocator, .unsat);
                    if (extra_assumptions.len > 0 or self.named_assertions.items.len > 0) {
                        // Populate `:named` / assumption unsat core when refutable at SMT level too:
                        if ((try self.runCheckSatRaw(all_assumps.items)) == .unsat) {
                            try self.populateMinimizedNamedUnsatCore(extra_assumptions);
                        }
                    }
                    return .unsat;
                },
                .unknown => {
                    try self.last_trans_obj_bounds.append(self.allocator, ores.opt_bounds);
                    try self.last_trans_obj_statuses.append(self.allocator, .unknown);
                    return .unknown;
                },
                .sat => {
                    try self.last_trans_obj_bounds.append(self.allocator, ores.opt_bounds);
                    try self.last_trans_obj_statuses.append(self.allocator, .sat);
                    try self.populateNraModelFromTransWitness(ores.witness);
                    return .sat;
                },
            }
        }

        if (self.soft_clauses.items.len == 0 and self.objectives.items.len == 0) {
            if (self.canUsePurePortfolio(all_assumps.items) and
                self.fp_engine.atoms.items.len == 0 and self.fp_engine.var_nodes.items.len == 0 and
                !self.hasNraState())
            {
                return self.runPortfolioCheckSat();
            }
            const res = try self.runCheckSatRaw(all_assumps.items);
            if (res == .unsat) {
                try self.populateMinimizedNamedUnsatCore(extra_assumptions);
            }
            return res;
        }

        // All hard assumptions and optimization-only constraints belong to a
        // temporary scope, including the direct optimizers' nested scopes.
        const depth = self.smt.sat.scope_lits.items.len;
        try self.smt.push();
        errdefer if (self.smt.sat.scope_lits.items.len > depth) self.smt.pop() catch {};
        for (all_assumps.items) |al| try self.smt.assertLit(al);
        const status = try self.solveLinearOptimization();
        if (status == .sat) try self.smt.popPreservingModel() else try self.smt.pop();

        if (status == .unsat) {
            // Internal activation literals are not user assumptions. Rebuild
            // the proof/core on the CLEAN hard problem after rollback.
            if ((try self.smt.checkSatWithAssumptions(all_assumps.items)) != .unsat) return .unknown;
            if (self.opt_produce_unsat_cores and all_assumps.items.len > 0) {
                try self.populateMinimizedNamedUnsatCore(extra_assumptions);
                // Core minimization runs probes; restore the all-assumption
                // core for check-sat-assuming's subsequent extra-core pruning.
                if ((try self.smt.checkSatWithAssumptions(all_assumps.items)) != .unsat) return .unknown;
            }
        }
        return status;
    }

    fn solveLinearOptimization(self: *SmtLibRunner) SmtLibError!smt_mod.SolveResult {
        if (self.soft_clauses.items.len > 0) {
            var maxsmt = omt_mod.MaxSmtOptimizer.init(self.allocator, &self.smt);
            defer maxsmt.deinit();
            for (self.soft_clauses.items) |sc| try maxsmt.addSoft(sc.lit, sc.weight);
            var mres = try maxsmt.solve();
            defer mres.deinit(self.allocator);
            switch (mres) {
                .unsat => return .unsat,
                .unknown => return .unknown,
                .optimal => |opt| {
                    self.last_maxsmt_cost = opt.cost;
                    if (self.objectives.items.len > 0) try maxsmt.constrainPenaltyAtMost(opt.cost);
                },
            }
            if (self.objectives.items.len == 0) return .sat;
        }

        var omt = omt_mod.OmtOptimizer.init(self.allocator, &self.smt);
        defer omt.deinit();
        for (self.objectives.items) |obj| {
            try omt.addObjective(obj.direction, obj.terms, obj.constant);
        }
        const outs = try omt.solveLexicographic();
        defer self.allocator.free(outs);
        try self.last_obj_outcomes.appendSlice(self.allocator, outs);
        if (outs.len == 0) return self.smt.checkSat();
        return switch (outs[outs.len - 1]) {
            .optimal, .unbounded => .sat,
            .unsat => .unsat,
            .unknown => .unknown,
        };
    }

    fn populateMinimizedNamedUnsatCore(self: *SmtLibRunner, extra_assumptions: []const sat.Lit) SmtLibError!void {
        // 1. Collect candidate `:named` literals filtered by backward-cone `sat.unsatCore()`:
        var cands: std.ArrayList(sat.Lit) = .empty;
        defer cands.deinit(self.allocator);
        {
            const raw_core = self.smt.sat.unsatCore();
            for (self.named_assertions.items) |na| {
                if (!na.tracked_in_core) continue;
                var hit = (raw_core.len == 0);
                for (raw_core) |cl| if (cl == na.lit) {
                    hit = true;
                    break;
                };
                if (!hit) continue;
                var dup = false;
                for (cands.items) |prev| if (prev == na.lit) {
                    dup = true;
                    break;
                };
                if (!dup) try cands.append(self.allocator, na.lit);
            }
        }
        if (cands.items.len == 0) return;

        // 2. Check if unnamed assertions + `extra_assumptions` are already UNSAT without any `:named` assertion:
        if ((try self.runCheckSatRaw(extra_assumptions)) == .unsat) {
            return;
        }

        // 3. Run Junker's QuickXplain (`O(k log(n/k))`) to extract a strictly 1-minimal MUS!
        var min_lits: std.ArrayList(sat.Lit) = .empty;
        defer min_lits.deinit(self.allocator);
        if (cands.items.len == 1) {
            try min_lits.append(self.allocator, cands.items[0]);
        } else {
            var bg: std.ArrayList(sat.Lit) = .empty;
            defer bg.deinit(self.allocator);
            try bg.appendSlice(self.allocator, extra_assumptions);
            try self.quickXplainRunnerRec(&bg, cands.items, &min_lits);
        }

        for (self.named_assertions.items) |na| {
            if (!na.tracked_in_core) continue;
            var hit = false;
            for (min_lits.items) |ml| if (ml == na.lit) {
                hit = true;
                break;
            };
            if (hit) {
                var dup_name = false;
                for (self.last_unsat_core_names.items) |ex| if (std.mem.eql(u8, ex, na.name)) {
                    dup_name = true;
                    break;
                };
                if (!dup_name) {
                    const c = try self.allocator.dupe(u8, na.name);
                    errdefer self.allocator.free(c);
                    try self.last_unsat_core_names.append(self.allocator, c);
                }
            }
        }
    }

    fn quickXplainRunnerRec(
        self: *SmtLibRunner,
        bg: *std.ArrayList(sat.Lit),
        cands: []const sat.Lit,
        out_core: *std.ArrayList(sat.Lit),
    ) SmtLibError!void {
        if (cands.len == 0) return;
        if (cands.len == 1) {
            try out_core.append(self.allocator, cands[0]);
            return;
        }
        const mid = cands.len / 2;
        const c1 = cands[0..mid];
        const c2 = cands[mid..];

        const bg_mark = bg.items.len;
        defer bg.shrinkRetainingCapacity(bg_mark);
        try bg.appendSlice(self.allocator, c1);

        if ((try self.runCheckSatRaw(bg.items)) == .unsat) {
            var narrowed: std.ArrayList(sat.Lit) = .empty;
            defer narrowed.deinit(self.allocator);
            const rc = self.smt.sat.unsatCore();
            for (c1) |l| {
                var hit = (rc.len == 0);
                for (rc) |cl| if (cl == l) {
                    hit = true;
                    break;
                };
                if (hit) try narrowed.append(self.allocator, l);
            }
            bg.shrinkRetainingCapacity(bg_mark);
            return self.quickXplainRunnerRec(bg, narrowed.items, out_core);
        }

        var delta2: std.ArrayList(sat.Lit) = .empty;
        defer delta2.deinit(self.allocator);
        try self.quickXplainRunnerRec(bg, c2, &delta2);

        bg.shrinkRetainingCapacity(bg_mark);
        try bg.appendSlice(self.allocator, delta2.items);
        if ((try self.runCheckSatRaw(bg.items)) != .unsat) {
            try self.quickXplainRunnerRec(bg, c1, out_core);
        }
        try out_core.appendSlice(self.allocator, delta2.items);
    }

    fn hasMixedLiraVars(self: *const SmtLibRunner) bool {
        return self.real_var_is_int.count() > 0;
    }

    fn findTransDefForVar(self: *const SmtLibRunner, vid: u32) ?usize {
        for (self.trans_defs.items, 0..) |td, i| {
            if (td.out_var == vid) return i;
        }
        return null;
    }

    fn computeReachableNraVarsEx(
        self: *const SmtLibRunner,
        active_indices: []const usize,
        seed_extra_vars: []const u32,
        include_trans_req_vars: bool,
    ) Allocator.Error![]bool {
        const n = self.nra_solver.vars.items.len;
        const reach = try self.allocator.alloc(bool, n);
        @memset(reach, false);
        for (active_indices) |aidx| {
            const na = self.nra_atoms.items[aidx];
            for (na.terms) |t| if (t.var_id < n) {
                reach[t.var_id] = true;
            };
            for (na.rat_terms) |t| if (t.var_id < n) {
                reach[t.var_id] = true;
            };
            for (na.req_vars) |rv| if (rv < n) {
                if (include_trans_req_vars or self.findTransDefForVar(rv) == null) {
                    reach[rv] = true;
                }
            };
        }
        for (seed_extra_vars) |sv| if (sv < n) {
            reach[sv] = true;
        };
        var changed = true;
        while (changed) {
            changed = false;
            for (self.exact_nra_eqs.items) |eq| {
                const triggered = (eq.owner_var < n and reach[eq.owner_var]) or
                    (eq.aux_prod_var != null and eq.aux_prod_var.? < n and reach[eq.aux_prod_var.?]);
                if (!triggered) continue;
                if (eq.owner_var < n and !reach[eq.owner_var]) {
                    reach[eq.owner_var] = true;
                    changed = true;
                }
                if (eq.aux_prod_var) |pv| {
                    if (pv < n and !reach[pv]) {
                        reach[pv] = true;
                        changed = true;
                    }
                }
                for (eq.terms) |t| {
                    if (t.var_id < n and !reach[t.var_id]) {
                        reach[t.var_id] = true;
                        changed = true;
                    }
                }
            }
            for (self.nra_solver.prods.items) |p| {
                if (p.prod < n and reach[p.prod]) {
                    if (p.lhs < n and !reach[p.lhs]) {
                        reach[p.lhs] = true;
                        changed = true;
                    }
                    if (p.rhs < n and !reach[p.rhs]) {
                        reach[p.rhs] = true;
                        changed = true;
                    }
                }
            }
        }
        return reach;
    }

    fn computeReachableNraVars(
        self: *const SmtLibRunner,
        active_indices: []const usize,
        seed_extra_vars: []const u32,
    ) Allocator.Error![]bool {
        return self.computeReachableNraVarsEx(active_indices, seed_extra_vars, true);
    }

    const IntBoundLemma = struct {
        lia_var: u32,
        bound: i128,
        is_lower: bool, // true => lia_var >= bound; false => lia_var <= bound
    };

    const ExactLinearOutcome = union(enum) {
        sat: struct { f64_pt: []f64, exact_vals: []rat_simplex.BigRat },
        unsat: ?[]usize, // optional minimal Farkas conflict subset of `active_indices` positions (pure QF_LRA tautology!)
        propagate_bounds: []IntBoundLemma,
    };

    fn verifyExactReqTransDomains(
        self: *const SmtLibRunner,
        active_indices: []const usize,
        w: *const rat_simplex.PrimalWitness,
    ) Allocator.Error!bool {
        if (self.trans_defs.items.len == 0) return true;
        for (active_indices) |aidx| {
            const na = self.nra_atoms.items[aidx];
            for (na.req_vars) |rv| {
                const ti = self.findTransDefForVar(rv) orelse continue;
                const td = self.trans_defs.items[ti];
                if (td.op != .log and td.op != .rsqrt and td.op != .sqrt) continue;
                if (!td.has_exact_rat) return false;
                var acc = try td.arg_rat_const.clone(self.allocator);
                defer acc.deinit();
                for (td.arg_rat_terms) |*t| {
                    if (t.var_id < w.values.len) {
                        var prod = try rat_simplex.BigRat.mul(self.allocator, &t.coeff, &w.values[t.var_id]);
                        defer prod.deinit();
                        const next = try rat_simplex.BigRat.add(self.allocator, &acc, &prod);
                        acc.deinit();
                        acc = next;
                    }
                }
                const ok = if (td.op == .sqrt) !acc.isNeg() else acc.isPos();
                if (!ok) return false;
            }
        }
        return true;
    }

    /// Exact Infinite-Precision Rational Simplex & Mixed-Integer `QF_LIRA` Engine (`v1.8.0`):
    /// Decides pure linear rational (`QF_LRA`, `QF_RDL`, constant-scaled products/divisions) AND
    /// mixed `Int`+`Real` (`QF_LIRA`) systems with 100% independently verified primal witnesses & Farkas certificates!
    fn trySolveExactRationalLinear(
        self: *SmtLibRunner,
        active_indices: []const usize,
        active_signs: []const bool,
        active_lia_indices: []const usize,
        active_lia_signs: []const bool,
    ) Allocator.Error!?ExactLinearOutcome {
        if (!self.exact_nra_valid) return null;
        for (active_indices) |aidx| {
            if (!self.nra_atoms.items[aidx].has_exact_rat) return null;
        }
        const n = self.nra_solver.vars.items.len;
        const mixed = self.hasMixedLiraVars();

        var seed_vars: std.ArrayList(u32) = .empty;
        defer seed_vars.deinit(self.allocator);
        if (mixed) {
            var it = self.real_var_is_int.keyIterator();
            while (it.next()) |rvp| try seed_vars.append(self.allocator, rvp.*);
        }
        const reach = try self.computeReachableNraVarsEx(active_indices, seed_vars.items, false);
        defer if (n > 0) self.allocator.free(reach);

        // If any transcendental output variable genuinely appears in an active expression, defer to `TransSolver`.
        for (self.trans_defs.items) |td| {
            if (td.out_var < n and reach[td.out_var]) return null;
        }
        // Any partial `trans_def` referenced only in `req_vars` must carry exact rational arguments so its domain can be verified!
        if (self.trans_defs.items.len > 0) {
            for (active_indices) |aidx| {
                for (self.nra_atoms.items[aidx].req_vars) |rv| {
                    if (self.findTransDefForVar(rv)) |ti| {
                        const td = self.trans_defs.items[ti];
                        if ((td.op == .log or td.op == .rsqrt or td.op == .sqrt) and !td.has_exact_rat) return null;
                    }
                }
            }
        }

        // Fixpoint constant propagation over reachable `ExactLinearEq`s so constant-scaled `prod`s
        // (`1e-200 * 1e-200 * x`, `(/ x 3.0)`, 1022-digit dyadic scalars) reduce to pure exact linear equations!
        const pinned_const = try self.allocator.alloc(?rat_simplex.BigRat, n);
        defer {
            for (pinned_const) |*pc| if (pc.*) |*q| q.deinit();
            if (n > 0) self.allocator.free(pinned_const);
        }
        @memset(pinned_const, null);

        var prop_changed = true;
        while (prop_changed) {
            prop_changed = false;
            for (self.exact_nra_eqs.items) |eq| {
                const triggered = (eq.owner_var < n and reach[eq.owner_var]) or
                    (eq.aux_prod_var != null and eq.aux_prod_var.? < n and reach[eq.aux_prod_var.?]);
                if (!triggered) continue;
                var unknown_var: ?u32 = null;
                var unknown_coeff: ?*const rat_simplex.BigRat = null;
                var multiple_unknowns = false;
                var rhs_acc = try eq.rhs.clone(self.allocator);
                defer rhs_acc.deinit();
                for (eq.terms) |*t| {
                    if (t.var_id < n and pinned_const[t.var_id] != null) {
                        var p = try rat_simplex.BigRat.mul(self.allocator, &t.coeff, &pinned_const[t.var_id].?);
                        defer p.deinit();
                        const next = try rat_simplex.BigRat.sub(self.allocator, &rhs_acc, &p);
                        rhs_acc.deinit();
                        rhs_acc = next;
                    } else if (!t.coeff.isZero()) {
                        if (unknown_var == null) {
                            unknown_var = t.var_id;
                            unknown_coeff = &t.coeff;
                        } else {
                            multiple_unknowns = true;
                            break;
                        }
                    }
                }
                if (!multiple_unknowns and unknown_var != null) {
                    const uv = unknown_var.?;
                    if (uv < n and pinned_const[uv] == null) {
                        pinned_const[uv] = try rat_simplex.BigRat.div(self.allocator, &rhs_acc, unknown_coeff.?);
                        prop_changed = true;
                    }
                }
            }
            for (self.nra_solver.prods.items) |p| {
                if (p.prod >= n or !reach[p.prod]) continue;
                if (pinned_const[p.prod] != null) continue;
                if (p.lhs < n and p.rhs < n and pinned_const[p.lhs] != null and pinned_const[p.rhs] != null) {
                    pinned_const[p.prod] = try rat_simplex.BigRat.mul(self.allocator, &pinned_const[p.lhs].?, &pinned_const[p.rhs].?);
                    prop_changed = true;
                }
            }
        }

        // Check whether ANY reachable `prod` is still genuinely nonlinear (both factors non-constant)!
        for (self.nra_solver.prods.items) |p| {
            if (p.prod < n and reach[p.prod]) {
                if ((p.lhs >= n or pinned_const[p.lhs] == null) and (p.rhs >= n or pinned_const[p.rhs] == null)) {
                    return null;
                }
            }
        }

        // Fast Path (`v1.9.0`–`v1.10.0`): Persistent Warm-Basis Incremental Dual Simplex + Minimal Farkas Core
        // for pure `QF_LRA` / `QF_RDL` AND incremental `QF_LIRA` (when all mixed linear atoms reside in `nra_atoms`)!
        if (self.enable_inc_lra and self.exact_nra_eqs.items.len == 0 and self.nra_solver.prods.items.len == 0 and self.trans_defs.items.len == 0) {
            if (!mixed) {
                return try self.trySolveIncrementalPureLra(n, active_indices, active_signs);
            } else if (self.enable_inc_gmi_bnb and active_lia_indices.len == 0 and
                self.smt.euf.app_terms.items.len == 0 and
                self.smt.euf_atoms.items.len == 0 and
                self.smt.shared_int_terms.items.len == 0 and
                self.smt.bv_lia_bridges.items.len == 0 and
                self.aig_bit_to_lia_var.count() == 0 and
                !self.smt.strings.hasStrings() and
                !self.smt.quant.hasAxioms() and
                !self.smt.mbqi.hasAxioms())
            {
                return try self.trySolveIncrementalMixedLira(n, active_indices, active_signs);
            }
        }

        // Build exact `RationalSimplex` instance (plus extra columns for unshared `lia_var`s when `mixed`)!
        var extra_lia_to_col: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        defer extra_lia_to_col.deinit(self.allocator);

        var rs = rat_simplex.RationalSimplex.init(self.allocator);
        defer rs.deinit();
        rs.ensureVars(n);

        // Load active `NraAtom`s:
        for (active_indices, active_signs) |aidx, is_pos| {
            const na = self.nra_atoms.items[aidx];
            if (is_pos) {
                try rs.addConstraint(na.rat_terms, &na.rat_rhs, na.strict_pos);
            } else {
                try rs.addGe(na.rat_terms, &na.rat_rhs);
                if (na.strict_neg) {
                    // Replace last constraint's strict flag to exact strictness (`sum > rhs` <=> `-sum < -rhs`):
                    rs.constraints.items[rs.constraints.items.len - 1].strict = true;
                }
            }
        }

        // Load reachable `ExactLinearEq`s:
        for (self.exact_nra_eqs.items) |eq| {
            const triggered = (eq.owner_var < n and reach[eq.owner_var]) or
                (eq.aux_prod_var != null and eq.aux_prod_var.? < n and reach[eq.aux_prod_var.?]);
            if (!triggered) continue;
            try rs.addEq(eq.terms, &eq.rhs);
        }

        // Load reachable constant-propagated linear `prod`s (`prod == c_lhs * rhs` or `prod == c_rhs * lhs`):
        for (self.nra_solver.prods.items) |p| {
            if (p.prod >= n or !reach[p.prod]) continue;
            if (p.lhs < n and pinned_const[p.lhs] != null) {
                var neg_c = try pinned_const[p.lhs].?.neg(self.allocator);
                defer neg_c.deinit();
                const terms = [_]rat_simplex.Term{
                    .{ .var_id = p.prod, .coeff = rat_simplex.BigRat.one },
                    .{ .var_id = p.rhs, .coeff = neg_c },
                };
                try rs.addEq(&terms, &rat_simplex.BigRat.zero);
            } else if (p.rhs < n and pinned_const[p.rhs] != null) {
                var neg_c = try pinned_const[p.rhs].?.neg(self.allocator);
                defer neg_c.deinit();
                const terms = [_]rat_simplex.Term{
                    .{ .var_id = p.prod, .coeff = rat_simplex.BigRat.one },
                    .{ .var_id = p.lhs, .coeff = neg_c },
                };
                try rs.addEq(&terms, &rat_simplex.BigRat.zero);
            }
        }

        // If mixed `QF_LIRA`, load ALL active `smt.lia_atoms` mapped onto shared `nra_var`s (or fresh extra cols)!
        if (mixed) {
            for (active_lia_indices, active_lia_signs) |lidx, is_pos| {
                const la = self.smt.lia_atoms.items[lidx];
                const terms = try self.allocator.alloc(rat_simplex.Term, la.terms.len);
                var built: usize = 0;
                defer {
                    for (terms[0..built]) |*t| t.deinit();
                    if (terms.len > 0) self.allocator.free(terms);
                }
                for (la.terms, 0..) |lt, i| {
                    const col: u32 = if (self.int_to_real_var.get(lt.var_id)) |rv| rv else blk_c: {
                        if (extra_lia_to_col.get(lt.var_id)) |ec| break :blk_c ec;
                        const nc = rs.addVar();
                        try extra_lia_to_col.put(self.allocator, lt.var_id, nc);
                        break :blk_c nc;
                    };
                    const eff_c = if (is_pos) lt.coeff else -lt.coeff;
                    terms[i] = .{ .var_id = col, .coeff = try rat_simplex.BigRat.fromInt(self.allocator, eff_c) };
                    built = i + 1;
                }
                // `la` represents `sum <= rhs` when positive, `sum >= rhs + 1` <=> `-sum <= -(rhs + 1)` when negative!
                var rhs_r = if (is_pos)
                    try rat_simplex.BigRat.fromInt(self.allocator, la.rhs)
                else blk_r: {
                    var br = try rat_simplex.BigInt.fromInt(self.allocator, la.rhs);
                    defer br.deinit();
                    var p1 = try rat_simplex.BigInt.add(self.allocator, &br, &rat_simplex.BigInt.one);
                    defer p1.deinit();
                    break :blk_r rat_simplex.BigRat{ .num = try p1.neg(self.allocator), .den = rat_simplex.BigInt.one };
                };
                defer rhs_r.deinit();
                try rs.addLe(terms, &rhs_r);
            }

            const total_cols = rs.num_vars;
            const is_int_mask = try self.allocator.alloc(bool, total_cols);
            defer if (total_cols > 0) self.allocator.free(is_int_mask);
            @memset(is_int_mask, false);
            var rit = self.real_var_is_int.keyIterator();
            while (rit.next()) |rvp| if (rvp.* < total_cols) {
                is_int_mask[rvp.*] = true;
            };
            var eit = extra_lia_to_col.valueIterator();
            while (eit.next()) |cp| if (cp.* < total_cols) {
                is_int_mask[cp.*] = true;
            };

            const has_shared_int_theories = self.smt.euf_atoms.items.len > 0 or
                self.smt.euf.app_terms.items.len > 0 or
                self.smt.euf.diseqs.items.len > 0 or
                self.smt.bv_lia_bridges.items.len > 0 or
                self.aig_bit_to_lia_var.count() > 0 or
                self.smt.strings.hasStrings() or
                self.smt.quant.hasAxioms() or
                self.smt.mbqi.hasAxioms();

            if (has_shared_int_theories) {
                // First try pinning every shared `lia_var` to `self.smt.getIntValue(lv)` so EUF/BV/Strings/MBQI/Quant agree 100%!
                const base_len = rs.constraints.items.len;
                var pit = self.int_to_real_var.iterator();
                while (pit.next()) |kv| {
                    const lv = kv.key_ptr.*;
                    const rv = kv.value_ptr.*;
                    var val_r = try rat_simplex.BigRat.fromInt(self.allocator, self.smt.getIntValue(lv));
                    defer val_r.deinit();
                    const t = [_]rat_simplex.Term{.{ .var_id = rv, .coeff = rat_simplex.BigRat.one }};
                    try rs.addEq(&t, &val_r);
                }
                var pinned_res = try rs.solveMixedInteger(is_int_mask, 8, 256);
                while (rs.constraints.items.len > base_len) {
                    var popped = rs.constraints.pop().?;
                    popped.deinit(self.allocator);
                }
                if (pinned_res == .sat) {
                    var w = pinned_res.sat;
                    errdefer w.deinit(self.allocator);
                    if (!(try self.verifyExactReqTransDomains(active_indices, &w))) {
                        w.deinit(self.allocator);
                        return null;
                    }
                    return try self.finishExactWitness(n, &w, false, &extra_lia_to_col);
                }
                pinned_res.deinit(self.allocator);
                // Check if unpinned mixed system is globally UNSAT (safe regardless of EUF/BV/Strings/Quant/MBQI!):
                var unp_res = try rs.solveMixedInteger(is_int_mask, 8, 256);
                defer unp_res.deinit(self.allocator);
                if (unp_res == .unsat) return .{ .unsat = null };

                // When `pinned_res` failed but `unp_res` found an integer witness `w`, extract Farkas-certified
                // `Int` bound lemmas (`lv >= c` / `lv <= c`) implied by active constraints to feed back to `self.smt`
                // (enabling MBQI/Quant/EUF/BV/Strings to re-validate or refute on the next CDCL(T) round)!
                if (unp_res == .sat) {
                    const uw = &unp_res.sat;
                    var lemmas: std.ArrayList(IntBoundLemma) = .empty;
                    errdefer lemmas.deinit(self.allocator);
                    var excludes_current = false;
                    const safe_min: i128 = std.math.minInt(i128) + 2;
                    const safe_max: i128 = std.math.maxInt(i128) - 2;

                    var bit = self.int_to_real_var.iterator();
                    while (bit.next()) |kv| {
                        const lv = kv.key_ptr.*;
                        const rv = kv.value_ptr.*;
                        if (rv >= uw.values.len or !uw.values[rv].isInt()) continue;
                        const v0 = self.smt.getIntValue(lv);
                        const w_int_opt: ?i128 = switch (uw.values[rv].num) {
                            .small => |sv| sv,
                            .big => |m| m.toInt(i128) catch null,
                        };
                        var excluded_this = false;
                        if (w_int_opt) |w_int| {
                            if (w_int >= safe_min and w_int <= safe_max) {
                                // Test `rv <= w_int - 1` UNSAT => certified `lv >= w_int`:
                                {
                                    var rhs_r = try rat_simplex.BigRat.fromInt(self.allocator, w_int - 1);
                                    defer rhs_r.deinit();
                                    const t = [_]rat_simplex.Term{.{ .var_id = rv, .coeff = rat_simplex.BigRat.one }};
                                    try rs.addLe(&t, &rhs_r);
                                    var chk = try rs.solveMixedInteger(is_int_mask, 4, 128);
                                    var popped = rs.constraints.pop().?;
                                    popped.deinit(self.allocator);
                                    const is_u = (chk == .unsat);
                                    chk.deinit(self.allocator);
                                    if (is_u) {
                                        try lemmas.append(self.allocator, .{ .lia_var = lv, .bound = w_int, .is_lower = true });
                                        if (w_int > v0) {
                                            excludes_current = true;
                                            excluded_this = true;
                                        }
                                    }
                                }
                                // Test `rv >= w_int + 1` (`-rv <= -(w_int + 1)`) UNSAT => certified `lv <= w_int`:
                                {
                                    var rhs_r = try rat_simplex.BigRat.fromInt(self.allocator, -(w_int + 1));
                                    defer rhs_r.deinit();
                                    const t = [_]rat_simplex.Term{.{ .var_id = rv, .coeff = rat_simplex.BigRat.neg_one }};
                                    try rs.addLe(&t, &rhs_r);
                                    var chk = try rs.solveMixedInteger(is_int_mask, 4, 128);
                                    var popped = rs.constraints.pop().?;
                                    popped.deinit(self.allocator);
                                    const is_u = (chk == .unsat);
                                    chk.deinit(self.allocator);
                                    if (is_u) {
                                        try lemmas.append(self.allocator, .{ .lia_var = lv, .bound = w_int, .is_lower = false });
                                        if (w_int < v0) {
                                            excludes_current = true;
                                            excluded_this = true;
                                        }
                                    }
                                }
                            }
                        }
                        if (!excluded_this and v0 >= safe_min and v0 <= safe_max) {
                            // Fallback: test `rv <= v0` UNSAT => `lv >= v0 + 1`, or `rv >= v0` UNSAT => `lv <= v0 - 1`:
                            {
                                var rhs_r = try rat_simplex.BigRat.fromInt(self.allocator, v0);
                                defer rhs_r.deinit();
                                const t = [_]rat_simplex.Term{.{ .var_id = rv, .coeff = rat_simplex.BigRat.one }};
                                try rs.addLe(&t, &rhs_r);
                                var chk = try rs.solveMixedInteger(is_int_mask, 4, 128);
                                var popped = rs.constraints.pop().?;
                                popped.deinit(self.allocator);
                                const is_u = (chk == .unsat);
                                chk.deinit(self.allocator);
                                if (is_u) {
                                    try lemmas.append(self.allocator, .{ .lia_var = lv, .bound = v0 + 1, .is_lower = true });
                                    excludes_current = true;
                                    excluded_this = true;
                                }
                            }
                            if (!excluded_this) {
                                var rhs_r = try rat_simplex.BigRat.fromInt(self.allocator, -v0);
                                defer rhs_r.deinit();
                                const t = [_]rat_simplex.Term{.{ .var_id = rv, .coeff = rat_simplex.BigRat.neg_one }};
                                try rs.addLe(&t, &rhs_r);
                                var chk = try rs.solveMixedInteger(is_int_mask, 4, 128);
                                var popped = rs.constraints.pop().?;
                                popped.deinit(self.allocator);
                                const is_u = (chk == .unsat);
                                chk.deinit(self.allocator);
                                if (is_u) {
                                    try lemmas.append(self.allocator, .{ .lia_var = lv, .bound = v0 - 1, .is_lower = false });
                                    excludes_current = true;
                                }
                            }
                        }
                    }
                    if (excludes_current and lemmas.items.len > 0) {
                        return .{ .propagate_bounds = try lemmas.toOwnedSlice(self.allocator) };
                    }
                    lemmas.deinit(self.allocator);
                }
                return null;
            }

            if (self.enable_inc_gmi_bnb) {
                var mres = try rs.solveMixedIntegerIncremental(is_int_mask, .{});
                switch (mres) {
                    .unsat => |*uc| {
                        defer uc.deinit(self.allocator);
                        var all_direct = uc.orig_indices.len > 0 and active_lia_indices.len == 0;
                        if (all_direct) {
                            for (uc.orig_indices) |ci| {
                                if (ci >= active_indices.len) {
                                    all_direct = false;
                                    break;
                                }
                            }
                        }
                        if (all_direct) {
                            return .{ .unsat = try self.allocator.dupe(usize, uc.orig_indices) };
                        }
                        return .{ .unsat = null };
                    },
                    .unknown => return null,
                    .sat => |*w| {
                        errdefer w.deinit(self.allocator);
                        if (!(try self.verifyExactReqTransDomains(active_indices, w))) {
                            w.deinit(self.allocator);
                            return null;
                        }
                        return try self.finishExactWitness(n, w, true, &extra_lia_to_col);
                    },
                }
            } else {
                var mres = try rs.solveMixedInteger(is_int_mask, 8, 512);
                switch (mres) {
                    .unsat => return .{ .unsat = null },
                    .unknown => return null,
                    .sat => |*w| {
                        errdefer w.deinit(self.allocator);
                        if (!(try self.verifyExactReqTransDomains(active_indices, w))) {
                            w.deinit(self.allocator);
                            return null;
                        }
                        return try self.finishExactWitness(n, w, true, &extra_lia_to_col);
                    },
                }
            }
        }

        // Pure Exact Rational Simplex (`QF_LRA`, `QF_RDL`, constant-scaled linear systems):
        var res = try rs.solve();
        switch (res) {
            .unknown => return null,
            .unsat => |*cert| {
                defer cert.deinit(self.allocator);
                // If ALL Farkas entries lie in `0..active_indices.len` (zero `exact_nra_eqs` or `prods` needed),
                // emit a surgical minimal Farkas conflict subset over ONLY those `active_indices`!
                var all_direct = cert.entries.len > 0;
                for (cert.entries) |fe| {
                    if (fe.constraint_idx >= active_indices.len) {
                        all_direct = false;
                        break;
                    }
                }
                if (all_direct) {
                    const conf = try self.allocator.alloc(usize, cert.entries.len);
                    for (cert.entries, 0..) |fe, i| conf[i] = fe.constraint_idx;
                    return .{ .unsat = conf };
                }
                return .{ .unsat = null };
            },
            .sat => |*w| {
                errdefer w.deinit(self.allocator);
                if (!(try self.verifyExactReqTransDomains(active_indices, w))) {
                    w.deinit(self.allocator);
                    return null;
                }
                return try self.finishExactWitness(n, w, false, &extra_lia_to_col);
            },
        }
    }

    fn addNraAtomToSimplex(
        self: *const SmtLibRunner,
        rs: *rat_simplex.RationalSimplex,
        aidx: usize,
        is_pos: bool,
    ) Allocator.Error!void {
        const na = self.nra_atoms.items[aidx];
        if (is_pos) {
            try rs.addConstraint(na.rat_terms, &na.rat_rhs, na.strict_pos);
        } else {
            try rs.addGe(na.rat_terms, &na.rat_rhs);
            if (na.strict_neg) {
                rs.constraints.items[rs.constraints.items.len - 1].strict = true;
            }
        }
    }

    /// Incremental warm-basis `QF_LIRA` solver (`v1.10.0`): keeps depth-0 mixed `Int`/`Real` linear constraints
    /// permanently factored in `self.inc_lra`, pushes ONLY scoped/assumed delta atoms, runs generalized GMI +
    /// integer FBBT + push/pop B&B with Farkas IIS backjumping, and maps certified UNSAT cores back to `active_indices`!
    fn trySolveIncrementalMixedLira(
        self: *SmtLibRunner,
        n: usize,
        active_indices: []const usize,
        active_signs: []const bool,
    ) Allocator.Error!?ExactLinearOutcome {
        const root_atoms_cap = if (self.nra_scope_stack.items.len > 0)
            self.nra_scope_stack.items[0].nra_atoms_len
        else
            self.nra_atoms.items.len;

        if (self.inc_lra) |*il| {
            if (il.base_num_vars > n or il.max_base_atom_idx > self.nra_atoms.items.len) {
                il.deinit(self.allocator);
                self.inc_lra = null;
            }
        }
        if (self.inc_lra == null) {
            self.inc_lra = IncLraCache.init(self.allocator);
        }
        const il = &self.inc_lra.?;
        il.rs.ensureVars(n);
        if (n > il.base_num_vars) il.base_num_vars = n;

        var delta_positions: std.ArrayList(usize) = .empty;
        defer delta_positions.deinit(self.allocator);

        for (active_indices, active_signs, 0..) |aidx, is_pos, pos| {
            const na = self.nra_atoms.items[aidx];
            const v_sat = sat.varOf(na.pos_lit);
            const is_root_unit = (aidx < root_atoms_cap) and
                (na.branch_guards.len == 0) and
                (v_sat < self.smt.sat.levels.items.len and self.smt.sat.levels.items[v_sat] == 0);
            if (is_root_unit) {
                const key: u64 = (@as(u64, aidx) << 1) | @as(u64, @intFromBool(is_pos));
                if (!il.base_map.contains(key)) {
                    const ci = il.rs.constraints.items.len;
                    // Reserve both caches before asserting: an OOM must not leave an
                    // unindexed permanent constraint or a stale provenance entry.
                    try il.base_entries.ensureUnusedCapacity(self.allocator, 1);
                    try il.base_map.ensureUnusedCapacity(self.allocator, 1);
                    try self.addNraAtomToSimplex(&il.rs, aidx, is_pos);
                    il.base_entries.appendAssumeCapacity(.{ .atom_idx = aidx, .is_pos = is_pos });
                    il.base_map.putAssumeCapacity(key, ci);
                    if (aidx + 1 > il.max_base_atom_idx) il.max_base_atom_idx = aidx + 1;
                }
            } else {
                try delta_positions.append(self.allocator, pos);
            }
        }

        const is_int_mask = try self.allocator.alloc(bool, n);
        defer if (n > 0) self.allocator.free(is_int_mask);
        @memset(is_int_mask, false);
        var rit = self.real_var_is_int.keyIterator();
        while (rit.next()) |rvp| if (rvp.* < n) {
            is_int_mask[rvp.*] = true;
        };

        try il.rs.push();
        defer il.rs.pop();

        const delta_base_ci = il.rs.constraints.items.len;
        for (delta_positions.items) |pos| {
            try self.addNraAtomToSimplex(&il.rs, active_indices[pos], active_signs[pos]);
        }

        var res = try il.rs.solveMixedIntegerIncremental(is_int_mask, .{});
        switch (res) {
            .unknown => return null,
            .sat => |*w| {
                errdefer w.deinit(self.allocator);
                if (!(try self.verifyExactReqTransDomains(active_indices, w))) {
                    w.deinit(self.allocator);
                    return null;
                }
                var empty_extra: std.AutoHashMapUnmanaged(u32, u32) = .empty;
                return try self.finishExactWitness(n, w, true, &empty_extra);
            },
            .unsat => |*uc| {
                defer uc.deinit(self.allocator);
                var conf_pos: std.ArrayList(usize) = .empty;
                errdefer conf_pos.deinit(self.allocator);
                var all_mapped = uc.orig_indices.len > 0;
                for (uc.orig_indices) |ci| {
                    var mapped_pos: ?usize = null;
                    if (ci >= delta_base_ci) {
                        const di = ci - delta_base_ci;
                        if (di < delta_positions.items.len) mapped_pos = delta_positions.items[di];
                    } else if (ci < il.base_entries.items.len) {
                        const be = il.base_entries.items[ci];
                        for (active_indices, active_signs, 0..) |ai, sg, p| {
                            if (ai == be.atom_idx and sg == be.is_pos) {
                                mapped_pos = p;
                                break;
                            }
                        }
                    }
                    if (mapped_pos) |mp| {
                        var dup = false;
                        for (conf_pos.items) |ex| if (ex == mp) {
                            dup = true;
                            break;
                        };
                        if (!dup) try conf_pos.append(self.allocator, mp);
                    } else {
                        all_mapped = false;
                        break;
                    }
                }
                if (all_mapped and conf_pos.items.len > 0) {
                    return .{ .unsat = try conf_pos.toOwnedSlice(self.allocator) };
                }
                conf_pos.deinit(self.allocator);
                return .{ .unsat = null };
            },
        }
    }

    fn trySolveIncrementalPureLra(
        self: *SmtLibRunner,
        n: usize,
        active_indices: []const usize,
        active_signs: []const bool,
    ) Allocator.Error!?ExactLinearOutcome {
        const root_atoms_cap = if (self.nra_scope_stack.items.len > 0)
            self.nra_scope_stack.items[0].nra_atoms_len
        else
            self.nra_atoms.items.len;

        if (self.inc_lra) |*il| {
            if (il.base_num_vars > n or il.max_base_atom_idx > self.nra_atoms.items.len) {
                il.deinit(self.allocator);
                self.inc_lra = null;
            }
        }
        if (self.inc_lra == null) {
            self.inc_lra = IncLraCache.init(self.allocator);
        }
        const il = &self.inc_lra.?;
        il.rs.ensureVars(n);
        if (n > il.base_num_vars) il.base_num_vars = n;

        var delta_positions: std.ArrayList(usize) = .empty;
        defer delta_positions.deinit(self.allocator);

        // Partition active atoms into permanent depth-0 root units vs transient scoped/assumed deltas:
        for (active_indices, active_signs, 0..) |aidx, is_pos, pos| {
            const na = self.nra_atoms.items[aidx];
            const v_sat = sat.varOf(na.pos_lit);
            const is_root_unit = (aidx < root_atoms_cap) and
                (na.branch_guards.len == 0) and
                (v_sat < self.smt.sat.levels.items.len and self.smt.sat.levels.items[v_sat] == 0);
            if (is_root_unit) {
                const key: u64 = (@as(u64, aidx) << 1) | @as(u64, @intFromBool(is_pos));
                if (!il.base_map.contains(key)) {
                    const ci = il.rs.constraints.items.len;
                    // Reserve both caches before asserting: an OOM must not leave an
                    // unindexed permanent constraint or a stale provenance entry.
                    try il.base_entries.ensureUnusedCapacity(self.allocator, 1);
                    try il.base_map.ensureUnusedCapacity(self.allocator, 1);
                    try self.addNraAtomToSimplex(&il.rs, aidx, is_pos);
                    il.base_entries.appendAssumeCapacity(.{ .atom_idx = aidx, .is_pos = is_pos });
                    il.base_map.putAssumeCapacity(key, ci);
                    if (aidx + 1 > il.max_base_atom_idx) il.max_base_atom_idx = aidx + 1;
                }
            } else {
                try delta_positions.append(self.allocator, pos);
            }
        }

        // Push temporary delta scope onto persistent warm-basis `il.rs` and pop unconditionally on exit:
        try il.rs.push();
        defer il.rs.pop();

        const delta_base_ci = il.rs.constraints.items.len;
        for (delta_positions.items) |pos| {
            try self.addNraAtomToSimplex(&il.rs, active_indices[pos], active_signs[pos]);
        }

        var res = try il.rs.checkIncremental();
        switch (res) {
            .unknown => return null,
            .sat => |*w| {
                errdefer w.deinit(self.allocator);
                if (!(try self.verifyExactReqTransDomains(active_indices, w))) {
                    w.deinit(self.allocator);
                    return null;
                }
                var empty_extra: std.AutoHashMapUnmanaged(u32, u32) = .empty;
                return try self.finishExactWitness(n, w, false, &empty_extra);
            },
            .unsat => |*raw_cert| {
                // Extract an inclusion-minimal (IIS) Farkas conflict when non-trivial (`3..32` entries):
                var final_cert = raw_cert.*;
                raw_cert.* = .{ .entries = &.{} };
                defer final_cert.deinit(self.allocator);

                if (final_cert.entries.len >= 3 and final_cert.entries.len <= 32) {
                    if (try il.rs.extractMinimalFarkasConflict()) |min_cert| {
                        final_cert.deinit(self.allocator);
                        final_cert = min_cert;
                    }
                }

                // Map every participating Farkas constraint index back to its position in `active_indices`:
                var conf_pos: std.ArrayList(usize) = .empty;
                errdefer conf_pos.deinit(self.allocator);
                var all_mapped = final_cert.entries.len > 0;
                for (final_cert.entries) |fe| {
                    var mapped_pos: ?usize = null;
                    if (fe.constraint_idx >= delta_base_ci) {
                        const di = fe.constraint_idx - delta_base_ci;
                        if (di < delta_positions.items.len) mapped_pos = delta_positions.items[di];
                    } else if (fe.constraint_idx < il.base_entries.items.len) {
                        const be = il.base_entries.items[fe.constraint_idx];
                        for (active_indices, active_signs, 0..) |ai, sg, p| {
                            if (ai == be.atom_idx and sg == be.is_pos) {
                                mapped_pos = p;
                                break;
                            }
                        }
                    }
                    if (mapped_pos) |mp| {
                        var dup = false;
                        for (conf_pos.items) |ex| if (ex == mp) {
                            dup = true;
                            break;
                        };
                        if (!dup) try conf_pos.append(self.allocator, mp);
                    } else {
                        all_mapped = false;
                        break;
                    }
                }
                if (all_mapped and conf_pos.items.len > 0) {
                    return .{ .unsat = try conf_pos.toOwnedSlice(self.allocator) };
                }
                conf_pos.deinit(self.allocator);
                return .{ .unsat = null };
            },
        }
    }

    fn finishExactWitness(
        self: *SmtLibRunner,
        n: usize,
        w: *rat_simplex.PrimalWitness,
        sync_lia_model: bool,
        extra_lia_to_col: *const std.AutoHashMapUnmanaged(u32, u32),
    ) Allocator.Error!ExactLinearOutcome {
        if (sync_lia_model) {
            var new_lm: lia_mod.Model = .{ .allocator = self.allocator };
            errdefer new_lm.deinit();
            if (self.smt.last_lia_model) |*old_lm| {
                var oit = old_lm.values.iterator();
                while (oit.next()) |kv| try new_lm.values.put(self.allocator, kv.key_ptr.*, kv.value_ptr.*);
            }
            var new_exact_ints: std.AutoHashMapUnmanaged(u32, rat_simplex.BigInt) = .empty;
            errdefer {
                var it = new_exact_ints.valueIterator();
                while (it.next()) |vp| vp.deinit();
                new_exact_ints.deinit(self.allocator);
            }
            var rit = self.real_var_is_int.iterator();
            while (rit.next()) |kv| {
                const rv = kv.key_ptr.*;
                const lv = kv.value_ptr.*;
                if (rv < w.values.len and w.values[rv].isInt()) {
                    var bi_copy = try w.values[rv].num.clone(self.allocator);
                    errdefer bi_copy.deinit();
                    if (new_exact_ints.fetchPut(self.allocator, lv, bi_copy) catch |err| return err) |prev| {
                        var pv = prev.value;
                        pv.deinit();
                    }
                    const iv_opt: ?i128 = switch (w.values[rv].num) {
                        .small => |v| v,
                        .big => |m| m.toInt(i128) catch null,
                    };
                    if (iv_opt) |iv| {
                        try new_lm.values.put(self.allocator, lv, iv);
                    } else {
                        _ = new_lm.values.remove(lv);
                    }
                }
            }
            var eit = extra_lia_to_col.iterator();
            while (eit.next()) |kv| {
                const lv = kv.key_ptr.*;
                const col = kv.value_ptr.*;
                if (col < w.values.len and w.values[col].isInt()) {
                    var bi_copy = try w.values[col].num.clone(self.allocator);
                    errdefer bi_copy.deinit();
                    if (new_exact_ints.fetchPut(self.allocator, lv, bi_copy) catch |err| return err) |prev| {
                        var pv = prev.value;
                        pv.deinit();
                    }
                    const iv_opt: ?i128 = switch (w.values[col].num) {
                        .small => |v| v,
                        .big => |m| m.toInt(i128) catch null,
                    };
                    if (iv_opt) |iv| {
                        try new_lm.values.put(self.allocator, lv, iv);
                    } else {
                        _ = new_lm.values.remove(lv);
                    }
                }
            }
            if (self.smt.last_lia_model) |*old_lm| old_lm.deinit();
            self.smt.last_lia_model = new_lm;
            self.clearExactIntModel();
            self.last_exact_int_model.deinit(self.allocator);
            self.last_exact_int_model = new_exact_ints;
        } else {
            self.clearExactIntModel();
        }

        const f64_pt = try self.allocator.alloc(f64, n);
        errdefer if (n > 0) self.allocator.free(f64_pt);
        const exact_vals = try self.allocator.alloc(rat_simplex.BigRat, n);
        var built: usize = 0;
        errdefer {
            for (exact_vals[0..built]) |*ev| ev.deinit();
            if (n > 0) self.allocator.free(exact_vals);
        }
        for (0..n) |i| {
            if (i < w.values.len) {
                f64_pt[i] = w.values[i].toF64Approx();
                exact_vals[i] = try w.values[i].clone(self.allocator);
            } else {
                f64_pt[i] = 0.0;
                exact_vals[i] = rat_simplex.BigRat.zero;
            }
            built = i + 1;
        }
        w.deinit(self.allocator);
        return .{ .sat = .{ .f64_pt = f64_pt, .exact_vals = exact_vals } };
    }

    /// Exact Univariate & Decoupled Algebraic `QF_NRA` Engine (`v1.8.0`):
    /// Uses `algebraic_real` (exact `BigRat` Sturm root isolation + square-free multiplicity deflation +
    /// exact rational substitution) to decide univariate and decoupled multivariate polynomial systems!
    fn trySolveExactAlgebraicNra(
        self: *SmtLibRunner,
        active_indices: []const usize,
        active_signs: []const bool,
    ) Allocator.Error!?nia_mod.NraSolver.Result {
        if (!self.exact_nra_valid or self.trans_defs.items.len > 0 or self.hasMixedLiraVars()) return null;
        for (active_indices) |aidx| {
            if (!self.nra_atoms.items[aidx].has_exact_rat) return null;
        }
        const n = self.nra_solver.vars.items.len;
        if (n == 0) return null;

        const reach = try self.computeReachableNraVars(active_indices, &.{});
        defer self.allocator.free(reach);

        // Map each variable `0..n-1` to its exact `ExactMultiPoly` over the primary variables:
        const var_polys = try self.allocator.alloc(alg_real.ExactMultiPoly, n);
        var vp_built: usize = 0;
        defer {
            for (var_polys[0..vp_built]) |*vp| vp.deinit(self.allocator);
            self.allocator.free(var_polys);
        }
        for (0..n) |v| {
            var_polys[v] = try alg_real.ExactMultiPoly.fromVar(self.allocator, @intCast(v));
            vp_built = v + 1;
        }

        // Substitute defining `realToFreshVar` linear equations (`aux_prod_var == null`) and `prods` in ascending var order!
        var extra_div_eqs: std.ArrayList(usize) = .empty;
        defer extra_div_eqs.deinit(self.allocator);

        var eq_idx_by_owner = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(eq_idx_by_owner);
        @memset(eq_idx_by_owner, null);
        for (self.exact_nra_eqs.items, 0..) |eq, ei| {
            const triggered = (eq.owner_var < n and reach[eq.owner_var]) or
                (eq.aux_prod_var != null and eq.aux_prod_var.? < n and reach[eq.aux_prod_var.?]);
            if (!triggered) continue;
            if (eq.aux_prod_var == null) {
                // Verify strictly lower RHS vars (`realToFreshVar` invariant):
                var all_lower = true;
                var owner_coeff: ?*const rat_simplex.BigRat = null;
                for (eq.terms) |*t| {
                    if (t.var_id == eq.owner_var) {
                        owner_coeff = &t.coeff;
                    } else if (t.var_id >= eq.owner_var) {
                        all_lower = false;
                        break;
                    }
                }
                if (all_lower and owner_coeff != null and !owner_coeff.?.isZero()) {
                    eq_idx_by_owner[eq.owner_var] = ei;
                } else {
                    try extra_div_eqs.append(self.allocator, ei);
                }
            } else {
                try extra_div_eqs.append(self.allocator, ei);
            }
        }

        var prod_by_out = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(prod_by_out);
        @memset(prod_by_out, null);
        for (self.nra_solver.prods.items, 0..) |p, pi| {
            if (p.prod < n and reach[p.prod] and p.lhs < p.prod and p.rhs < p.prod) {
                prod_by_out[p.prod] = pi;
            }
        }

        const max_poly_terms: usize = 256;
        for (0..n) |v| {
            if (!reach[v]) continue;
            if (eq_idx_by_owner[v]) |ei| {
                const eq = self.exact_nra_eqs.items[ei];
                var owner_c: *const rat_simplex.BigRat = &rat_simplex.BigRat.one;
                for (eq.terms) |*t| if (t.var_id == v) {
                    owner_c = &t.coeff;
                    break;
                };
                // `owner_c * x_v + sum_{j != v} c_j * x_j == rhs` => `x_v = (rhs - sum c_j * var_polys[j]) / owner_c`
                var rhs_div = try rat_simplex.BigRat.div(self.allocator, &eq.rhs, owner_c);
                defer rhs_div.deinit();
                var acc = try alg_real.ExactMultiPoly.fromRat(self.allocator, &rhs_div);
                errdefer acc.deinit(self.allocator);
                for (eq.terms) |*t| {
                    if (t.var_id == v or t.coeff.isZero()) continue;
                    var sc = try rat_simplex.BigRat.div(self.allocator, &t.coeff, owner_c);
                    defer sc.deinit();
                    sc.negateInPlace();
                    var scaled = try var_polys[t.var_id].scale(self.allocator, &sc);
                    defer scaled.deinit(self.allocator);
                    const next = try alg_real.ExactMultiPoly.add(self.allocator, &acc, &scaled);
                    acc.deinit(self.allocator);
                    acc = next;
                    if (acc.terms.items.len > max_poly_terms) {
                        acc.deinit(self.allocator);
                        return null;
                    }
                }
                var_polys[v].deinit(self.allocator);
                var_polys[v] = acc;
            } else if (prod_by_out[v]) |pi| {
                const p = self.nra_solver.prods.items[pi];
                var prod_poly = try alg_real.ExactMultiPoly.mul(self.allocator, &var_polys[p.lhs], &var_polys[p.rhs]);
                if (prod_poly.terms.items.len > max_poly_terms) {
                    prod_poly.deinit(self.allocator);
                    return null;
                }
                var_polys[v].deinit(self.allocator);
                var_polys[v] = prod_poly;
            }
        }

        // Helper: convert linear exact form `sum c_j * x_j - rhs` into `ExactMultiPoly`:
        var raw_cons: std.ArrayList(alg_real.MultiConstraint) = .empty;
        defer {
            for (raw_cons.items) |*c| c.deinit(self.allocator);
            raw_cons.deinit(self.allocator);
        }

        for (extra_div_eqs.items) |ei| {
            const eq = self.exact_nra_eqs.items[ei];
            var neg_rhs = try eq.rhs.neg(self.allocator);
            defer neg_rhs.deinit();
            var poly = try alg_real.ExactMultiPoly.fromRat(self.allocator, &neg_rhs);
            errdefer poly.deinit(self.allocator);
            for (eq.terms) |*t| {
                if (t.coeff.isZero()) continue;
                var scaled = try var_polys[t.var_id].scale(self.allocator, &t.coeff);
                defer scaled.deinit(self.allocator);
                const next = try alg_real.ExactMultiPoly.add(self.allocator, &poly, &scaled);
                poly.deinit(self.allocator);
                poly = next;
                if (poly.terms.items.len > max_poly_terms) {
                    poly.deinit(self.allocator);
                    return null;
                }
            }
            try raw_cons.append(self.allocator, .{ .poly = poly, .kind = .eq });
        }

        for (active_indices, active_signs) |aidx, is_pos| {
            const na = self.nra_atoms.items[aidx];
            var neg_rhs = try na.rat_rhs.neg(self.allocator);
            defer neg_rhs.deinit();
            var poly = try alg_real.ExactMultiPoly.fromRat(self.allocator, &neg_rhs);
            errdefer poly.deinit(self.allocator);
            for (na.rat_terms) |*t| {
                if (t.coeff.isZero()) continue;
                var scaled = try var_polys[t.var_id].scale(self.allocator, &t.coeff);
                defer scaled.deinit(self.allocator);
                const next = try alg_real.ExactMultiPoly.add(self.allocator, &poly, &scaled);
                poly.deinit(self.allocator);
                poly = next;
                if (poly.terms.items.len > max_poly_terms) {
                    poly.deinit(self.allocator);
                    return null;
                }
            }
            // Positive `na`: `poly <= 0` (or `< 0` if `strict_pos`). Negative `na`: `poly >= 0` (or `> 0` if `strict_neg`).
            const kind: alg_real.SignKind = if (is_pos)
                (if (na.strict_pos) .lt else .le)
            else
                (if (na.strict_neg) .gt else .ge);
            try raw_cons.append(self.allocator, .{ .poly = poly, .kind = kind });
        }

        // Merge complementary non-strict pairs (`p <= 0 /\ (-p) <= 0` OR `p <= 0 /\ p >= 0`) into exact `.eq` constraints!
        const merged_flags = try self.allocator.alloc(bool, raw_cons.items.len);
        defer if (raw_cons.items.len > 0) self.allocator.free(merged_flags);
        @memset(merged_flags, false);

        var final_cons: std.ArrayList(alg_real.MultiConstraint) = .empty;
        defer {
            for (final_cons.items) |*c| c.deinit(self.allocator);
            final_cons.deinit(self.allocator);
        }

        for (raw_cons.items, 0..) |*ci, i| {
            if (merged_flags[i]) continue;
            if (ci.kind == .le or ci.kind == .ge) {
                var paired = false;
                for (raw_cons.items[i + 1 ..], i + 1..) |*cj, j| {
                    if (merged_flags[j]) continue;
                    if (ci.kind == cj.kind) {
                        // Check `ci.poly + cj.poly == 0`!
                        var sum_p = try alg_real.ExactMultiPoly.add(self.allocator, &ci.poly, &cj.poly);
                        const is_neg_pair = (sum_p.terms.items.len == 0);
                        sum_p.deinit(self.allocator);
                        if (is_neg_pair) {
                            merged_flags[j] = true;
                            paired = true;
                            break;
                        }
                    } else if ((ci.kind == .le and cj.kind == .ge) or (ci.kind == .ge and cj.kind == .le)) {
                        // Check `ci.poly - cj.poly == 0`!
                        var diff_p = try alg_real.ExactMultiPoly.sub(self.allocator, &ci.poly, &cj.poly);
                        const is_same_pair = (diff_p.terms.items.len == 0);
                        diff_p.deinit(self.allocator);
                        if (is_same_pair) {
                            merged_flags[j] = true;
                            paired = true;
                            break;
                        }
                    }
                }
                if (paired) {
                    var cl = try ci.poly.clone(self.allocator);
                    errdefer cl.deinit(self.allocator);
                    try final_cons.append(self.allocator, .{ .poly = cl, .kind = .eq });
                    continue;
                }
            }
            var cl = try ci.clone(self.allocator);
            errdefer cl.deinit(self.allocator);
            try final_cons.append(self.allocator, cl);
        }

        var mres = if (self.enable_exact_cad)
            try alg_real.solveMultivariateAlgebraicSystem(self.allocator, n, final_cons.items, .{})
        else
            try alg_real.solveDecoupledAlgebraicSystem(self.allocator, n, final_cons.items);
        switch (mres) {
            .unknown => return null,
            .unsat => return .unsat,
            .sat => |vals| {
                defer mres.deinit(self.allocator);
                var tol = try rat_simplex.BigRat.fromRatio(self.allocator, 1, 1_000_000_000);
                defer tol.deinit();
                const pt = try self.allocator.alloc(f64, n);
                errdefer self.allocator.free(pt);
                var all_rat = true;
                for (vals, 0..) |*ar, v| {
                    if (!ar.isRational()) all_rat = false;
                    try ar.refineToWidth(self.allocator, &tol);
                    pt[v] = ar.toF64Approx();
                }

                // Populate exact rational model whenever all primary witness coordinates are exact rationals!
                if (self.last_exact_real_model) |old_em| {
                    for (old_em) |*v| v.deinit();
                    if (old_em.len > 0) self.allocator.free(old_em);
                    self.last_exact_real_model = null;
                }
                if (all_rat) {
                    const exact_vals = try self.allocator.alloc(rat_simplex.BigRat, n);
                    var built: usize = 0;
                    errdefer {
                        for (exact_vals[0..built]) |*ev| ev.deinit();
                        if (n > 0) self.allocator.free(exact_vals);
                    }
                    for (0..n) |v| {
                        if (reach[v] and (eq_idx_by_owner[v] != null or prod_by_out[v] != null)) {
                            var sub = try var_polys[v].clone(self.allocator);
                            defer sub.deinit(self.allocator);
                            for (0..n) |j| {
                                if (sub.degreeIn(@intCast(j)) > 0) {
                                    const nxt = try sub.substituteRat(self.allocator, @intCast(j), &vals[j].lo);
                                    sub.deinit(self.allocator);
                                    sub = nxt;
                                }
                            }
                            exact_vals[v] = if (sub.isConstant()) |c|
                                try c.clone(self.allocator)
                            else
                                rat_simplex.BigRat.zero;
                            pt[v] = exact_vals[v].toF64Approx();
                        } else {
                            exact_vals[v] = try vals[v].lo.clone(self.allocator);
                        }
                        built = v + 1;
                    }
                    self.last_exact_real_model = exact_vals;
                } else {
                    // Populate auxiliary `eq`/`prod` variables cleanly from their certified `AlgebraicReal` intervals:
                    for (0..n) |v| {
                        if (!reach[v]) continue;
                        if (eq_idx_by_owner[v] != null or prod_by_out[v] != null) {
                            const box = try self.allocator.alloc(alg_real.RatInterval, n);
                            var b_built: usize = 0;
                            defer {
                                for (box[0..b_built]) |*b| b.deinit();
                                self.allocator.free(box);
                            }
                            for (0..n) |j| {
                                var lo_c = try vals[j].lo.clone(self.allocator);
                                errdefer lo_c.deinit();
                                const hi_c = try vals[j].hi.clone(self.allocator);
                                box[j] = .{ .lo = lo_c, .hi = hi_c };
                                b_built = j + 1;
                            }
                            var ev = try var_polys[v].evalBox(self.allocator, box);
                            pt[v] = 0.5 * (ev.lo.toF64Approx() + ev.hi.toF64Approx());
                            ev.deinit();
                        }
                    }
                }
                return .{ .sat = pt };
            },
        }
    }

    fn solveNraLoop(self: *SmtLibRunner, assumptions: []const sat.Lit) SmtLibError!smt_mod.SolveResult {
        const strict_delta: f64 = 1e-4;
        var iter: u32 = 0;
        while (iter < 256) : (iter += 1) {
            const bres = try self.smt.checkSatWithAssumptions(assumptions);
            if (bres == .unsat) return .unsat;
            if (bres == .unknown) return .unknown;

            var active_indices: std.ArrayList(usize) = .empty;
            defer active_indices.deinit(self.allocator);
            var active_signs: std.ArrayList(bool) = .empty;
            defer active_signs.deinit(self.allocator);

            for (self.nra_atoms.items, 0..) |na, idx| {
                var guards_ok = true;
                for (na.branch_guards) |gl| {
                    if (self.smt.sat.litVal(gl) != .true_) {
                        guards_ok = false;
                        break;
                    }
                }
                if (!guards_ok) continue;
                const lv = self.smt.sat.litVal(na.pos_lit);
                if (lv == .true_) {
                    try active_indices.append(self.allocator, idx);
                    try active_signs.append(self.allocator, true);
                } else if (lv == .false_) {
                    try active_indices.append(self.allocator, idx);
                    try active_signs.append(self.allocator, false);
                }
            }

            var active_lia_indices: std.ArrayList(usize) = .empty;
            defer active_lia_indices.deinit(self.allocator);
            var active_lia_signs: std.ArrayList(bool) = .empty;
            defer active_lia_signs.deinit(self.allocator);
            const mixed_lira = self.hasMixedLiraVars();
            if (mixed_lira) {
                for (self.smt.lia_atoms.items, 0..) |la, idx| {
                    const lv = self.smt.sat.litVal(sat.posLit(la.sat_var));
                    if (lv == .true_) {
                        try active_lia_indices.append(self.allocator, idx);
                        try active_lia_signs.append(self.allocator, true);
                    } else if (lv == .false_) {
                        try active_lia_indices.append(self.allocator, idx);
                        try active_lia_signs.append(self.allocator, false);
                    }
                }
            }

            var certified_unsat = false;
            var block_lia_atoms = false;
            var minimal_farkas_pos: ?[]usize = null;
            defer if (minimal_farkas_pos) |mfp| self.allocator.free(mfp);

            // Tier 0 (`v1.8.0`–`v1.9.0`): Incremental Warm-Basis Exact Rational Simplex (`QF_LRA`, `QF_RDL`, `QF_LIRA`)
            // + Minimal Farkas Core Extraction and Exact Tarski-Sturm Algebraic Real Solver (`QF_NRA`)!
            var propagated_int_bounds = false;
            if (try self.trySolveExactRationalLinear(active_indices.items, active_signs.items, active_lia_indices.items, active_lia_signs.items)) |exact_lin| {
                switch (exact_lin) {
                    .sat => |s| {
                        if (self.last_nra_model) |old_pt| self.allocator.free(old_pt);
                        self.last_nra_model = s.f64_pt;
                        if (self.last_exact_real_model) |old_em| {
                            for (old_em) |*v| v.deinit();
                            if (old_em.len > 0) self.allocator.free(old_em);
                        }
                        self.last_exact_real_model = s.exact_vals;
                        return .sat;
                    },
                    .unsat => |conf_pos| {
                        certified_unsat = true;
                        block_lia_atoms = mixed_lira;
                        minimal_farkas_pos = conf_pos;
                    },
                    .propagate_bounds => |lemmas| {
                        defer self.allocator.free(lemmas);
                        self.smt.sat.backtrack(0);
                        self.smt.backtrack(0);
                        var base_cl: std.ArrayList(sat.Lit) = .empty;
                        defer base_cl.deinit(self.allocator);
                        for (active_indices.items, active_signs.items) |aidx, is_pos| {
                            const na = self.nra_atoms.items[aidx];
                            const plit = na.pos_lit;
                            try appendUniqueLit(&base_cl, self.allocator, if (is_pos) sat.neg(plit) else plit);
                            for (na.branch_guards) |gl| {
                                try appendUniqueLit(&base_cl, self.allocator, sat.neg(gl));
                            }
                        }
                        for (active_lia_indices.items, active_lia_signs.items) |lidx, is_pos| {
                            const plit = sat.posLit(self.smt.lia_atoms.items[lidx].sat_var);
                            try appendUniqueLit(&base_cl, self.allocator, if (is_pos) sat.neg(plit) else plit);
                        }
                        for (assumptions) |al| {
                            try appendUniqueLit(&base_cl, self.allocator, sat.neg(al));
                        }
                        for (lemmas) |lm| {
                            const b_lit = if (lm.is_lower)
                                try self.smt.mkLiaGe(&.{.{ .var_id = lm.lia_var, .coeff = 1 }}, lm.bound)
                            else
                                try self.smt.mkLiaLe(&.{.{ .var_id = lm.lia_var, .coeff = 1 }}, lm.bound);
                            const base_len = base_cl.items.len;
                            try appendUniqueLit(&base_cl, self.allocator, b_lit);
                            try self.smt.assertClause(base_cl.items);
                            base_cl.shrinkRetainingCapacity(base_len);
                        }
                        propagated_int_bounds = true;
                    },
                }
            } else if (!mixed_lira and self.trans_defs.items.len == 0) {
                if (try self.trySolveExactAlgebraicNra(active_indices.items, active_signs.items)) |alg_res| {
                    switch (alg_res) {
                        .sat => |pt| {
                            if (self.last_nra_model) |old_pt| self.allocator.free(old_pt);
                            self.last_nra_model = pt;
                            return .sat;
                        },
                        .unsat => {
                            certified_unsat = true;
                        },
                        .unknown => {},
                    }
                }
            } else if (!mixed_lira and self.trans_defs.items.len > 0) {
                // Disjoint exact/transcendental connected-component decomposition & exact linear-subset UNSAT check:
                const nv = self.nra_solver.vars.items.len;
                const trans_comp = try self.allocator.alloc(bool, nv);
                defer if (nv > 0) self.allocator.free(trans_comp);
                @memset(trans_comp, false);
                for (self.trans_defs.items) |td| {
                    if (td.out_var < nv) trans_comp[td.out_var] = true;
                }
                var tc_changed = true;
                while (tc_changed) {
                    tc_changed = false;
                    for (self.trans_defs.items) |td| {
                        var hit = (td.out_var < nv and trans_comp[td.out_var]);
                        if (!hit) {
                            for (td.arg_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (!hit and td.has_exact_rat) {
                            for (td.arg_rat_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (hit) {
                            if (td.out_var < nv and !trans_comp[td.out_var]) {
                                trans_comp[td.out_var] = true;
                                tc_changed = true;
                            }
                            for (td.arg_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                            if (td.has_exact_rat) {
                                for (td.arg_rat_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                    trans_comp[t.var_id] = true;
                                    tc_changed = true;
                                };
                            }
                        }
                    }
                    for (self.div_defs.items) |dd| {
                        var hit = (dd.out_var < nv and trans_comp[dd.out_var]) or (dd.prod_var < nv and trans_comp[dd.prod_var]);
                        if (!hit) {
                            for (dd.num_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (!hit) {
                            for (dd.den_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (!hit and dd.has_exact_rat) {
                            for (dd.num_rat_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                            for (dd.den_rat_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (hit) {
                            if (dd.out_var < nv and !trans_comp[dd.out_var]) {
                                trans_comp[dd.out_var] = true;
                                tc_changed = true;
                            }
                            if (dd.prod_var < nv and !trans_comp[dd.prod_var]) {
                                trans_comp[dd.prod_var] = true;
                                tc_changed = true;
                            }
                            for (dd.num_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                            for (dd.den_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                            if (dd.has_exact_rat) {
                                for (dd.num_rat_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                    trans_comp[t.var_id] = true;
                                    tc_changed = true;
                                };
                                for (dd.den_rat_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                    trans_comp[t.var_id] = true;
                                    tc_changed = true;
                                };
                            }
                        }
                    }
                    for (self.nra_solver.prods.items) |pr| {
                        const hit = (pr.prod < nv and trans_comp[pr.prod]) or
                            (pr.lhs < nv and trans_comp[pr.lhs]) or
                            (pr.rhs < nv and trans_comp[pr.rhs]);
                        if (hit) {
                            if (pr.prod < nv and !trans_comp[pr.prod]) {
                                trans_comp[pr.prod] = true;
                                tc_changed = true;
                            }
                            if (pr.lhs < nv and !trans_comp[pr.lhs]) {
                                trans_comp[pr.lhs] = true;
                                tc_changed = true;
                            }
                            if (pr.rhs < nv and !trans_comp[pr.rhs]) {
                                trans_comp[pr.rhs] = true;
                                tc_changed = true;
                            }
                        }
                    }
                    for (self.exact_nra_eqs.items) |eq| {
                        var hit = (eq.owner_var < nv and trans_comp[eq.owner_var]) or
                            (eq.aux_prod_var != null and eq.aux_prod_var.? < nv and trans_comp[eq.aux_prod_var.?]);
                        if (!hit) {
                            for (eq.terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (hit) {
                            if (eq.owner_var < nv and !trans_comp[eq.owner_var]) {
                                trans_comp[eq.owner_var] = true;
                                tc_changed = true;
                            }
                            if (eq.aux_prod_var) |pv| if (pv < nv and !trans_comp[pv]) {
                                trans_comp[pv] = true;
                                tc_changed = true;
                            };
                            for (eq.terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                        }
                    }
                    for (self.nra_solver.ineqs.items) |iq| {
                        var hit = false;
                        for (iq.terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                            hit = true;
                            break;
                        };
                        if (hit) {
                            for (iq.terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                        }
                    }
                    for (active_indices.items) |aidx| {
                        const na = self.nra_atoms.items[aidx];
                        var hit = false;
                        for (na.terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                            hit = true;
                            break;
                        };
                        if (!hit) {
                            for (na.rat_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                                hit = true;
                                break;
                            };
                        }
                        if (!hit) {
                            for (na.req_vars) |rv| if (rv < nv and trans_comp[rv]) {
                                hit = true;
                                break;
                            };
                        }
                        if (hit) {
                            for (na.terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                            for (na.rat_terms) |t| if (t.var_id < nv and !trans_comp[t.var_id]) {
                                trans_comp[t.var_id] = true;
                                tc_changed = true;
                            };
                            for (na.req_vars) |rv| if (rv < nv and !trans_comp[rv]) {
                                trans_comp[rv] = true;
                                tc_changed = true;
                            };
                        }
                    }
                }

                var pure_indices: std.ArrayList(usize) = .empty;
                defer pure_indices.deinit(self.allocator);
                var pure_signs: std.ArrayList(bool) = .empty;
                defer pure_signs.deinit(self.allocator);
                var trans_indices: std.ArrayList(usize) = .empty;
                defer trans_indices.deinit(self.allocator);
                var trans_signs: std.ArrayList(bool) = .empty;
                defer trans_signs.deinit(self.allocator);

                for (active_indices.items, active_signs.items) |aidx, is_pos| {
                    const na = self.nra_atoms.items[aidx];
                    var touches_trans = false;
                    for (na.terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                        touches_trans = true;
                        break;
                    };
                    if (!touches_trans) {
                        for (na.rat_terms) |t| if (t.var_id < nv and trans_comp[t.var_id]) {
                            touches_trans = true;
                            break;
                        };
                    }
                    if (!touches_trans) {
                        for (na.req_vars) |rv| if (rv < nv and trans_comp[rv]) {
                            touches_trans = true;
                            break;
                        };
                    }
                    if (touches_trans) {
                        try trans_indices.append(self.allocator, aidx);
                        try trans_signs.append(self.allocator, is_pos);
                    } else {
                        try pure_indices.append(self.allocator, aidx);
                        try pure_signs.append(self.allocator, is_pos);
                    }
                }

                if (pure_indices.items.len > 0) {
                    if (try self.trySolveExactRationalLinear(pure_indices.items, pure_signs.items, &.{}, &.{})) |pure_lin| {
                        switch (pure_lin) {
                            .unsat => |cp| {
                                if (cp) |s| self.allocator.free(s);
                                certified_unsat = true;
                            },
                            .propagate_bounds => |lemmas| self.allocator.free(lemmas),
                            .sat => |ps| {
                                var free_ps = true;
                                defer if (free_ps) {
                                    if (ps.f64_pt.len > 0) self.allocator.free(ps.f64_pt);
                                    for (ps.exact_vals) |*ev| ev.deinit();
                                    if (ps.exact_vals.len > 0) self.allocator.free(ps.exact_vals);
                                };
                                if (trans_indices.items.len == 0) {
                                    if (self.last_nra_model) |old_pt| self.allocator.free(old_pt);
                                    self.last_nra_model = ps.f64_pt;
                                    if (self.last_exact_real_model) |old_em| {
                                        for (old_em) |*v| v.deinit();
                                        if (old_em.len > 0) self.allocator.free(old_em);
                                    }
                                    self.last_exact_real_model = ps.exact_vals;
                                    free_ps = false;
                                    return .sat;
                                }
                                const tres = try self.solveNraViaTrans(trans_indices.items, trans_signs.items);
                                switch (tres) {
                                    .unsat => certified_unsat = true,
                                    .unknown => {},
                                    .sat => |tpt| {
                                        for (0..nv) |v| {
                                            if (!trans_comp[v] and v < ps.f64_pt.len and v < tpt.len) {
                                                tpt[v] = ps.f64_pt[v];
                                            }
                                        }
                                        if (self.last_nra_model) |old_pt| self.allocator.free(old_pt);
                                        self.last_nra_model = tpt;
                                        return .sat;
                                    },
                                }
                            },
                        }
                    }
                } else {
                    // All active atoms lie in a coupled trans component: still check any pure-linear subset for certified UNSAT!
                    var lin_sub_i: std.ArrayList(usize) = .empty;
                    defer lin_sub_i.deinit(self.allocator);
                    var lin_sub_s: std.ArrayList(bool) = .empty;
                    defer lin_sub_s.deinit(self.allocator);
                    for (active_indices.items, active_signs.items) |aidx, is_pos| {
                        const na = self.nra_atoms.items[aidx];
                        if (!na.has_exact_rat) continue;
                        var has_td = false;
                        for (na.rat_terms) |t| if (self.findTransDefForVar(t.var_id) != null) {
                            has_td = true;
                            break;
                        };
                        if (!has_td) {
                            try lin_sub_i.append(self.allocator, aidx);
                            try lin_sub_s.append(self.allocator, is_pos);
                        }
                    }
                    if (lin_sub_i.items.len > 0) {
                        if (try self.trySolveExactRationalLinear(lin_sub_i.items, lin_sub_s.items, &.{}, &.{})) |sub_lin| {
                            switch (sub_lin) {
                                .unsat => |cp| {
                                    if (cp) |s| self.allocator.free(s);
                                    certified_unsat = true;
                                },
                                .propagate_bounds => |lemmas| self.allocator.free(lemmas),
                                .sat => |s| {
                                    if (s.f64_pt.len > 0) self.allocator.free(s.f64_pt);
                                    for (s.exact_vals) |*ev| ev.deinit();
                                    if (s.exact_vals.len > 0) self.allocator.free(s.exact_vals);
                                },
                            }
                        }
                    }
                }
            }
            if (propagated_int_bounds) continue;
            if (!certified_unsat) {
                if (try self.tryRefuteViaExactLinearRelaxation(active_indices.items, active_signs.items)) {
                    certified_unsat = true;
                }
            }

            const nres: nia_mod.NraSolver.Result = blk: {
                if (certified_unsat) break :blk .unsat;
                if (mixed_lira) {
                    // Mixed `QF_LIRA` nonlinear/transcendental fallback cannot ignore `Int` integrality soundly:
                    break :blk .unknown;
                }
                const extreme_scale = self.hasExtremeNraScale(active_indices.items);
                if (self.trans_defs.items.len > 0 or self.div_defs.items.len > 0 or self.is_trans_logic or extreme_scale or self.had_inexact_real_split) {
                    const tres = try self.solveNraViaTrans(active_indices.items, active_signs.items);
                    if (tres == .unsat) certified_unsat = true;
                    break :blk tres;
                }
                var poly_scale_unsafe = false;
                if (try self.trySolveNraViaNlsat(active_indices.items, active_signs.items, &poly_scale_unsafe)) |cad_res| {
                    switch (cad_res) {
                        .sat => |pt| {
                            const ok = self.certifyNraSatWitness(pt, active_indices.items, active_signs.items) catch |err| {
                                self.allocator.free(pt);
                                return err;
                            };
                            if (ok) break :blk .{ .sat = pt };
                            self.allocator.free(pt);
                            poly_scale_unsafe = true;
                        },
                        .unsat => {
                            // NEVER inject SAT conflict clauses or return `.unsat` from uncertified
                            // floating-point `NlsatSolver`! Formally certify via directed-rounding `TransSolver`:
                            const cert = try self.solveNraViaTrans(active_indices.items, active_signs.items);
                            if (cert == .unsat) certified_unsat = true;
                            break :blk cert;
                        },
                        .unknown => {},
                    }
                }
                const trans_fb = try self.solveNraViaTrans(active_indices.items, active_signs.items);
                switch (trans_fb) {
                    .sat => |pt| break :blk .{ .sat = pt },
                    .unsat => {
                        certified_unsat = true;
                        break :blk .unsat;
                    },
                    .unknown => if (poly_scale_unsafe) break :blk .unknown,
                }
                var sub = try self.buildNraSubSolver(active_indices.items, active_signs.items, strict_delta);
                defer sub.deinit();
                const sub_res = try sub.solve();
                switch (sub_res) {
                    .sat => |pt| {
                        const ok = self.certifyNraSatWitness(pt, active_indices.items, active_signs.items) catch |err| {
                            self.allocator.free(pt);
                            return err;
                        };
                        if (ok) break :blk .{ .sat = pt };
                        self.allocator.free(pt);
                        break :blk .unknown;
                    },
                    .unsat, .unknown => break :blk sub_res,
                }
            };

            switch (nres) {
                .sat => |pt| {
                    if (self.last_nra_model) |old_pt| self.allocator.free(old_pt);
                    self.last_nra_model = pt;
                    return .sat;
                },
                .unknown => return .unknown,
                .unsat => {
                    if (!certified_unsat) {
                        // Treat uncertified heuristic `.unsat` strictly as `.unknown` at the source
                        // without injecting any SAT conflict clause!
                        return .unknown;
                    }
                    if (active_indices.items.len == 0 and (!block_lia_atoms or active_lia_indices.items.len == 0)) return .unsat;
                    // Block this certified-inconsistent real/mixed theory assignment, guarding by every active
                    // branch guard, active `check-sat-assuming` assumption literal, and active push/pop scope!
                    self.smt.sat.backtrack(0);
                    self.smt.backtrack(0);

                    var block_cl: std.ArrayList(sat.Lit) = .empty;
                    defer block_cl.deinit(self.allocator);
                    if (minimal_farkas_pos) |mfp| {
                        // Proven exact Farkas UNSAT core over pure `QF_LRA` atoms: emit ONLY the minimal
                        // conflict literals (a universal theory tautology — zero irrelevant atoms or assumptions!).
                        for (mfp) |pos| {
                            const aidx = active_indices.items[pos];
                            const is_pos = active_signs.items[pos];
                            const na = self.nra_atoms.items[aidx];
                            const plit = na.pos_lit;
                            try appendUniqueLit(&block_cl, self.allocator, if (is_pos) sat.neg(plit) else plit);
                            for (na.branch_guards) |gl| {
                                try appendUniqueLit(&block_cl, self.allocator, sat.neg(gl));
                            }
                        }
                        // Emit as a permanent scope-independent theory lemma (globally valid by Farkas' lemma!):
                        const saved_sc = self.smt.sat.scope_lits.items.len;
                        self.smt.sat.scope_lits.items.len = 0;
                        defer self.smt.sat.scope_lits.items.len = saved_sc;
                        try self.smt.assertClause(block_cl.items);
                    } else {
                        for (active_indices.items, active_signs.items) |aidx, is_pos| {
                            const na = self.nra_atoms.items[aidx];
                            const plit = na.pos_lit;
                            try appendUniqueLit(&block_cl, self.allocator, if (is_pos) sat.neg(plit) else plit);
                            for (na.branch_guards) |gl| {
                                try appendUniqueLit(&block_cl, self.allocator, sat.neg(gl));
                            }
                        }
                        if (block_lia_atoms) {
                            for (active_lia_indices.items, active_lia_signs.items) |lidx, is_pos| {
                                const plit = sat.posLit(self.smt.lia_atoms.items[lidx].sat_var);
                                try appendUniqueLit(&block_cl, self.allocator, if (is_pos) sat.neg(plit) else plit);
                            }
                        }
                        for (assumptions) |al| {
                            try appendUniqueLit(&block_cl, self.allocator, sat.neg(al));
                        }
                        try self.smt.assertClause(block_cl.items);
                    }
                },
            }
        }
        return .unknown;
    }

    fn ensureNlsatCache(self: *SmtLibRunner, scale_unsafe: *bool) Allocator.Error!?*NlsatCache {
        const n = self.nra_solver.vars.items.len;
        if (n == 0) return null;

        if (self.nlsat_cache) |*nc| {
            if (nc.synced_vars == n and
                nc.synced_ineqs == self.nra_solver.ineqs.items.len and
                nc.synced_prods == self.nra_solver.prods.items.len)
            {
                return nc;
            }
            nc.deinit(self.allocator);
            self.nlsat_cache = null;
        }

        // Detect `realToVar` affine definitions (`1.0 * rv - sum(c_k * v_k) == const` with all `v_k < rv`):
        const aff_iq_idx = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(aff_iq_idx);
        @memset(aff_iq_idx, null);
        const consumed_iq = try self.allocator.alloc(bool, self.nra_solver.ineqs.items.len);
        defer self.allocator.free(consumed_iq);
        @memset(consumed_iq, false);

        var iq_i: usize = 0;
        while (iq_i + 1 < self.nra_solver.ineqs.items.len) : (iq_i += 1) {
            const iq1 = self.nra_solver.ineqs.items[iq_i];
            const iq2 = self.nra_solver.ineqs.items[iq_i + 1];
            if (iq1.terms.len >= 1 and iq1.terms.len == iq2.terms.len and
                @abs(iq1.rhs + iq2.rhs) <= 1e-12 and
                @abs(iq1.terms[0].coeff - 1.0) <= 1e-12)
            {
                const def_v = iq1.terms[0].var_id;
                if (!self.nra_solver.isProdVarPublic(def_v) and aff_iq_idx[def_v] == null) {
                    var valid_dag = true;
                    for (iq1.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or @abs(t1.coeff + t2.coeff) > 1e-12) {
                            valid_dag = false;
                            break;
                        }
                    }
                    for (iq1.terms[1..]) |t| {
                        if (t.var_id >= def_v) {
                            valid_dag = false;
                            break;
                        }
                    }
                    if (valid_dag) {
                        aff_iq_idx[def_v] = iq_i;
                        consumed_iq[iq_i] = true;
                        consumed_iq[iq_i + 1] = true;
                        iq_i += 1;
                    }
                }
            }
        }

        // Verify product DAG order (`lhs < prod`, `rhs < prod`):
        for (self.nra_solver.prods.items) |pr| {
            if (pr.lhs >= pr.prod or pr.rhs >= pr.prod) return null;
        }

        const primary_to_cad = try self.allocator.alloc(u8, n);
        defer self.allocator.free(primary_to_cad);
        @memset(primary_to_cad, 0xff);

        var num_cad_vars: u8 = 0;
        for (0..n) |v| {
            if (!self.nra_solver.isProdVarPublic(@intCast(v)) and aff_iq_idx[v] == null) {
                if (num_cad_vars >= nlsat_mod.max_vars) return null;
                primary_to_cad[v] = num_cad_vars;
                num_cad_vars += 1;
            }
        }

        var var_polys = try self.allocator.alloc(nlsat_mod.MultiPoly, n);
        var built_vp: usize = 0;
        errdefer {
            for (var_polys[0..built_vp]) |*mp| mp.deinit(self.allocator);
            self.allocator.free(var_polys);
        }

        for (0..n) |v| {
            if (primary_to_cad[v] != 0xff) {
                var_polys[v] = try nlsat_mod.MultiPoly.variable(self.allocator, primary_to_cad[v]);
            } else if (aff_iq_idx[v]) |iq_k| {
                const iq = self.nra_solver.ineqs.items[iq_k];
                var acc = try nlsat_mod.MultiPoly.constant(self.allocator, iq.rhs);
                errdefer acc.deinit(self.allocator);
                for (iq.terms[1..]) |t| {
                    var sc = try var_polys[t.var_id].scale(self.allocator, -t.coeff);
                    defer sc.deinit(self.allocator);
                    const next = try nlsat_mod.MultiPoly.add(self.allocator, acc, sc);
                    acc.deinit(self.allocator);
                    acc = next;
                }
                var_polys[v] = acc;
            } else {
                var found_pr: ?nia_mod.BilinearEq = null;
                for (self.nra_solver.prods.items) |pr| {
                    if (pr.prod == v) {
                        found_pr = pr;
                        break;
                    }
                }
                const pr = found_pr orelse {
                    for (var_polys[0..built_vp]) |*mp| mp.deinit(self.allocator);
                    self.allocator.free(var_polys);
                    return null;
                };
                var_polys[v] = try nlsat_mod.MultiPoly.mul(self.allocator, var_polys[pr.lhs], var_polys[pr.rhs]);
                if (var_polys[pr.lhs].terms.len > 0 and var_polys[pr.rhs].terms.len > 0 and var_polys[v].terms.len == 0) {
                    built_vp = v + 1;
                    scale_unsafe.* = true;
                    for (var_polys[0..built_vp]) |*mp| mp.deinit(self.allocator);
                    self.allocator.free(var_polys);
                    return null;
                }
            }
            built_vp = v + 1;
            if (hasExtremePolyCoeff(&var_polys[v])) {
                scale_unsafe.* = true;
                for (var_polys[0..built_vp]) |*mp| mp.deinit(self.allocator);
                self.allocator.free(var_polys);
                return null;
            }
        }

        var cad = nlsat_mod.NlsatSolver.init(self.allocator);
        errdefer cad.deinit();
        cad.num_vars = num_cad_vars;

        // Remaining permanent inequalities (e.g. symbolic division `q * den == num`!):
        var rem_i: usize = 0;
        while (rem_i < self.nra_solver.ineqs.items.len) : (rem_i += 1) {
            if (consumed_iq[rem_i]) continue;
            const iq = self.nra_solver.ineqs.items[rem_i];
            var acc = try nlsat_mod.MultiPoly.constant(self.allocator, -iq.rhs);
            defer acc.deinit(self.allocator);
            for (iq.terms) |t| {
                var sc = try var_polys[t.var_id].scale(self.allocator, t.coeff);
                defer sc.deinit(self.allocator);
                const next = try nlsat_mod.MultiPoly.add(self.allocator, acc, sc);
                acc.deinit(self.allocator);
                acc = next;
            }
            var is_eq = false;
            if (rem_i + 1 < self.nra_solver.ineqs.items.len and !consumed_iq[rem_i + 1]) {
                const iq2 = self.nra_solver.ineqs.items[rem_i + 1];
                if (iq2.terms.len == iq.terms.len and @abs(iq2.rhs + iq.rhs) <= 1e-12) {
                    var ok_opp = true;
                    for (iq.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or @abs(t1.coeff + t2.coeff) > 1e-12) {
                            ok_opp = false;
                            break;
                        }
                    }
                    if (ok_opp) {
                        is_eq = true;
                        rem_i += 1;
                    }
                }
            }
            try cad.assertPoly(acc, if (is_eq) .eq else .le);
        }

        self.nlsat_cache = .{
            .cad = cad,
            .var_polys = var_polys,
            .synced_vars = n,
            .synced_ineqs = self.nra_solver.ineqs.items.len,
            .synced_prods = self.nra_solver.prods.items.len,
        };
        return &self.nlsat_cache.?;
    }

    /// Exact incremental multivariate `NLSAT` CAD check on the active `QF_NRA` theory assignment:
    /// reuses persistent `nlsat_cache` (`push()` / `pop(1)`, learned CAD conflict lemmas, and sub-box cache!)
    /// across both CDCL(T) theory conflict iterations and incremental `(push)`/`(pop)`/`(check-sat)` queries.
    fn isExtremeNraScalar(v: f64) bool {
        if (!std.math.isFinite(v)) return true;
        if (v == 0.0) return false;
        const av = @abs(v);
        return av < 1.0e-6 or av > 1.0e6;
    }

    fn hasExtremeNraScale(self: *const SmtLibRunner, active_indices: []const usize) bool {
        for (self.nra_solver.ineqs.items) |iq| {
            if (isExtremeNraScalar(iq.rhs)) return true;
            for (iq.terms) |t| if (isExtremeNraScalar(t.coeff)) return true;
        }
        for (active_indices) |aidx| {
            const na = self.nra_atoms.items[aidx];
            if (isExtremeNraScalar(na.rhs)) return true;
            for (na.terms) |t| if (isExtremeNraScalar(t.coeff)) return true;
        }
        return false;
    }

    fn hasExtremePolyCoeff(mp: *const nlsat_mod.MultiPoly) bool {
        for (mp.terms) |m| {
            if (isExtremeNraScalar(m.coeff)) return true;
        }
        return false;
    }

    /// Sound exact-rational linear relaxation UNSAT check: treats all product, division,
    /// and transcendental output variables as unconstrained reals and checks whether the
    /// active exact-rational `NraAtom`s + reachable `realToFreshVar` linear defining equations
    /// are Farkas-inconsistent over `R^n`. NEVER returns `.sat` (only Farkas-verified UNSAT)!
    fn tryRefuteViaExactLinearRelaxation(
        self: *const SmtLibRunner,
        active_indices: []const usize,
        active_signs: []const bool,
    ) Allocator.Error!bool {
        var exact_cnt: usize = 0;
        for (active_indices) |aidx| {
            if (self.nra_atoms.items[aidx].has_exact_rat) exact_cnt += 1;
        }
        if (exact_cnt == 0) return false;
        const n = self.nra_solver.vars.items.len;
        var rs = rat_simplex.RationalSimplex.init(self.allocator);
        defer rs.deinit();
        rs.ensureVars(n);

        const reach = try self.allocator.alloc(bool, n);
        defer if (n > 0) self.allocator.free(reach);
        @memset(reach, false);

        for (active_indices, active_signs) |aidx, is_pos| {
            const na = self.nra_atoms.items[aidx];
            if (!na.has_exact_rat) continue;
            for (na.rat_terms) |*t| if (t.var_id < n and !t.coeff.isZero()) {
                reach[t.var_id] = true;
            };
            if (is_pos) {
                try rs.addConstraint(na.rat_terms, &na.rat_rhs, na.strict_pos);
            } else {
                try rs.addGe(na.rat_terms, &na.rat_rhs);
                if (na.strict_neg) {
                    rs.constraints.items[rs.constraints.items.len - 1].strict = true;
                }
            }
        }

        var changed = true;
        while (changed) {
            changed = false;
            for (self.exact_nra_eqs.items) |eq| {
                if (eq.aux_prod_var != null) continue;
                if (eq.owner_var < n and reach[eq.owner_var]) {
                    for (eq.terms) |*t| if (t.var_id < n and !t.coeff.isZero() and !reach[t.var_id]) {
                        reach[t.var_id] = true;
                        changed = true;
                    };
                }
            }
        }
        for (self.exact_nra_eqs.items) |eq| {
            if (eq.aux_prod_var != null) continue;
            if (eq.owner_var < n and reach[eq.owner_var]) {
                try rs.addEq(eq.terms, &eq.rhs);
            }
        }

        var res = try rs.solve();
        defer res.deinit(self.allocator);
        return res == .unsat;
    }

    fn trySolveNraViaNlsat(
        self: *SmtLibRunner,
        idxs: []const usize,
        signs: []const bool,
        scale_unsafe: *bool,
    ) Allocator.Error!?nia_mod.NraSolver.Result {
        if (self.had_inexact_real_split) {
            scale_unsafe.* = true;
            return null;
        }
        for (self.exact_nra_eqs.items) |*eq| {
            if (!(try eq.isExactF64(self.allocator))) {
                scale_unsafe.* = true;
                return null;
            }
        }
        for (idxs) |aidx| {
            if (!(try self.nra_atoms.items[aidx].matchesF64Exact(self.allocator))) {
                scale_unsafe.* = true;
                return null;
            }
        }
        const nc = (try self.ensureNlsatCache(scale_unsafe)) orelse return null;
        const n = nc.synced_vars;
        for (nc.var_polys) |*vp| {
            if (hasExtremePolyCoeff(vp)) {
                scale_unsafe.* = true;
                return null;
            }
        }

        nc.cad.push();
        defer nc.cad.pop(1);

        // Active boolean-assigned `NraAtom`s with exact strict/non-strict sign conditions!
        var pending_le: std.ArrayList(nlsat_mod.MultiPoly) = .empty;
        defer {
            for (pending_le.items) |*mp| mp.deinit(self.allocator);
            pending_le.deinit(self.allocator);
        }

        for (idxs, signs) |aidx, is_pos| {
            const na = self.nra_atoms.items[aidx];
            var acc = try nlsat_mod.MultiPoly.constant(self.allocator, -na.rhs);
            var acc_owned = true;
            defer if (acc_owned) acc.deinit(self.allocator);
            for (na.terms) |t| {
                var sc = try nc.var_polys[t.var_id].scale(self.allocator, t.coeff);
                defer sc.deinit(self.allocator);
                const next = try nlsat_mod.MultiPoly.add(self.allocator, acc, sc);
                acc.deinit(self.allocator);
                acc = next;
            }
            if (hasExtremePolyCoeff(&acc)) {
                scale_unsafe.* = true;
                return null;
            }

            if (is_pos) {
                if (na.strict_pos) {
                    try nc.cad.assertPoly(acc, .lt);
                } else {
                    // Check if `-acc <= 0` was already seen -> upgrade to exact `.eq` (`acc == 0`)!
                    var upgraded = false;
                    for (pending_le.items, 0..) |prev_p, pidx| {
                        var sum_p = try nlsat_mod.MultiPoly.add(self.allocator, prev_p, acc);
                        defer sum_p.deinit(self.allocator);
                        if (sum_p.isZero()) {
                            var removed = pending_le.swapRemove(pidx);
                            defer removed.deinit(self.allocator);
                            try nc.cad.assertPoly(removed, .eq);
                            upgraded = true;
                            break;
                        }
                    }
                    if (!upgraded) {
                        try pending_le.append(self.allocator, acc);
                        acc_owned = false;
                    }
                }
            } else {
                try nc.cad.assertPoly(acc, if (na.strict_neg) .gt else .ge);
            }
        }
        for (pending_le.items) |mp| {
            try nc.cad.assertPoly(mp, .le);
        }

        var cres = try nc.cad.solve();
        defer cres.deinit(self.allocator);
        switch (cres) {
            .unsat => return .unsat,
            .unknown => return null,
            .sat => |cad_pt| {
                const full = try self.allocator.alloc(f64, n);
                for (0..n) |v| {
                    full[v] = nc.var_polys[v].evalFull(cad_pt);
                }
                return .{ .sat = full };
            },
        }
    }

    fn evalNraLinearInterval(terms: []const nia_mod.NraSolver.Term, ivs: []const trans_mod.RealInterval) trans_mod.RealInterval {
        var acc = trans_mod.RealInterval.exact(0.0);
        for (terms) |t| {
            const p = trans_mod.RealInterval.mul(trans_mod.RealInterval.exact(t.coeff), ivs[t.var_id]);
            acc = trans_mod.RealInterval.add(acc, p);
        }
        return acc;
    }

    fn evalNraRatLinearInterval(
        allocator: Allocator,
        terms: []const rat_simplex.Term,
        ivs: []const trans_mod.RealInterval,
    ) Allocator.Error!trans_mod.RealInterval {
        var acc = trans_mod.RealInterval.exact(0.0);
        for (terms) |*t| {
            const c_iv = try t.coeff.toRealInterval(allocator);
            const p = trans_mod.RealInterval.mul(c_iv, ivs[t.var_id]);
            acc = trans_mod.RealInterval.add(acc, p);
        }
        return acc;
    }

    fn atomDefinitelySatisfiedOnIntervals(
        allocator: Allocator,
        na: NraAtom,
        is_pos: bool,
        ivs: []const trans_mod.RealInterval,
    ) Allocator.Error!bool {
        if (na.has_exact_rat) {
            const rhs_iv = try na.rat_rhs.toRealInterval(allocator);
            if (rhs_iv.empty or !std.math.isFinite(rhs_iv.lo) or !std.math.isFinite(rhs_iv.hi)) return false;
            const lhs_iv = try evalNraRatLinearInterval(allocator, na.rat_terms, ivs);
            if (lhs_iv.empty or !std.math.isFinite(lhs_iv.lo) or !std.math.isFinite(lhs_iv.hi)) return false;
            const diff_iv = trans_mod.RealInterval.sub(lhs_iv, rhs_iv);
            if (diff_iv.empty or !std.math.isFinite(diff_iv.lo) or !std.math.isFinite(diff_iv.hi)) return false;
            if (is_pos) {
                return if (na.strict_pos) (diff_iv.hi < 0.0) else (diff_iv.hi <= 0.0);
            }
            return if (na.strict_neg) (diff_iv.lo > 0.0) else (diff_iv.lo >= 0.0);
        }
        if (!std.math.isFinite(na.rhs)) return false;
        const lhs_iv = evalNraLinearInterval(na.terms, ivs);
        if (lhs_iv.empty or !std.math.isFinite(lhs_iv.lo) or !std.math.isFinite(lhs_iv.hi)) return false;
        if (is_pos) {
            return if (na.strict_pos) (lhs_iv.hi < na.rhs) else (lhs_iv.hi <= na.rhs);
        }
        return if (na.strict_neg) (lhs_iv.lo > na.rhs) else (lhs_iv.lo >= na.rhs);
    }

    fn nraConstraintMatches(
        a: NraAtom,
        sa: f64,
        b: NraAtom,
        sb: f64,
        opposite: bool,
    ) bool {
        const rhs_a = sa * a.rhs;
        const rhs_b = if (opposite) -(sb * b.rhs) else (sb * b.rhs);
        if (rhs_a != rhs_b) return false;
        if (a.terms.len != b.terms.len) return false;
        // Require distinct `var_id`s in `a.terms` and exact 1-to-1 term-set equality (zero tolerance):
        for (a.terms, 0..) |ta, ia| {
            for (a.terms[0..ia]) |prev| if (prev.var_id == ta.var_id) return false;
            const ca = sa * ta.coeff;
            var found_cnt: usize = 0;
            for (b.terms) |tb| {
                if (tb.var_id == ta.var_id) {
                    const cb = if (opposite) -(sb * tb.coeff) else (sb * tb.coeff);
                    if (ca != cb) return false;
                    found_cnt += 1;
                }
            }
            if (found_cnt != 1) return false;
        }
        return true;
    }

    /// Formally certifies a candidate `.sat` witness `pt` returned by floating-point `NlsatSolver` or `NraSolver`:
    /// - Tier 1: Exact BigRat point evaluation across the entire topological DAG
    ///   (`prods`, `realToFreshVar` affine definitions, permanent `ineqs`, and active `nra_atoms`).
    /// - Baseline-only Tier 2: Rigorous Krawczyk-Brouwer fixed-point existence certificate (`K(B) ⊂ int(B)`) for square
    ///   or underdetermined irrational algebraic equality systems (e.g. `x^2 + y^2 == 1 /\ x == y /\ x > 0`),
    ///   with all residual inequalities formally verified on the contracted box `K(B)`.
    /// NEVER accepts an uncertified floating-point witness!
    fn certifyNraSatWitness(
        self: *const SmtLibRunner,
        pt: []f64,
        active_indices: []const usize,
        active_signs: []const bool,
    ) Allocator.Error!bool {
        if (self.had_inexact_real_split) return false;
        for (self.exact_nra_eqs.items) |*eq| {
            if (!(try eq.isExactF64(self.allocator))) return false;
        }
        for (active_indices) |aidx| {
            if (!(try self.nra_atoms.items[aidx].matchesF64Exact(self.allocator))) return false;
        }
        const n = self.nra_solver.vars.items.len;
        if (n == 0) {
            for (self.nra_solver.ineqs.items) |iq| {
                if (iq.terms.len != 0 or !std.math.isFinite(iq.rhs) or 0.0 > iq.rhs) return false;
            }
            for (active_indices, active_signs) |aidx, is_pos| {
                if (!(try atomDefinitelySatisfiedOnIntervals(self.allocator, self.nra_atoms.items[aidx], is_pos, &.{}))) return false;
            }
            return true;
        }
        if (pt.len != n) return false;
        if (self.trans_defs.items.len > 0 or self.div_defs.items.len > 0) return false;

        // Classify every variable in strict topological order (`primary`, `prod`, or exact `realToFreshVar` affine def):
        const VarKind = union(enum) {
            primary,
            prod: usize,
            aff: usize,
        };
        const var_kind = try self.allocator.alloc(VarKind, n);
        defer self.allocator.free(var_kind);
        @memset(var_kind, .primary);

        const is_user_var = try self.allocator.alloc(bool, n);
        defer self.allocator.free(is_user_var);
        @memset(is_user_var, false);
        for (self.fun_list.items) |decl| {
            if (decl.const_real_var) |rv| {
                if (rv < n) is_user_var[rv] = true;
            }
        }

        for (self.nra_solver.prods.items, 0..) |pr, pi| {
            if (pr.prod >= n or pr.lhs >= pr.prod or pr.rhs >= pr.prod) return false;
            if (is_user_var[pr.prod] or var_kind[pr.prod] != .primary) return false;
            var_kind[pr.prod] = .{ .prod = pi };
        }

        const consumed_iq = try self.allocator.alloc(bool, self.nra_solver.ineqs.items.len);
        defer if (consumed_iq.len > 0) self.allocator.free(consumed_iq);
        @memset(consumed_iq, false);
        var iq_i: usize = 0;
        while (iq_i + 1 < self.nra_solver.ineqs.items.len) : (iq_i += 1) {
            const iq1 = self.nra_solver.ineqs.items[iq_i];
            const iq2 = self.nra_solver.ineqs.items[iq_i + 1];
            if (iq1.terms.len >= 1 and iq1.terms.len == iq2.terms.len and
                iq1.rhs == -iq2.rhs and iq1.terms[0].coeff == 1.0)
            {
                const def_v = iq1.terms[0].var_id;
                if (def_v < n and !is_user_var[def_v] and var_kind[def_v] == .primary) {
                    var exact_dag = true;
                    for (iq1.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or t1.coeff != -t2.coeff) {
                            exact_dag = false;
                            break;
                        }
                    }
                    for (iq1.terms[1..]) |t| {
                        if (t.var_id >= def_v) {
                            exact_dag = false;
                            break;
                        }
                    }
                    if (exact_dag) {
                        for (self.exact_nra_eqs.items) |*eq| {
                            if (eq.owner_var == def_v and eq.aux_prod_var == null) {
                                if (!(try LinearReal.linearFormsMatchF64Exact(self.allocator, iq1.terms, iq1.rhs, eq.terms, &eq.rhs))) {
                                    return false;
                                }
                                break;
                            }
                        }
                        var_kind[def_v] = .{ .aff = iq_i };
                        consumed_iq[iq_i] = true;
                        consumed_iq[iq_i + 1] = true;
                        iq_i += 1;
                    }
                }
            }
        }

        const var_ivs = try self.allocator.alloc(trans_mod.RealInterval, n);
        defer self.allocator.free(var_ivs);

        const propagateBox = struct {
            fn run(
                runner: *const SmtLibRunner,
                vk: []const VarKind,
                ivs: []trans_mod.RealInterval,
            ) bool {
                for (vk, 0..) |kind, v| {
                    switch (kind) {
                        .primary => {
                            if (ivs[v].empty or !std.math.isFinite(ivs[v].lo) or !std.math.isFinite(ivs[v].hi)) return false;
                        },
                        .prod => |pi| {
                            const pr = runner.nra_solver.prods.items[pi];
                            const p = trans_mod.RealInterval.mul(ivs[pr.lhs], ivs[pr.rhs]);
                            if (p.empty or !std.math.isFinite(p.lo) or !std.math.isFinite(p.hi)) return false;
                            ivs[v] = p;
                        },
                        .aff => |ai| {
                            const iq = runner.nra_solver.ineqs.items[ai];
                            const rest = evalNraLinearInterval(iq.terms[1..], ivs);
                            const out = trans_mod.RealInterval.sub(trans_mod.RealInterval.exact(iq.rhs), rest);
                            if (out.empty or !std.math.isFinite(out.lo) or !std.math.isFinite(out.hi)) return false;
                            ivs[v] = out;
                        },
                    }
                }
                return true;
            }
        }.run;

        // Tier 1 (`v1.10.0`): 100% Exact `BigRat` point certification on `pt` (NEVER `f64`-only certification)!
        {
            const rat_vals = try self.allocator.alloc(rat_simplex.BigRat, n);
            var rat_built: usize = 0;
            defer {
                for (rat_vals[0..rat_built]) |*rv| rv.deinit();
                if (n > 0) self.allocator.free(rat_vals);
            }
            var prop_ok = true;
            for (var_kind, 0..) |kind, v| {
                switch (kind) {
                    .primary => {
                        if (!std.math.isFinite(pt[v])) {
                            prop_ok = false;
                            break;
                        }
                        rat_vals[v] = rat_simplex.BigRat.fromF64Exact(self.allocator, pt[v]) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.NonFinite => {
                                prop_ok = false;
                                break;
                            },
                        };
                        rat_built = v + 1;
                    },
                    .prod => |pi| {
                        const pr = self.nra_solver.prods.items[pi];
                        rat_vals[v] = try rat_simplex.BigRat.mul(self.allocator, &rat_vals[pr.lhs], &rat_vals[pr.rhs]);
                        rat_built = v + 1;
                    },
                    .aff => |ai| {
                        const iq = self.nra_solver.ineqs.items[ai];
                        var acc = rat_simplex.BigRat.fromF64Exact(self.allocator, iq.rhs) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.NonFinite => {
                                prop_ok = false;
                                break;
                            },
                        };
                        errdefer acc.deinit();
                        for (iq.terms[1..]) |t| {
                            var tc = rat_simplex.BigRat.fromF64Exact(self.allocator, t.coeff) catch |err| switch (err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                error.NonFinite => {
                                    prop_ok = false;
                                    break;
                                },
                            };
                            defer tc.deinit();
                            var prod = try rat_simplex.BigRat.mul(self.allocator, &tc, &rat_vals[t.var_id]);
                            defer prod.deinit();
                            const nxt = try rat_simplex.BigRat.sub(self.allocator, &acc, &prod);
                            acc.deinit();
                            acc = nxt;
                        }
                        if (!prop_ok) {
                            acc.deinit();
                            break;
                        }
                        rat_vals[v] = acc;
                        rat_built = v + 1;
                    },
                }
            }
            if (prop_ok) {
                var all_ok = true;
                for (self.nra_solver.ineqs.items, 0..) |iq, idx| {
                    if (consumed_iq[idx]) continue;
                    var lhs = rat_simplex.BigRat.zero;
                    defer lhs.deinit();
                    for (iq.terms) |t| {
                        var tc = rat_simplex.BigRat.fromF64Exact(self.allocator, t.coeff) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.NonFinite => {
                                all_ok = false;
                                break;
                            },
                        };
                        defer tc.deinit();
                        var prod = try rat_simplex.BigRat.mul(self.allocator, &tc, &rat_vals[t.var_id]);
                        defer prod.deinit();
                        const nxt = try rat_simplex.BigRat.add(self.allocator, &lhs, &prod);
                        lhs.deinit();
                        lhs = nxt;
                    }
                    if (!all_ok) break;
                    var rhs_r = rat_simplex.BigRat.fromF64Exact(self.allocator, iq.rhs) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        error.NonFinite => {
                            all_ok = false;
                            break;
                        },
                    };
                    defer rhs_r.deinit();
                    if ((try rat_simplex.BigRat.order(self.allocator, &lhs, &rhs_r)) == .gt) {
                        all_ok = false;
                        break;
                    }
                }
                if (all_ok) {
                    for (active_indices, active_signs) |aidx, is_pos| {
                        const na = self.nra_atoms.items[aidx];
                        if (!na.has_exact_rat) {
                            all_ok = false;
                            break;
                        }
                        var lhs = rat_simplex.BigRat.zero;
                        defer lhs.deinit();
                        for (na.rat_terms) |t| {
                            var prod = try rat_simplex.BigRat.mul(self.allocator, &t.coeff, &rat_vals[t.var_id]);
                            defer prod.deinit();
                            const nxt = try rat_simplex.BigRat.add(self.allocator, &lhs, &prod);
                            lhs.deinit();
                            lhs = nxt;
                        }
                        const ord = try rat_simplex.BigRat.order(self.allocator, &lhs, &na.rat_rhs);
                        const ok_atom = if (is_pos)
                            (if (na.strict_pos) ord == .lt else ord != .gt)
                        else
                            (if (na.strict_neg) ord == .gt else ord != .lt);
                        if (!ok_atom) {
                            all_ok = false;
                            break;
                        }
                    }
                }
                if (all_ok) return true;
            }
        }

        // Production polynomial NRA requires a BigRat point or AlgebraicReal
        // witness. The exact CAD path has already attempted the latter; never
        // accept a binary64-only existence box here. Retain the v1.9 interval
        // certifier only for the explicitly disabled-CAD benchmark baseline.
        if (self.enable_exact_cad) return false;

        // Tier 2: Rigorous Krawczyk-Brouwer fixed-point certification for irrational algebraic equalities!
        // Reject immediately if any unconsumed permanent `nra_solver.ineqs` remain:
        for (consumed_iq) |c| if (!c) return false;

        const max_kraw: usize = 8;
        const EqSpec = struct { atom_idx: usize, sign: f64 };
        var eq_specs: [max_kraw]EqSpec = undefined;
        var eq_cnt: usize = 0;

        const atom_is_eq = try self.allocator.alloc(bool, active_indices.len);
        defer if (atom_is_eq.len > 0) self.allocator.free(atom_is_eq);
        @memset(atom_is_eq, false);

        for (0..active_indices.len) |i| {
            if (atom_is_eq[i]) continue;
            const na_i = self.nra_atoms.items[active_indices[i]];
            const nonstrict_i = if (active_signs[i]) !na_i.strict_pos else !na_i.strict_neg;
            if (!nonstrict_i) continue;
            const si: f64 = if (active_signs[i]) 1.0 else -1.0;

            // Check if already covered by an identical/opposite previously recorded equality:
            var dup_covered = false;
            for (eq_specs[0..eq_cnt]) |es| {
                const existing = self.nra_atoms.items[es.atom_idx];
                if (nraConstraintMatches(existing, es.sign, na_i, si, false) or
                    nraConstraintMatches(existing, es.sign, na_i, si, true))
                {
                    atom_is_eq[i] = true;
                    dup_covered = true;
                    break;
                }
            }
            if (dup_covered) continue;

            // Search for exact opposite non-strict active atom forming `F_r == 0`:
            var found_opp: ?usize = null;
            for ((i + 1)..active_indices.len) |j| {
                if (atom_is_eq[j]) continue;
                const na_j = self.nra_atoms.items[active_indices[j]];
                const nonstrict_j = if (active_signs[j]) !na_j.strict_pos else !na_j.strict_neg;
                if (!nonstrict_j) continue;
                const sj: f64 = if (active_signs[j]) 1.0 else -1.0;
                if (nraConstraintMatches(na_i, si, na_j, sj, true)) {
                    found_opp = j;
                    break;
                }
            }
            if (found_opp) |j| {
                if (eq_cnt >= max_kraw) return false;
                eq_specs[eq_cnt] = .{ .atom_idx = active_indices[i], .sign = si };
                eq_cnt += 1;
                atom_is_eq[i] = true;
                atom_is_eq[j] = true;
            }
        }
        if (eq_cnt == 0) return false;

        // Mark primary variables reachable from active equalities:
        const reachable = try self.allocator.alloc(bool, n);
        defer self.allocator.free(reachable);
        @memset(reachable, false);
        for (eq_specs[0..eq_cnt]) |es| {
            for (self.nra_atoms.items[es.atom_idx].terms) |t| {
                if (t.coeff != 0.0) reachable[t.var_id] = true;
            }
        }
        var rev_v: usize = n;
        while (rev_v > 0) {
            rev_v -= 1;
            if (!reachable[rev_v]) continue;
            switch (var_kind[rev_v]) {
                .primary => {},
                .prod => |pi| {
                    const pr = self.nra_solver.prods.items[pi];
                    reachable[pr.lhs] = true;
                    reachable[pr.rhs] = true;
                },
                .aff => |ai| {
                    for (self.nra_solver.ineqs.items[ai].terms[1..]) |t| {
                        if (t.coeff != 0.0) reachable[t.var_id] = true;
                    }
                },
            }
        }

        var prim_vars: std.ArrayList(usize) = .empty;
        defer prim_vars.deinit(self.allocator);
        for (0..n) |v| {
            if (var_kind[v] == .primary and reachable[v]) {
                try prim_vars.append(self.allocator, v);
            }
        }
        const m = eq_cnt;
        const d = prim_vars.items.len;
        if (m > d or d > 32) return false;

        // Compute floating-point Jacobian `J_num[m][d]` at `pt` to pick `m` independent free variables + approximate inverse `R`:
        const val_f = try self.allocator.alloc(f64, n);
        defer self.allocator.free(val_f);
        const grad_f = try self.allocator.alloc(f64, n * d);
        defer self.allocator.free(grad_f);
        @memset(grad_f, 0.0);
        for (0..n) |v| {
            switch (var_kind[v]) {
                .primary => {
                    if (!std.math.isFinite(pt[v])) return false;
                    val_f[v] = pt[v];
                },
                .prod => |pi| {
                    const pr = self.nra_solver.prods.items[pi];
                    val_f[v] = val_f[pr.lhs] * val_f[pr.rhs];
                },
                .aff => |ai| {
                    const iq = self.nra_solver.ineqs.items[ai];
                    var s = iq.rhs;
                    for (iq.terms[1..]) |t| s -= t.coeff * val_f[t.var_id];
                    val_f[v] = s;
                },
            }
            if (!std.math.isFinite(val_f[v])) return false;
        }
        for (prim_vars.items, 0..) |pv, col| {
            grad_f[pv * d + col] = 1.0;
        }
        for (0..n) |v| {
            switch (var_kind[v]) {
                .primary => {},
                .prod => |pi| {
                    const pr = self.nra_solver.prods.items[pi];
                    for (0..d) |col| {
                        grad_f[v * d + col] = grad_f[pr.lhs * d + col] * val_f[pr.rhs] + val_f[pr.lhs] * grad_f[pr.rhs * d + col];
                    }
                },
                .aff => |ai| {
                    const iq = self.nra_solver.ineqs.items[ai];
                    for (0..d) |col| {
                        var s: f64 = 0.0;
                        for (iq.terms[1..]) |t| s -= t.coeff * grad_f[t.var_id * d + col];
                        grad_f[v * d + col] = s;
                    }
                },
            }
        }

        var j_full: [max_kraw][32]f64 = [_][32]f64{[_]f64{0.0} ** 32} ** max_kraw;
        for (0..m) |r| {
            const es = eq_specs[r];
            const na = self.nra_atoms.items[es.atom_idx];
            for (0..d) |col| {
                var s: f64 = 0.0;
                for (na.terms) |t| s += es.sign * t.coeff * grad_f[t.var_id * d + col];
                if (!std.math.isFinite(s)) return false;
                j_full[r][col] = s;
            }
        }

        // Complete-pivoting column selection to choose `m` linearly independent primary variables `free_vars[0..m]`:
        var col_perm: [32]usize = undefined;
        for (0..d) |col| col_perm[col] = col;
        var work: [max_kraw][32]f64 = j_full;
        for (0..m) |k| {
            var best_r: usize = k;
            var best_c: usize = k;
            var best_abs: f64 = 0.0;
            for (k..m) |r| {
                for (k..d) |c| {
                    const av = @abs(work[r][c]);
                    if (av > best_abs) {
                        best_abs = av;
                        best_r = r;
                        best_c = c;
                    }
                }
            }
            if (best_abs < 1.0e-12 or !std.math.isFinite(best_abs)) return false;
            if (best_r != k) {
                for (0..d) |c| std.mem.swap(f64, &work[k][c], &work[best_r][c]);
            }
            if (best_c != k) {
                std.mem.swap(usize, &col_perm[k], &col_perm[best_c]);
                for (0..m) |r| std.mem.swap(f64, &work[r][k], &work[r][best_c]);
            }
            const piv = work[k][k];
            for ((k + 1)..m) |r| {
                const factor = work[r][k] / piv;
                for (k..d) |c| work[r][c] -= factor * work[k][c];
            }
        }

        var free_vars: [max_kraw]usize = undefined;
        var u_center: [max_kraw]f64 = undefined;
        for (0..m) |j| {
            free_vars[j] = prim_vars.items[col_perm[j]];
            u_center[j] = pt[free_vars[j]];
        }

        // Invert the `m x m` submatrix `J_sub[r][j] = j_full[r][col_perm[j]]` via Gauss-Jordan to obtain `R ≈ J_sub^{-1}`:
        var aug: [max_kraw][2 * max_kraw]f64 = [_][2 * max_kraw]f64{[_]f64{0.0} ** (2 * max_kraw)} ** max_kraw;
        for (0..m) |r| {
            for (0..m) |c| aug[r][c] = j_full[r][col_perm[c]];
            aug[r][m + r] = 1.0;
        }
        for (0..m) |k| {
            var piv_r: usize = k;
            var piv_abs: f64 = @abs(aug[k][k]);
            for ((k + 1)..m) |r| {
                const av = @abs(aug[r][k]);
                if (av > piv_abs) {
                    piv_abs = av;
                    piv_r = r;
                }
            }
            if (piv_abs < 1.0e-12 or !std.math.isFinite(piv_abs)) return false;
            if (piv_r != k) {
                for (0..(2 * m)) |c| std.mem.swap(f64, &aug[k][c], &aug[piv_r][c]);
            }
            const diag = aug[k][k];
            for (0..(2 * m)) |c| aug[k][c] /= diag;
            for (0..m) |r| {
                if (r == k) continue;
                const factor = aug[r][k];
                if (factor == 0.0) continue;
                for (0..(2 * m)) |c| aug[r][c] -= factor * aug[k][c];
            }
        }
        var r_mat: [max_kraw][max_kraw]f64 = undefined;
        for (0..m) |r| {
            for (0..m) |c| {
                const v = aug[r][m + c];
                if (!std.math.isFinite(v)) return false;
                r_mat[r][c] = v;
            }
        }

        // Exact directed-rounding evaluation of `F(u_center)` (with all non-free primary vars fixed at exact binary64 `pt[v]`):
        for (0..n) |v| {
            if (var_kind[v] == .primary) var_ivs[v] = trans_mod.RealInterval.exact(pt[v]);
        }
        if (!propagateBox(self, var_kind, var_ivs)) return false;
        var f_uc: [max_kraw]trans_mod.RealInterval = undefined;
        for (0..m) |r| {
            const es = eq_specs[r];
            const na = self.nra_atoms.items[es.atom_idx];
            const lhs_iv = evalNraLinearInterval(na.terms, var_ivs);
            const diff_iv = trans_mod.RealInterval.sub(lhs_iv, trans_mod.RealInterval.exact(na.rhs));
            f_uc[r] = if (es.sign < 0.0) trans_mod.RealInterval.neg(diff_iv) else diff_iv;
            if (f_uc[r].empty or !std.math.isFinite(f_uc[r].lo) or !std.math.isFinite(f_uc[r].hi)) return false;
        }

        const grad_iv = try self.allocator.alloc(trans_mod.RealInterval, n * m);
        defer self.allocator.free(grad_iv);

        // Try rigorous Krawczyk verification boxes `B = u_center + [-eps, +eps]^m`:
        for ([_]f64{ 1.0e-12, 1.0e-9, 1.0e-6 }) |eps| {
            var box: [max_kraw]trans_mod.RealInterval = undefined;
            var box_ok = true;
            for (0..m) |j| {
                const rad = eps * @max(@as(f64, 1.0), @abs(u_center[j]));
                box[j] = trans_mod.RealInterval.init(
                    trans_mod.subDown(u_center[j], rad),
                    trans_mod.addUp(u_center[j], rad),
                );
                if (box[j].empty or !std.math.isFinite(box[j].lo) or !std.math.isFinite(box[j].hi)) {
                    box_ok = false;
                    break;
                }
            }
            if (!box_ok) continue;
            for (0..n) |v| {
                if (var_kind[v] == .primary) var_ivs[v] = trans_mod.RealInterval.exact(pt[v]);
            }
            for (0..m) |j| var_ivs[free_vars[j]] = box[j];
            if (!propagateBox(self, var_kind, var_ivs)) continue;

            // Exact forward-mode interval AD over topological DAG `0..n-1`:
            for (grad_iv) |*g| g.* = trans_mod.RealInterval.exact(0.0);
            for (0..m) |j| grad_iv[free_vars[j] * m + j] = trans_mod.RealInterval.exact(1.0);
            var ad_ok = true;
            for (0..n) |v| {
                switch (var_kind[v]) {
                    .primary => {},
                    .prod => |pi| {
                        const pr = self.nra_solver.prods.items[pi];
                        for (0..m) |j| {
                            const g1 = trans_mod.RealInterval.mul(grad_iv[pr.lhs * m + j], var_ivs[pr.rhs]);
                            const g2 = trans_mod.RealInterval.mul(var_ivs[pr.lhs], grad_iv[pr.rhs * m + j]);
                            const gs = trans_mod.RealInterval.add(g1, g2);
                            if (gs.empty or !std.math.isFinite(gs.lo) or !std.math.isFinite(gs.hi)) {
                                ad_ok = false;
                                break;
                            }
                            grad_iv[v * m + j] = gs;
                        }
                    },
                    .aff => |ai| {
                        const iq = self.nra_solver.ineqs.items[ai];
                        for (0..m) |j| {
                            var s = trans_mod.RealInterval.exact(0.0);
                            for (iq.terms[1..]) |t| {
                                const p = trans_mod.RealInterval.mul(trans_mod.RealInterval.exact(t.coeff), grad_iv[t.var_id * m + j]);
                                s = trans_mod.RealInterval.sub(s, p);
                            }
                            if (s.empty or !std.math.isFinite(s.lo) or !std.math.isFinite(s.hi)) {
                                ad_ok = false;
                                break;
                            }
                            grad_iv[v * m + j] = s;
                        }
                    },
                }
                if (!ad_ok) break;
            }
            if (!ad_ok) continue;

            var j_iv: [max_kraw][max_kraw]trans_mod.RealInterval = undefined;
            for (0..m) |r| {
                const es = eq_specs[r];
                const na = self.nra_atoms.items[es.atom_idx];
                for (0..m) |j| {
                    var s = trans_mod.RealInterval.exact(0.0);
                    for (na.terms) |t| {
                        const p = trans_mod.RealInterval.mul(trans_mod.RealInterval.exact(es.sign * t.coeff), grad_iv[t.var_id * m + j]);
                        s = trans_mod.RealInterval.add(s, p);
                    }
                    if (s.empty or !std.math.isFinite(s.lo) or !std.math.isFinite(s.hi)) {
                        ad_ok = false;
                        break;
                    }
                    j_iv[r][j] = s;
                }
                if (!ad_ok) break;
            }
            if (!ad_ok) continue;

            // Compute exact directed-rounding Krawczyk box `K(B) = u_center - R*F(u_center) + (I - R*J(B))*(B - u_center)`:
            var k_box: [max_kraw]trans_mod.RealInterval = undefined;
            var strictly_inside = true;
            for (0..m) |i| {
                var rf = trans_mod.RealInterval.exact(0.0);
                for (0..m) |r| {
                    rf = trans_mod.RealInterval.add(rf, trans_mod.RealInterval.mul(trans_mod.RealInterval.exact(r_mat[i][r]), f_uc[r]));
                }
                var corr = trans_mod.RealInterval.exact(0.0);
                for (0..m) |j| {
                    var rj = trans_mod.RealInterval.exact(0.0);
                    for (0..m) |r| {
                        rj = trans_mod.RealInterval.add(rj, trans_mod.RealInterval.mul(trans_mod.RealInterval.exact(r_mat[i][r]), j_iv[r][j]));
                    }
                    const m_ij = trans_mod.RealInterval.sub(trans_mod.RealInterval.exact(if (i == j) 1.0 else 0.0), rj);
                    const delta_j = trans_mod.RealInterval.sub(box[j], trans_mod.RealInterval.exact(u_center[j]));
                    corr = trans_mod.RealInterval.add(corr, trans_mod.RealInterval.mul(m_ij, delta_j));
                }
                const ki = trans_mod.RealInterval.add(trans_mod.RealInterval.sub(trans_mod.RealInterval.exact(u_center[i]), rf), corr);
                if (ki.empty or !std.math.isFinite(ki.lo) or !std.math.isFinite(ki.hi) or !(ki.lo > box[i].lo and ki.hi < box[i].hi)) {
                    strictly_inside = false;
                    break;
                }
                k_box[i] = ki;
            }
            if (!strictly_inside) continue;

            // Brouwer fixed point guarantees a unique exact `u* ∈ K(B)` with `F(u*) = 0`!
            // Verify EVERY non-equality active atom holds definitely on ALL of `K(B)`:
            for (0..n) |v| {
                if (var_kind[v] == .primary) var_ivs[v] = trans_mod.RealInterval.exact(pt[v]);
            }
            for (0..m) |j| var_ivs[free_vars[j]] = k_box[j];
            if (!propagateBox(self, var_kind, var_ivs)) continue;

            var rem_ok = true;
            for (active_indices, active_signs, 0..) |aidx, is_pos, k| {
                if (atom_is_eq[k]) continue;
                if (!(try atomDefinitelySatisfiedOnIntervals(self.allocator, self.nra_atoms.items[aidx], is_pos, var_ivs))) {
                    rem_ok = false;
                    break;
                }
            }
            if (rem_ok) {
                for (0..m) |j| pt[free_vars[j]] = k_box[j].midpoint();
                for (0..n) |v| {
                    if (var_kind[v] != .primary) pt[v] = var_ivs[v].midpoint();
                }
                return true;
            }
        }
        return false;
    }

    fn buildNraSubSolver(self: *const SmtLibRunner, idxs: []const usize, signs: []const bool, strict_delta: f64) Allocator.Error!nia_mod.NraSolver {
        var sub = nia_mod.NraSolver.init(self.allocator);
        errdefer sub.deinit();
        for (self.nra_solver.vars.items) |vb| _ = try sub.addVar(vb.lo, vb.hi);
        try sub.prods.appendSlice(self.allocator, self.nra_solver.prods.items);
        for (self.nra_solver.ineqs.items) |iq| try sub.addLe(iq.terms, iq.rhs);

        for (idxs, signs) |aidx, is_pos| {
            const na = self.nra_atoms.items[aidx];
            if (is_pos) {
                const rhs = if (na.strict_pos) na.rhs - strict_delta else na.rhs;
                try sub.addLe(na.terms, rhs);
            } else {
                const neg_t = try self.allocator.alloc(nia_mod.NraSolver.Term, na.terms.len);
                defer self.allocator.free(neg_t);
                for (na.terms, 0..) |t, i| neg_t[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
                const rhs = if (na.strict_neg) -na.rhs - strict_delta else -na.rhs;
                try sub.addLe(neg_t, rhs);
            }
        }
        return sub;
    }

    // --- Output Writers (`get-unsat-core`, `get-value`, `get-proof`, `get-info :all-statistics`, `get-model`) ---

    fn writeSExpr(writer: anytype, s: SExpr) Allocator.Error!void {
        switch (s) {
            .atom => |a| try writer.writeAll(a),
            .str_lit => |st| {
                try writer.writeAll("\"");
                for (st) |ch| {
                    if (ch == '"') try writer.writeAll("\"\"") else try writer.print("{c}", .{ch});
                }
                try writer.writeAll("\"");
            },
            .list => |items| {
                try writer.writeAll("(");
                for (items, 0..) |it, i| {
                    if (i > 0) try writer.writeAll(" ");
                    try writeSExpr(writer, it);
                }
                try writer.writeAll(")");
            },
        }
    }

    fn writeUnsatCore(self: *const SmtLibRunner, writer: anytype) Allocator.Error!void {
        try writer.writeAll("(");
        for (self.last_unsat_core_names.items, 0..) |nm, i| {
            if (i > 0) try writer.writeAll(" ");
            try writer.writeAll(nm);
        }
        try writer.writeAll(")\n");
    }

    fn writeGetValue(self: *const SmtLibRunner, exprs: []const SExpr, writer: anytype) SmtLibError!void {
        try writer.writeAll("(");
        for (exprs, 0..) |ex, i| {
            if (i > 0) try writer.writeAll("\n ");
            try writer.writeAll("(");
            try writeSExpr(writer, ex);
            try writer.writeAll(" ");
            try self.evalAndWriteModelValue(ex, writer);
            try writer.writeAll(")");
        }
        try writer.writeAll(")\n");
    }

    const ModelEvaluator = model_eval_mod.Evaluator(SmtLibRunner, SExpr, Sort, SmtLibError);

    fn evalAndWriteModelValue(self: *const SmtLibRunner, ex: SExpr, writer: anytype) SmtLibError!void {
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        var evaluator = ModelEvaluator.init(self, arena.allocator());
        const value = try evaluator.eval(ex, &.{}, 0);
        try self.writeConcreteModelValue(value, writer);
    }

    fn writeConcreteModelValue(self: *const SmtLibRunner, value: ModelEvaluator.Value, writer: anytype) SmtLibError!void {
        switch (value) {
            .bool_ => |b| try writer.writeAll(if (b) "true" else "false"),
            .number => |n| {
                if (n.real) {
                    try writeExactBigRatOrFormatted(self.allocator, writer, &n.value, n.value.toF64Approx());
                } else {
                    try writeExactBigInt(self.allocator, writer, &n.value.num);
                }
            },
            .bv => |b| try writer.print("(_ bv{d} {d})", .{ b.value, b.width }),
            .fp => |f| try writeFpBitLiteral(writer, f.fmt, f.value),
            .rounding_mode => |rm| try writer.writeAll(rm.smtName()),
            .uf => |u| try writer.print("{s}!val!{d}", .{ self.sort_names.items[u.sort_id], u.rep }),
            .datatype => |d| {
                if (d.rep) |rep| {
                    try writer.print("{s}!val!{d}", .{ self.dt_names.items[d.sort_id], rep });
                } else {
                    var name: ?[]const u8 = null;
                    for (self.fun_list.items) |decl| {
                        if (decl.dt_role == .ctor and decl.dt_role.ctor.dt_id == d.sort_id and decl.dt_role.ctor.ctor_idx == d.ctor) {
                            name = decl.name;
                            break;
                        }
                    }
                    const ctor_name = name orelse return error.NoModelAvailable;
                    if (d.fields.len > 0) try writer.writeAll("(");
                    try writer.writeAll(ctor_name);
                    for (d.fields) |field| {
                        try writer.writeAll(" ");
                        try self.writeConcreteModelValue(field, writer);
                    }
                    if (d.fields.len > 0) try writer.writeAll(")");
                }
            },
            .array => |a| switch (a.kind) {
                .term => |t| try writer.print("arr!val!{d}", .{self.smt.getEufRep(t)}),
                .constant => |v| {
                    try writer.writeAll("((as const (Array ");
                    try self.writeSortName(writer, a.index_sort);
                    try writer.writeAll(" ");
                    try self.writeSortName(writer, a.elem_sort);
                    try writer.writeAll(")) ");
                    try self.writeConcreteModelValue(v, writer);
                    try writer.writeAll(")");
                },
                .store => |s| {
                    try writer.writeAll("(store ");
                    try self.writeConcreteModelValue(.{ .array = s.base }, writer);
                    try writer.writeAll(" ");
                    try self.writeConcreteModelValue(s.index, writer);
                    try writer.writeAll(" ");
                    try self.writeConcreteModelValue(s.value, writer);
                    try writer.writeAll(")");
                },
                .map => |m| {
                    try writer.print("((_ map {s})", .{m.name});
                    for (m.args) |arg| {
                        try writer.writeAll(" ");
                        try self.writeConcreteModelValue(arg, writer);
                    }
                    try writer.writeAll(")");
                },
            },
            .string => |s| {
                try writer.writeAll("\"");
                for (s) |ch| {
                    if (ch == '"') try writer.writeAll("\"\"") else try writer.print("{c}", .{ch});
                }
                try writer.writeAll("\"");
            },
            .regex => try writer.writeAll("re.none"),
        }
    }

    fn evalGroundModelAtom(self: *const SmtLibRunner, s: SExpr, ms: mbqi_mod.MbqiSort) SmtLibError!mbqi_mod.MbqiVal {
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        var evaluator = ModelEvaluator.init(self, arena.allocator());
        return evaluator.toMbqi(try evaluator.eval(s, &.{}, 0), ms);
    }

    fn writeProof(self: *SmtLibRunner, writer: anytype) SmtLibError!void {
        var bundle = try self.buildProof(self.allocator);
        defer bundle.deinit();
        const checked = try bundle.verifyChecked();
        if (self.proof_format == .alethe) {
            const al = try proof_io.serializeAlethe(self.allocator, bundle.asProblem(), bundle.cert);
            defer self.allocator.free(al);
            try writer.writeAll(al);
            return;
        }
        const txt = try proof_io.serializeText(self.allocator, bundle.asProblem(), bundle.cert);
        defer self.allocator.free(txt);
        try writer.print("(proof :verified {s}\n", .{if (checked) "true" else "false"});
        var lines = std.mem.splitScalar(u8, txt, '\n');
        while (lines.next()) |ln| {
            if (ln.len > 0) try writer.print("  ;; {s}\n", .{ln});
        }
        try writer.writeAll(")\n");
    }

    pub fn writeStats(self: *const SmtLibRunner, writer: anytype) Allocator.Error!void {
        const st = self.smt.sat.stats;
        try writer.writeAll("(:statistics\n");
        try writer.print("  :sat-vars {d}\n", .{self.smt.sat.varCount()});
        try writer.print("  :decisions {d}\n", .{st.decisions});
        try writer.print("  :propagations {d}\n", .{st.propagations});
        try writer.print("  :conflicts {d}\n", .{st.conflicts});
        try writer.print("  :theory-conflicts {d}\n", .{st.theory_conflicts});
        try writer.print("  :eliminated-vars {d}\n", .{st.eliminated_vars});
        try writer.print("  :mbqi-instantiations {d}\n", .{self.smt.mbqi.total_instantiations});
        try writer.writeAll(")\n");
    }

    fn writeObjectives(self: *const SmtLibRunner, writer: anytype) Allocator.Error!void {
        try writer.writeAll("(objectives\n");
        if (self.last_maxsmt_cost) |cost| {
            try writer.print("  (soft-penalty {d})\n", .{cost});
        }
        for (self.last_obj_outcomes.items, 0..) |out, idx| {
            switch (out) {
                .optimal => |v| {
                    if (v < 0) {
                        try writer.print("  (obj!{d} (- {d}))\n", .{ idx, expr.absU128(v) });
                    } else {
                        try writer.print("  (obj!{d} {d})\n", .{ idx, v });
                    }
                },
                .unbounded => try writer.print("  (obj!{d} unbounded)\n", .{idx}),
                .unsat => try writer.print("  (obj!{d} unsat)\n", .{idx}),
                .unknown => try writer.print("  (obj!{d} unknown)\n", .{idx}),
            }
        }
        for (self.last_trans_obj_bounds.items, 0..) |iv, idx| {
            const st: trans_mod.OptStatus = if (idx < self.last_trans_obj_statuses.items.len)
                self.last_trans_obj_statuses.items[idx]
            else if (iv.empty)
                .unsat
            else
                .sat;
            switch (st) {
                .unsat => try writer.print("  (trans-obj!{d} unsat)\n", .{idx}),
                .unknown => try writer.print("  (trans-obj!{d} unknown)\n", .{idx}),
                .sat => {
                    try writer.print("  (trans-obj!{d} (interval ", .{idx});
                    try writeOutwardObjectiveReal(writer, iv.lo, false);
                    try writer.writeAll(" ");
                    try writeOutwardObjectiveReal(writer, iv.hi, true);
                    try writer.writeAll("))\n");
                },
            }
        }
        try writer.writeAll(")\n");
    }

    pub fn writeOutwardObjectiveReal(writer: anytype, val: f64, round_up: bool) Allocator.Error!void {
        if (std.math.isNan(val)) {
            try writer.writeAll("unknown");
            return;
        }
        if (val == -std.math.inf(f64)) {
            try writer.writeAll("(- oo)");
            return;
        }
        if (val == std.math.inf(f64)) {
            try writer.writeAll("oo");
            return;
        }
        if (val == 0.0) {
            try writer.writeAll("0.0");
            return;
        }
        if (try tryWriteExactFixed8(writer, val)) return;
        // Step by 2 ULPs outward and ONLY emit fixed-point `{d:.17}` when `parseDecimalInterval`
        // formally certifies outward enclosure (`s_lo >= val` for upper, `s_hi <= val` for lower)
        // with zero scientific notation; otherwise emit exact 0-ULP binary64 dyadic!
        var nudged = val;
        for (0..2) |_| {
            nudged = if (round_up)
                std.math.nextAfter(f64, nudged, std.math.inf(f64))
            else
                std.math.nextAfter(f64, nudged, -std.math.inf(f64));
        }
        if (std.math.isFinite(nudged)) {
            const mag = @abs(nudged);
            if (mag >= 1.0e-6 and mag < 1.0e15) {
                var buf17: [64]u8 = undefined;
                if (std.fmt.bufPrint(&buf17, "{d:.17}", .{mag})) |s17| {
                    if (std.mem.indexOfAny(u8, s17, "eE") == null) {
                        if (parseDecimalInterval(s17)) |iv17| {
                            const s_lo = if (nudged < 0.0) -iv17.hi else iv17.lo;
                            const s_hi = if (nudged < 0.0) -iv17.lo else iv17.hi;
                            const ok = if (round_up) (s_lo >= val) else (s_hi <= val);
                            if (ok) {
                                if (nudged < 0.0) {
                                    try writer.print("(- {s})", .{s17});
                                } else {
                                    try writer.writeAll(s17);
                                }
                                return;
                            }
                        }
                    }
                } else |_| {}
            }
        }
        try writeExactBinary64Dyadic(writer, val);
    }

    fn writeBigPow2MulDec(writer: anytype, init_val: u64, exp2: u32) Allocator.Error!void {
        // Base-10^9 limbs in little-endian order (`2^1074 < 10^324` -> at most 38 limbs).
        var limbs: [42]u32 = undefined;
        var len: usize = 0;
        var v = init_val;
        if (v == 0) {
            try writer.writeAll("0.0");
            return;
        }
        while (v > 0) {
            limbs[len] = @intCast(v % 1_000_000_000);
            v /= 1_000_000_000;
            len += 1;
        }
        var rem = exp2;
        while (rem > 0) {
            const shift: u5 = @intCast(@min(rem, @as(u32, 29)));
            rem -= shift;
            var carry: u64 = 0;
            for (0..len) |i| {
                const prod: u64 = (@as(u64, limbs[i]) << shift) + carry;
                limbs[i] = @intCast(prod % 1_000_000_000);
                carry = prod / 1_000_000_000;
            }
            while (carry > 0) {
                limbs[len] = @intCast(carry % 1_000_000_000);
                carry /= 1_000_000_000;
                len += 1;
            }
        }
        try writer.print("{d}", .{limbs[len - 1]});
        var idx = len - 1;
        while (idx > 0) {
            idx -= 1;
            try writer.print("{d:0>9}", .{limbs[idx]});
        }
        try writer.writeAll(".0");
    }

    fn tryWriteExactFixed8(writer: anytype, val: f64) Allocator.Error!bool {
        if (val == 0.0) {
            try writer.writeAll("0.00000000");
            return true;
        }
        if (!std.math.isFinite(val)) return false;
        const mag = @abs(val);
        if (mag < 1.0e-6 or mag >= 1.0e15) return false;
        const bits: u64 = @bitCast(val);
        const neg = (bits >> 63) != 0;
        const raw_exp: u32 = @intCast((bits >> 52) & 0x7ff);
        const frac: u64 = bits & 0x000f_ffff_ffff_ffff;
        var mant: u64 = if (raw_exp == 0) frac else ((@as(u64, 1) << 52) | frac);
        var exp2: i32 = if (raw_exp == 0) -1074 else (@as(i32, @intCast(raw_exp)) - 1075);
        const tz: u6 = @intCast(@ctz(mant));
        mant >>= tz;
        exp2 += @as(i32, tz);
        // Exact reduced dyadic `mant * 2^exp2` (odd `mant`) equals an exact 8-fractional-digit decimal
        // iff `exp2 >= -8`, in which case `mant * 2^(exp2 + 8) * 5^8 < 10^23 << 2^128` is exact in `u128`!
        if (exp2 < -8) return false;
        const shift: u7 = @intCast(exp2 + 8);
        const scaled: u128 = (@as(u128, mant) << shift) * 390_625;
        const int_part: u128 = scaled / 100_000_000;
        const frac_part: u128 = scaled % 100_000_000;
        if (neg) {
            try writer.print("(- {d}.{d:0>8})", .{ int_part, frac_part });
        } else {
            try writer.print("{d}.{d:0>8}", .{ int_part, frac_part });
        }
        return true;
    }

    fn writeExactBinary64Dyadic(writer: anytype, val: f64) Allocator.Error!void {
        const bits: u64 = @bitCast(val);
        const neg = (bits >> 63) != 0;
        const raw_exp: u32 = @intCast((bits >> 52) & 0x7ff);
        const frac: u64 = bits & 0x000f_ffff_ffff_ffff;
        var mant: u64 = if (raw_exp == 0) frac else ((@as(u64, 1) << 52) | frac);
        var exp2: i32 = if (raw_exp == 0) -1074 else (@as(i32, @intCast(raw_exp)) - 1075);
        if (mant == 0) {
            try writer.writeAll("0.00000000");
            return;
        }
        const tz: u6 = @intCast(@ctz(mant));
        mant >>= tz;
        exp2 += @as(i32, tz);
        if (neg) try writer.writeAll("(- ");
        if (exp2 >= 0) {
            try writeBigPow2MulDec(writer, mant, @intCast(exp2));
        } else {
            try writer.writeAll("(/ ");
            try writeBigPow2MulDec(writer, mant, 0);
            try writer.writeAll(" ");
            try writeBigPow2MulDec(writer, 1, @intCast(-exp2));
            try writer.writeAll(")");
        }
        if (neg) try writer.writeAll(")");
    }

    fn writeExactBigInt(allocator: Allocator, writer: anytype, val: *const rat_simplex.BigInt) Allocator.Error!void {
        if (val.isNeg()) {
            var abs_v = try val.abs(allocator);
            defer abs_v.deinit();
            const s = try abs_v.toString(allocator);
            defer allocator.free(s);
            try writer.print("(- {s})", .{s});
        } else {
            const s = try val.toString(allocator);
            defer allocator.free(s);
            try writer.writeAll(s);
        }
    }

    fn writeExactBigRatOrFormatted(
        allocator: Allocator,
        writer: anytype,
        exact_val: *const rat_simplex.BigRat,
        f64_val: f64,
    ) Allocator.Error!void {
        if (std.math.isFinite(f64_val)) {
            if (rat_simplex.BigRat.fromF64Exact(allocator, f64_val)) |fr_in| {
                var fr = fr_in;
                defer fr.deinit();
                if (rat_simplex.BigRat.eql(exact_val, &fr)) {
                    try writeFormattedReal(writer, f64_val);
                    return;
                }
            } else |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.NonFinite => {},
            }
        }
        try exact_val.writeSmtlib(allocator, writer);
    }

    pub fn writeFormattedReal(writer: anytype, val: f64) Allocator.Error!void {
        if (val == 0.0 or !std.math.isFinite(val)) {
            try writer.writeAll("0.00000000");
            return;
        }
        // Emit exact 8-digit fixed-point decimal iff `val` is an exact terminating 8-digit decimal (`exp2 >= -8`),
        // otherwise emit exact reduced binary64 dyadic (`(/ <m>.0 <2^k>.0)` or `<m*2^k>.0`) with zero rounding loss!
        if (try tryWriteExactFixed8(writer, val)) return;
        try writeExactBinary64Dyadic(writer, val);
    }

    fn writeSortName(self: *const SmtLibRunner, writer: anytype, s: Sort) Allocator.Error!void {
        switch (s) {
            .bool_ => try writer.writeAll("Bool"),
            .int => try writer.writeAll("Int"),
            .real => try writer.writeAll("Real"),
            .string => try writer.writeAll("String"),
            .reglan => try writer.writeAll("RegLan"),
            .rounding_mode => try writer.writeAll("RoundingMode"),
            .bv => |w| try writer.print("(_ BitVec {d})", .{w}),
            .fp => |fmt| {
                const fi = fmt.info();
                try writer.print("(_ FloatingPoint {d} {d})", .{ fi.exp_bits, fi.sig_bits });
            },
            .uninterpreted => |sid| try writer.writeAll(self.sort_names.items[sid]),
            .datatype => |dtid| try writer.writeAll(self.dt_names.items[dtid]),
            .array => |asid| try writer.print("Array!{d}", .{asid}),
        }
    }

    fn writeMbqiVal(self: *const SmtLibRunner, writer: anytype, mv: mbqi_mod.MbqiVal, s: Sort) Allocator.Error!void {
        switch (mv) {
            .bool_ => |b| try writer.writeAll(if (b) "true" else "false"),
            .int => |iv| {
                if (iv < 0) try writer.print("(- {d})", .{expr.absU128(iv)}) else try writer.print("{d}", .{iv});
            },
            .bv => |b| try writer.print("(_ bv{d} {d})", .{ b.val, b.width }),
            .uf_code => |uc| {
                const sname = if (s == .uninterpreted) self.sort_names.items[s.uninterpreted] else "U";
                if (self.smt.mbqi.getSortUniverse(uc.sort_id)) |univ| {
                    if (uc.code < univ.len) {
                        try writer.print("{s}!val!{d}", .{ sname, univ[uc.code] });
                        return;
                    }
                }
                try writer.print("{s}!val!{d}", .{ sname, uc.code });
            },
        }
    }

    fn writeModel(self: *const SmtLibRunner, writer: anytype) SmtLibError!void {
        var arena = std.heap.ArenaAllocator.init(self.allocator);
        defer arena.deinit();
        var evaluator = ModelEvaluator.init(self, arena.allocator());
        try writer.writeAll("(model\n");
        for (self.fun_list.items) |decl| {
            if (decl.arg_sorts.len > 0) {
                if (decl.dt_role != .none) continue;
                if (self.smt.mbqi.getFuncInterp(decl.func_id)) |fi| {
                    try writer.print("  (define-fun {s} (", .{decl.name});
                    for (decl.arg_sorts, 0..) |as, i| {
                        if (i > 0) try writer.writeAll(" ");
                        try writer.print("(x!{d} ", .{i});
                        try self.writeSortName(writer, as);
                        try writer.writeAll(")");
                    }
                    try writer.writeAll(") ");
                    try self.writeSortName(writer, decl.ret_sort);
                    try writer.writeAll(" ");
                    for (fi.entries) |ent| {
                        try writer.writeAll("(ite ");
                        if (ent.args.len == 1) {
                            try writer.writeAll("(= x!0 ");
                            try self.writeMbqiVal(writer, ent.args[0], decl.arg_sorts[0]);
                            try writer.writeAll(") ");
                        } else {
                            try writer.writeAll("(and");
                            for (ent.args, 0..) |av, k| {
                                try writer.print(" (= x!{d} ", .{k});
                                try self.writeMbqiVal(writer, av, decl.arg_sorts[k]);
                                try writer.writeAll(")");
                            }
                            try writer.writeAll(") ");
                        }
                        try self.writeMbqiVal(writer, ent.res, decl.ret_sort);
                        try writer.writeAll(" ");
                    }
                    if (fi.else_slope != 0 and decl.arg_sorts.len == 1) {
                        try writer.writeAll("(+ (* ");
                        try self.writeMbqiVal(writer, .{ .int = fi.else_slope }, .int);
                        try writer.writeAll(" x!0) ");
                        try self.writeMbqiVal(writer, fi.else_val, .int);
                        try writer.writeAll(")");
                    } else {
                        try self.writeMbqiVal(writer, fi.else_val, decl.ret_sort);
                    }
                    for (0..fi.entries.len) |_| try writer.writeAll(")");
                    try writer.writeAll(")\n");
                }
                continue;
            }
            switch (decl.ret_sort) {
                .bool_ => {
                    const val = self.smt.getBoolValue(decl.const_bool.?);
                    try writer.print("  (define-fun {s} () Bool {s})\n", .{ decl.name, if (val) "true" else "false" });
                },
                .int => {
                    const lv = decl.const_int_var.?;
                    if (self.last_exact_int_model.getPtr(lv)) |ev| {
                        try writer.print("  (define-fun {s} () Int ", .{decl.name});
                        try writeExactBigInt(self.allocator, writer, ev);
                        try writer.writeAll(")\n");
                    } else {
                        const val = self.smt.getIntValue(lv);
                        if (val < 0) {
                            try writer.print("  (define-fun {s} () Int (- {d}))\n", .{ decl.name, expr.absU128(val) });
                        } else {
                            try writer.print("  (define-fun {s} () Int {d})\n", .{ decl.name, val });
                        }
                    }
                },
                .real => {
                    const rv = decl.const_real_var orelse continue;
                    const val: f64 = if (self.last_nra_model) |nm| (if (rv < nm.len) nm[rv] else 0.0) else 0.0;
                    try writer.print("  (define-fun {s} () Real ", .{decl.name});
                    if (self.last_exact_real_model) |em| {
                        if (rv < em.len) {
                            try writeExactBigRatOrFormatted(self.allocator, writer, &em[rv], val);
                        } else {
                            try writeFormattedReal(writer, val);
                        }
                    } else {
                        try writeFormattedReal(writer, val);
                    }
                    try writer.writeAll(")\n");
                },
                .bv => |w| {
                    if (decl.const_bv) |cbv| {
                        const val = try evaluator.reader.getBvValue(cbv);
                        try writer.print("  (define-fun {s} () (_ BitVec {d}) (_ bv{d} {d}))\n", .{ decl.name, w, val, w });
                    } else if (decl.const_bv_wide) |cw| {
                        const val: u128 = if (self.smt.last_bv_prop_model) |wm|
                            (if (cw.var_ord < wm.len) wm[cw.var_ord] else 0)
                        else
                            0;
                        try writer.print("  (define-fun {s} () (_ BitVec {d}) (_ bv{d} {d}))\n", .{ decl.name, w, val, w });
                    }
                },
                .fp => |fmt| {
                    const fi = fmt.info();
                    const raw = try evaluator.fpNode(decl.const_fp_node.?, 0);
                    try writer.print("  (define-fun {s} () (_ FloatingPoint {d} {d}) ", .{ decl.name, fi.exp_bits, fi.sig_bits });
                    try writeFpBitLiteral(writer, fmt, raw);
                    try writer.writeAll(")\n");
                },
                .rounding_mode => {
                    const rm = try evaluator.rmValue(decl.const_rm_id.?);
                    try writer.print("  (define-fun {s} () RoundingMode {s})\n", .{ decl.name, rm.smtName() });
                },
                .array => |asid| {
                    const rep = self.smt.getEufRep(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () Array!{d} arr!val!{d})\n", .{ decl.name, asid, rep });
                },
                .datatype => |dt_id| {
                    if (decl.dt_role == .ctor) continue;
                    const rep = self.smt.getEufRep(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () {s} {s}!val!{d})\n", .{
                        decl.name,
                        self.dt_names.items[dt_id],
                        self.dt_names.items[dt_id],
                        rep,
                    });
                },
                .uninterpreted => |sid| {
                    const rep = self.smt.getEufRep(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () {s} {s}!val!{d})\n", .{
                        decl.name,
                        self.sort_names.items[sid],
                        self.sort_names.items[sid],
                        rep,
                    });
                },
                .string => {
                    const s_val = evaluator.reader.getStringValue(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () String \"", .{decl.name});
                    for (s_val) |ch| {
                        if (ch == '"') {
                            try writer.writeAll("\"\"");
                        } else {
                            try writer.print("{c}", .{ch});
                        }
                    }
                    try writer.writeAll("\")\n");
                },
                .reglan => {},
            }
        }
        try writer.writeAll(")\n");
    }

    // --- Phase 10 (`v1.0.0`): Hybrid `QF_FP` Evaluation, Pruning, & Bit-Blast Loop ---

    /// Exact single-step arbitrary-precision `BigRat -> IEEE-754 / OCP SoftFloat` rounder.
    /// Uses exact `BigInt` binary exponent extraction, single `BigInt.divFloor`, and exact
    /// remainder/midpoint comparison across ALL `FpFormat`s (`fp4_e2m1`, `fp8_e4m3fn`, `fp8_e5m2`,
    /// `bf16`, `f16`, `f32`, `f64`) and ALL 5 rounding modes (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`)
    /// with zero double-rounding, exact overflow thresholds, and exact subnormal underflow!
    pub fn roundBigRatToFp(
        allocator: Allocator,
        rm: fp_mod.RoundingMode,
        fmt: fp_mod.FpFormat,
        rat: *const rat_simplex.BigRat,
        satfinite: bool,
    ) Allocator.Error!u64 {
        const fi = fmt.info();
        if (rat.isZero()) return fi.pos_zero;

        const sign: u1 = if (rat.isNeg()) 1 else 0;
        const p: i64 = @intCast(fi.sig_bits);
        const e_min: i64 = 1 - @as(i64, fi.bias);
        const e_sub: i64 = e_min - (p - 1);
        const upper_exp_limit: i64 = @as(i64, @intCast(fi.exp_all_ones)) - @as(i64, fi.bias) + 1;

        var abs_num = try rat.num.abs(allocator);
        defer abs_num.deinit();
        const den = &rat.den;

        const b_n: i64 = @intCast(abs_num.bitCountAbs());
        const b_d: i64 = @intCast(den.bitCountAbs());
        const k0: i64 = b_n - b_d;

        // Early underflow: `0 < |r| < 2^(k0 + 1) <= 2^(e_sub - 1) = 0.5 * min_subnormal`.
        if (k0 <= e_sub - 2) {
            const round_up_min = switch (rm) {
                .rne, .rna, .rtz => false,
                .rtp => sign == 0,
                .rtn => sign == 1,
            };
            if (round_up_min) {
                return fp_mod.SoftFloat.packRaw(fmt, sign, 0, 1);
            }
            return if (sign == 1) fi.neg_zero else fi.pos_zero;
        }

        // Early overflow: `|r| > 2^(k0 - 1) >= 2^upper_exp_limit > max_finite` (and above RNE/RNA threshold).
        if (k0 >= upper_exp_limit + 1) {
            const max_fin = fmt.maxFiniteBits();
            const signed_max_fin = if (sign == 1)
                (max_fin | (@as(u64, 1) << @intCast(fi.width - 1)))
            else
                max_fin;
            if (fi.has_inf) {
                const clamp_max = satfinite or switch (rm) {
                    .rne, .rna => false,
                    .rtz => true,
                    .rtp => sign == 1,
                    .rtn => sign == 0,
                };
                if (clamp_max) return signed_max_fin;
                return if (sign == 1) fi.neg_inf else fi.pos_inf;
            }
            if (fi.has_nan) {
                if (satfinite) return signed_max_fin;
                return fp_mod.SoftFloat.packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones);
            }
            return signed_max_fin;
        }

        // Exact leading binary exponent `e = floor(log2(|r|))` in `{k0 - 1, k0}`:
        const ge_pow_k0: bool = if (k0 >= 0) blk: {
            var den_sh = try rat_simplex.BigInt.shiftLeft(allocator, den, @intCast(k0));
            defer den_sh.deinit();
            break :blk rat_simplex.BigInt.order(&abs_num, &den_sh) != .lt;
        } else blk: {
            var num_sh = try rat_simplex.BigInt.shiftLeft(allocator, &abs_num, @intCast(-k0));
            defer num_sh.deinit();
            break :blk rat_simplex.BigInt.order(&num_sh, den) != .lt;
        };
        const e: i64 = if (ge_pow_k0) k0 else (k0 - 1);

        // Unified exact ULP exponent: `e - (p - 1)` for normal, `e_sub = e_min - (p - 1)` for subnormal.
        const ulp_exp: i64 = @max(e, e_min) - (p - 1);
        const shift: i64 = -ulp_exp;

        var num_eff_owned: ?rat_simplex.BigInt = null;
        defer if (num_eff_owned) |*v| v.deinit();
        var den_eff_owned: ?rat_simplex.BigInt = null;
        defer if (den_eff_owned) |*v| v.deinit();

        const num_eff: *const rat_simplex.BigInt = if (shift > 0) blk: {
            num_eff_owned = try rat_simplex.BigInt.shiftLeft(allocator, &abs_num, @intCast(shift));
            break :blk &num_eff_owned.?;
        } else &abs_num;
        const den_eff: *const rat_simplex.BigInt = if (shift < 0) blk: {
            den_eff_owned = try rat_simplex.BigInt.shiftLeft(allocator, den, @intCast(-shift));
            break :blk &den_eff_owned.?;
        } else den;

        var div_res = try rat_simplex.BigInt.divFloor(allocator, num_eff, den_eff);
        defer {
            div_res.q.deinit();
            div_res.r.deinit();
        }

        var sig_p: u64 = switch (div_res.q) {
            .small => |v| @intCast(v),
            .big => |m| m.toInt(u64) catch unreachable,
        };
        const inexact = !div_res.r.isZero();
        const round_up: bool = switch (rm) {
            .rtz => false,
            .rtp => (sign == 0) and inexact,
            .rtn => (sign == 1) and inexact,
            .rne, .rna => blk: {
                if (!inexact) break :blk false;
                var two_rem = try rat_simplex.BigInt.shiftLeft(allocator, &div_res.r, 1);
                defer two_rem.deinit();
                const mid_cmp = rat_simplex.BigInt.order(&two_rem, den_eff);
                if (mid_cmp == .gt) break :blk true;
                if (mid_cmp == .lt) break :blk false;
                break :blk (rm == .rna) or ((sig_p & 1) == 1);
            },
        };

        var biased_exp: i64 = if (e < e_min) 0 else (e - e_min + 1);
        if (round_up) {
            sig_p += 1;
            if (biased_exp == 0) {
                if ((sig_p >> @intCast(fi.frac_bits)) != 0) biased_exp = 1;
            } else if ((sig_p >> @intCast(fi.sig_bits)) != 0) {
                sig_p >>= 1;
                biased_exp += 1;
            }
        }

        const frac_out: u64 = sig_p & fi.frac_all_ones;
        if (fi.has_inf) {
            if (biased_exp >= @as(i64, @intCast(fi.exp_all_ones))) {
                const clamp_max = satfinite or switch (rm) {
                    .rne, .rna => false,
                    .rtz => true,
                    .rtp => sign == 1,
                    .rtn => sign == 0,
                };
                if (clamp_max) {
                    return fp_mod.SoftFloat.packRaw(fmt, sign, fi.exp_all_ones - 1, fi.frac_all_ones);
                }
                return if (sign == 1) fi.neg_inf else fi.pos_inf;
            }
        } else if (fi.has_nan) {
            if (biased_exp > @as(i64, @intCast(fi.exp_all_ones)) or
                (biased_exp == @as(i64, @intCast(fi.exp_all_ones)) and frac_out == fi.frac_all_ones))
            {
                if (satfinite) {
                    return fp_mod.SoftFloat.packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones - 1);
                }
                return fp_mod.SoftFloat.packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones);
            }
        } else {
            if (biased_exp > @as(i64, @intCast(fi.exp_all_ones))) {
                return fp_mod.SoftFloat.packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones);
            }
        }
        return fp_mod.SoftFloat.packRaw(fmt, sign, @intCast(@max(0, biased_exp)), frac_out);
    }

    fn tryParseExactBigRatSExpr(allocator: Allocator, s: SExpr) Allocator.Error!?rat_simplex.BigRat {
        switch (s) {
            .str_lit => return null,
            .atom => |a| {
                if (a.len == 0) return null;
                const first_ok = (a[0] >= '0' and a[0] <= '9') or
                    ((a[0] == '-' or a[0] == '+') and a.len >= 2 and ((a[1] >= '0' and a[1] <= '9') or a[1] == '.'));
                if (!first_ok) return null;
                return rat_simplex.BigRat.parseDecimal(allocator, a) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.InvalidNumber => return null,
                };
            },
            .list => |items| {
                if (items.len == 2 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "-")) {
                    var sub = (try tryParseExactBigRatSExpr(allocator, items[1])) orelse return null;
                    sub.negateInPlace();
                    return sub;
                }
                if (items.len == 3 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "/")) {
                    var rn = (try tryParseExactBigRatSExpr(allocator, items[1])) orelse return null;
                    defer rn.deinit();
                    var rd = (try tryParseExactBigRatSExpr(allocator, items[2])) orelse return null;
                    defer rd.deinit();
                    if (rd.isZero()) return null;
                    return try rat_simplex.BigRat.div(allocator, &rn, &rd);
                }
                return null;
            },
        }
    }

    fn evalRoundingMode(self: *SmtLibRunner, s: SExpr) SmtLibError!struct { id: fp_mod.FpRmId, def_lit: ?sat.Lit } {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .rounding_mode) return error.TypeMismatch;
        return .{ .id = v.rounding_mode.id, .def_lit = v.rounding_mode.def_lit };
    }

    fn evalFpVal(self: *SmtLibRunner, s: SExpr) SmtLibError!struct { fmt: fp_mod.FpFormat, node: fp_mod.FpNodeId, def_lit: ?sat.Lit } {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .fp) return error.TypeMismatch;
        return .{ .fmt = v.fp.fmt, .node = v.fp.node, .def_lit = v.fp.def_lit };
    }

    fn evalRmEq(self: *SmtLibRunner, a: fp_mod.FpRmId, b: fp_mod.FpRmId) SmtLibError!sat.Lit {
        if (a == b) return self.true_lit;
        const rna = self.fp_engine.rm_nodes.items[a];
        const rnb = self.fp_engine.rm_nodes.items[b];
        if (rna == .concrete and rnb == .concrete) {
            return if (rna.concrete == rnb.concrete) self.true_lit else sat.neg(self.true_lit);
        }
        self.has_shared_euf_fp = true;
        var fp_b = self.smt.fpBuilder();
        const la = try self.ensureRmLoweredBounded(&fp_b, a);
        const lb = try self.ensureRmLoweredBounded(&fp_b, b);
        const bva = switch (la) {
            .concrete => |c| try bv_mod.BvBuilder.bvConst(3, @intFromEnum(c)),
            .symbolic => |sv| sv,
        };
        const bvb = switch (lb) {
            .concrete => |c| try bv_mod.BvBuilder.bvConst(3, @intFromEnum(c)),
            .symbolic => |sv| sv,
        };
        return self.smt.blastBvPred(try self.smt.bv.bvEq(bva, bvb));
    }

    fn ensureRmLoweredBounded(self: *SmtLibRunner, fp_b: *fp_mod.FpBuilder, rm_id: fp_mod.FpRmId) SmtLibError!fp_mod.RmVal {
        const had_bv = switch (self.fp_engine.rm_nodes.items[rm_id]) {
            .concrete => true,
            .symbolic_var => |sv| sv.cached_bv != null,
        };
        const rv = try self.fp_engine.ensureRmLowered(fp_b, rm_id);
        if (!had_bv and rv == .symbolic) {
            const le4 = try self.smt.blastBvPred(try self.smt.bv.bvUle(rv.symbolic, try bv_mod.BvBuilder.bvConst(3, 4)));
            try self.smt.assertLit(le4);
        }
        return rv;
    }

    fn mkFpAtomLit(self: *SmtLibRunner, kind: fp_mod.FpTheoryEngine.AtomKind, a: fp_mod.FpNodeId, b: fp_mod.FpNodeId) SmtLibError!sat.Lit {
        const na = self.fp_engine.nodes.items[a];
        if (na.op == .const_) {
            const fmt = na.fmt;
            const ca = na.op.const_;
            switch (kind) {
                .is_nan => return if (fp_mod.SoftFloat.isNaN(fmt, ca)) self.true_lit else sat.neg(self.true_lit),
                .is_inf => return if (fp_mod.SoftFloat.isInf(fmt, ca)) self.true_lit else sat.neg(self.true_lit),
                .is_zero => return if (fp_mod.SoftFloat.isZero(fmt, ca)) self.true_lit else sat.neg(self.true_lit),
                .is_normal => {
                    const cls = fp_mod.SoftFloat.classify(fmt, ca);
                    return if (cls == .pos_norm or cls == .neg_norm) self.true_lit else sat.neg(self.true_lit);
                },
                .is_subnormal => return if (fp_mod.SoftFloat.isSubnormal(fmt, ca)) self.true_lit else sat.neg(self.true_lit),
                .is_pos => return if (!fp_mod.SoftFloat.isNaN(fmt, ca) and fp_mod.SoftFloat.signBit(fmt, ca) == 0) self.true_lit else sat.neg(self.true_lit),
                .is_neg => return if (!fp_mod.SoftFloat.isNaN(fmt, ca) and fp_mod.SoftFloat.signBit(fmt, ca) == 1) self.true_lit else sat.neg(self.true_lit),
                .ulp_le => {},
                .smt_eq, .fp_eq, .fp_lt, .fp_le => {
                    const nb = self.fp_engine.nodes.items[b];
                    if (nb.op == .const_) {
                        const cb = nb.op.const_;
                        const ok = switch (kind) {
                            .smt_eq => fp_mod.SoftFloat.smtEq(fmt, ca, cb),
                            .fp_eq => fp_mod.SoftFloat.ieeeEq(fmt, ca, cb),
                            .fp_lt => fp_mod.SoftFloat.lt(fmt, ca, cb),
                            .fp_le => fp_mod.SoftFloat.le(fmt, ca, cb),
                            else => unreachable,
                        };
                        return if (ok) self.true_lit else sat.neg(self.true_lit);
                    }
                },
            }
        }

        for (self.fp_engine.atoms.items) |at| {
            if (at.kind == kind and at.a == a and at.b == b) return at.pos_lit_raw;
        }
        const lit = try self.smt.newBoolVar();
        _ = try self.fp_engine.addAtom(lit, kind, a, b);
        return lit;
    }

    fn tryEvalFpOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!?EvalVal {
        if (std.mem.eql(u8, op, "fp")) {
            if (args.len != 3) return error.ArityMismatch;
            var vs = try self.evalTerm(args[0]);
            defer vs.deinit(self.allocator);
            var ve = try self.evalTerm(args[1]);
            defer ve.deinit(self.allocator);
            var vm = try self.evalTerm(args[2]);
            defer vm.deinit(self.allocator);
            if (vs != .bv or ve != .bv or vm != .bv or vs.bv.val.width != 1) return error.TypeMismatch;
            var comb_def = try self.combineDefLits(vs.bv.def_lit, ve.bv.def_lit);
            comb_def = try self.combineDefLits(comb_def, vm.bv.def_lit);
            const eb: u32 = ve.bv.val.width;
            const sb: u32 = @as(u32, vm.bv.val.width) + 1;
            const fmt = fp_mod.FpFormat.fromEbSb(eb, sb) orelse return error.UnsupportedTerm;
            if (vs.bv.val.isConst()) |cs| {
                if (ve.bv.val.isConst()) |ce| {
                    if (vm.bv.val.isConst()) |cm| {
                        const raw = fp_mod.SoftFloat.packRaw(fmt, @intCast(cs & 1), ce, cm);
                        return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw), .def_lit = comb_def } };
                    }
                }
            }
            const se = try bv_mod.BvBuilder.bvConcat(vs.bv.val, ve.bv.val);
            const full_bv = try bv_mod.BvBuilder.bvConcat(se, vm.bv.val);
            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkNode(fmt, .{ .bv_bits = full_bv }), .def_lit = comb_def } };
        }

        if (!std.mem.startsWith(u8, op, "fp.")) return null;

        if (std.mem.eql(u8, op, "fp.neg") or std.mem.eql(u8, op, "fp.abs")) {
            if (args.len != 1) return error.ArityMismatch;
            const fa = try self.evalFpVal(args[0]);
            const na = self.fp_engine.nodes.items[fa.node];
            if (na.op == .const_) {
                const raw = if (std.mem.eql(u8, op, "fp.neg"))
                    fp_mod.SoftFloat.neg(fa.fmt, na.op.const_)
                else
                    fp_mod.SoftFloat.abs(fa.fmt, na.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw), .def_lit = fa.def_lit } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.neg"))
                .{ .neg = fa.node }
            else
                .{ .abs = fa.node };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop), .def_lit = fa.def_lit } };
        }

        if (std.mem.eql(u8, op, "fp.sqrt") or std.mem.eql(u8, op, "fp.roundToIntegral")) {
            if (args.len != 2) return error.ArityMismatch;
            const rm_ev = try self.evalRoundingMode(args[0]);
            const rm_id = rm_ev.id;
            const fa = try self.evalFpVal(args[1]);
            const comb_def = try self.combineDefLits(rm_ev.def_lit, fa.def_lit);
            const na = self.fp_engine.nodes.items[fa.node];
            const rmn = self.fp_engine.rm_nodes.items[rm_id];
            if (rmn == .concrete and na.op == .const_) {
                const raw = if (std.mem.eql(u8, op, "fp.sqrt"))
                    fp_mod.SoftFloat.sqrtRm(rmn.concrete, fa.fmt, na.op.const_)
                else
                    fp_mod.SoftFloat.roundToIntegralRm(rmn.concrete, fa.fmt, na.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw), .def_lit = comb_def } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.sqrt"))
                .{ .sqrt = .{ .rm = rm_id, .a = fa.node } }
            else
                .{ .round_to_integral = .{ .rm = rm_id, .a = fa.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop), .def_lit = comb_def } };
        }

        if (std.mem.eql(u8, op, "fp.min") or std.mem.eql(u8, op, "fp.max")) {
            if (args.len != 2) return error.ArityMismatch;
            const fa = try self.evalFpVal(args[0]);
            const fb = try self.evalFpVal(args[1]);
            if (fa.fmt != fb.fmt) return error.TypeMismatch;
            const comb_def = try self.combineDefLits(fa.def_lit, fb.def_lit);
            const na = self.fp_engine.nodes.items[fa.node];
            const nb = self.fp_engine.nodes.items[fb.node];
            if (na.op == .const_ and nb.op == .const_) {
                const raw = if (std.mem.eql(u8, op, "fp.min"))
                    fp_mod.SoftFloat.minNum(fa.fmt, na.op.const_, nb.op.const_)
                else
                    fp_mod.SoftFloat.maxNum(fa.fmt, na.op.const_, nb.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw), .def_lit = comb_def } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.min"))
                .{ .min_num = .{ .a = fa.node, .b = fb.node } }
            else
                .{ .max_num = .{ .a = fa.node, .b = fb.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop), .def_lit = comb_def } };
        }

        if (std.mem.eql(u8, op, "fp.add") or std.mem.eql(u8, op, "fp.sub") or
            std.mem.eql(u8, op, "fp.mul") or std.mem.eql(u8, op, "fp.div"))
        {
            if (args.len != 3) return error.ArityMismatch;
            const rm_ev = try self.evalRoundingMode(args[0]);
            const rm_id = rm_ev.id;
            const fa = try self.evalFpVal(args[1]);
            const fb = try self.evalFpVal(args[2]);
            if (fa.fmt != fb.fmt) return error.TypeMismatch;
            var comb_def = try self.combineDefLits(rm_ev.def_lit, fa.def_lit);
            comb_def = try self.combineDefLits(comb_def, fb.def_lit);
            const na = self.fp_engine.nodes.items[fa.node];
            const nb = self.fp_engine.nodes.items[fb.node];
            const rmn = self.fp_engine.rm_nodes.items[rm_id];
            if (rmn == .concrete and na.op == .const_ and nb.op == .const_) {
                const crm = rmn.concrete;
                const raw = if (std.mem.eql(u8, op, "fp.add"))
                    fp_mod.SoftFloat.addRm(crm, fa.fmt, na.op.const_, nb.op.const_)
                else if (std.mem.eql(u8, op, "fp.sub"))
                    fp_mod.SoftFloat.subRm(crm, fa.fmt, na.op.const_, nb.op.const_)
                else if (std.mem.eql(u8, op, "fp.mul"))
                    fp_mod.SoftFloat.mulRm(crm, fa.fmt, na.op.const_, nb.op.const_)
                else
                    fp_mod.SoftFloat.divRm(crm, fa.fmt, na.op.const_, nb.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw), .def_lit = comb_def } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.add"))
                .{ .add = .{ .rm = rm_id, .a = fa.node, .b = fb.node } }
            else if (std.mem.eql(u8, op, "fp.sub"))
                .{ .sub = .{ .rm = rm_id, .a = fa.node, .b = fb.node } }
            else if (std.mem.eql(u8, op, "fp.mul"))
                .{ .mul = .{ .rm = rm_id, .a = fa.node, .b = fb.node } }
            else
                .{ .div = .{ .rm = rm_id, .a = fa.node, .b = fb.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop), .def_lit = comb_def } };
        }

        if (std.mem.eql(u8, op, "fp.fma")) {
            if (args.len != 4) return error.ArityMismatch;
            const rm_ev = try self.evalRoundingMode(args[0]);
            const rm_id = rm_ev.id;
            const fa = try self.evalFpVal(args[1]);
            const fb = try self.evalFpVal(args[2]);
            const fc = try self.evalFpVal(args[3]);
            if (fa.fmt != fb.fmt or fa.fmt != fc.fmt) return error.TypeMismatch;
            var comb_def = try self.combineDefLits(rm_ev.def_lit, fa.def_lit);
            comb_def = try self.combineDefLits(comb_def, fb.def_lit);
            comb_def = try self.combineDefLits(comb_def, fc.def_lit);
            const na = self.fp_engine.nodes.items[fa.node];
            const nb = self.fp_engine.nodes.items[fb.node];
            const nc = self.fp_engine.nodes.items[fc.node];
            const rmn = self.fp_engine.rm_nodes.items[rm_id];
            if (rmn == .concrete and na.op == .const_ and nb.op == .const_ and nc.op == .const_) {
                const raw = fp_mod.SoftFloat.fmaRm(rmn.concrete, fa.fmt, na.op.const_, nb.op.const_, nc.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw), .def_lit = comb_def } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = .{ .fma = .{ .rm = rm_id, .a = fa.node, .b = fb.node, .c = fc.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop), .def_lit = comb_def } };
        }

        if (std.mem.eql(u8, op, "fp.isNaN") or std.mem.eql(u8, op, "fp.isInfinite") or
            std.mem.eql(u8, op, "fp.isZero") or std.mem.eql(u8, op, "fp.isNormal") or
            std.mem.eql(u8, op, "fp.isSubnormal") or std.mem.eql(u8, op, "fp.isPositive") or
            std.mem.eql(u8, op, "fp.isNegative"))
        {
            if (args.len != 1) return error.ArityMismatch;
            const fa = try self.evalFpVal(args[0]);
            const kind: fp_mod.FpTheoryEngine.AtomKind = if (std.mem.eql(u8, op, "fp.isNaN"))
                .is_nan
            else if (std.mem.eql(u8, op, "fp.isInfinite"))
                .is_inf
            else if (std.mem.eql(u8, op, "fp.isZero"))
                .is_zero
            else if (std.mem.eql(u8, op, "fp.isNormal"))
                .is_normal
            else if (std.mem.eql(u8, op, "fp.isSubnormal"))
                .is_subnormal
            else if (std.mem.eql(u8, op, "fp.isPositive"))
                .is_pos
            else
                .is_neg;
            const raw = try self.mkFpAtomLit(kind, fa.node, 0);
            return .{ .bool_ = (try self.combineDefLits(fa.def_lit, raw)).? };
        }

        if (std.mem.eql(u8, op, "fp.eq") or std.mem.eql(u8, op, "fp.lt") or
            std.mem.eql(u8, op, "fp.leq") or std.mem.eql(u8, op, "fp.gt") or
            std.mem.eql(u8, op, "fp.geq"))
        {
            if (args.len < 2) return error.ArityMismatch;
            var prev = try self.evalFpVal(args[0]);
            var comb_def = prev.def_lit;
            var acc: ?sat.Lit = null;
            for (args[1..]) |arg| {
                const cur = try self.evalFpVal(arg);
                if (prev.fmt != cur.fmt) return error.TypeMismatch;
                comb_def = try self.combineDefLits(comb_def, cur.def_lit);
                const pair_lit = if (std.mem.eql(u8, op, "fp.eq"))
                    try self.mkFpAtomLit(.fp_eq, prev.node, cur.node)
                else if (std.mem.eql(u8, op, "fp.lt"))
                    try self.mkFpAtomLit(.fp_lt, prev.node, cur.node)
                else if (std.mem.eql(u8, op, "fp.leq"))
                    try self.mkFpAtomLit(.fp_le, prev.node, cur.node)
                else if (std.mem.eql(u8, op, "fp.gt"))
                    try self.mkFpAtomLit(.fp_lt, cur.node, prev.node)
                else
                    try self.mkFpAtomLit(.fp_le, cur.node, prev.node);
                acc = if (acc) |p| try self.smt.mkAnd(p, pair_lit) else pair_lit;
                prev = cur;
            }
            return .{ .bool_ = (try self.combineDefLits(comb_def, acc.?)).? };
        }

        if (std.mem.eql(u8, op, "fp.to_ieee_bv")) {
            if (args.len != 1) return error.ArityMismatch;
            const fa = try self.evalFpVal(args[0]);
            self.has_shared_euf_fp = true;
            var fp_b = self.smt.fpBuilder();
            const lowered = try self.fp_engine.ensureNodeLowered(&fp_b, fa.node);
            return .{ .bv = .{ .val = lowered.bits, .def_lit = fa.def_lit } };
        }

        return error.UnsupportedTerm;
    }

    fn solveFpLoop(self: *SmtLibRunner, assumptions: []const sat.Lit) SmtLibError!smt_mod.SolveResult {
        const want_proof = self.opt_produce_proofs or self.smt.enable_proof_log;
        var iter: u32 = 0;
        while (iter < 512) : (iter += 1) {
            const bres = if (self.hasNraState())
                try self.solveNraLoop(assumptions)
            else
                try self.smt.checkSatWithAssumptions(assumptions);
            if (bres == .unsat) return .unsat;
            if (bres == .unknown) return .unknown;

            var active_idxs: std.ArrayList(usize) = .empty;
            defer active_idxs.deinit(self.allocator);
            var active_signs: std.ArrayList(bool) = .empty;
            defer active_signs.deinit(self.allocator);
            var all_blasted = true;

            for (self.fp_engine.atoms.items, 0..) |at, idx| {
                const lv = self.smt.sat.litVal(at.pos_lit_raw);
                if (lv == .true_ or lv == .false_) {
                    try active_idxs.append(self.allocator, idx);
                    try active_signs.append(self.allocator, lv == .true_);
                    if (!at.blasted) all_blasted = false;
                }
            }

            if (all_blasted) {
                try self.populateFpModelFromBitBlast();
                return .sat;
            }

            const n_nodes = self.fp_engine.nodes.items.len;
            const abs_doms = try self.allocator.alloc(fp_mod.FpAbsVal, n_nodes);
            defer self.allocator.free(abs_doms);

            const want_root_proof = want_proof and assumptions.len == 0 and self.smt.sat.scope_lits.items.len == 0;
            if (self.fp_engine.enable_abs_pruning and !want_root_proof) {
                if (self.fp_engine.propagateAbstractDomains(active_idxs.items, active_signs.items, abs_doms)) {
                    self.fp_engine.stats.abs_pruned_unsat += 1;
                    if (active_idxs.items.len == 0) return .unsat;

                    var core_idxs: std.ArrayList(usize) = .empty;
                    defer core_idxs.deinit(self.allocator);
                    var core_signs: std.ArrayList(bool) = .empty;
                    defer core_signs.deinit(self.allocator);
                    try core_idxs.appendSlice(self.allocator, active_idxs.items);
                    try core_signs.appendSlice(self.allocator, active_signs.items);

                    var k: usize = core_idxs.items.len;
                    while (k > 0) {
                        k -= 1;
                        const saved_i = core_idxs.orderedRemove(k);
                        const saved_s = core_signs.orderedRemove(k);
                        if (!self.fp_engine.propagateAbstractDomains(core_idxs.items, core_signs.items, abs_doms)) {
                            try core_idxs.insert(self.allocator, k, saved_i);
                            try core_signs.insert(self.allocator, k, saved_s);
                        }
                    }

                    self.smt.sat.backtrack(0);
                    self.smt.backtrack(0);
                    const saved_scopes = self.smt.sat.scope_lits.items.len;
                    self.smt.sat.scope_lits.items.len = 0;
                    defer self.smt.sat.scope_lits.items.len = saved_scopes;

                    var block_cl: std.ArrayList(sat.Lit) = .empty;
                    defer block_cl.deinit(self.allocator);
                    for (core_idxs.items, core_signs.items) |aidx, is_pos| {
                        const plit: sat.Lit = self.fp_engine.atoms.items[aidx].pos_lit_raw;
                        try block_cl.append(self.allocator, if (is_pos) sat.neg(plit) else plit);
                    }
                    try self.smt.assertClause(block_cl.items);
                    continue;
                }
            } else {
                _ = self.fp_engine.propagateAbstractDomains(active_idxs.items, active_signs.items, abs_doms);
            }

            if (self.fp_engine.enable_softfloat_search and !self.has_shared_euf_fp and !self.fp_engine.hasExternalBvNodes() and
                !self.hasNraState() and self.smt.bv_prop_atoms.items.len == 0 and
                self.soft_clauses.items.len == 0 and self.objectives.items.len == 0)
            {
                const node_vals = try self.allocator.alloc(u64, n_nodes);
                errdefer self.allocator.free(node_vals);
                const rm_vals = try self.allocator.alloc(fp_mod.RoundingMode, self.fp_engine.rm_var_count);
                errdefer self.allocator.free(rm_vals);

                if (try self.fp_engine.tryFindSoftFloatWitness(active_idxs.items, active_signs.items, abs_doms, node_vals, rm_vals)) {
                    self.fp_engine.stats.softfloat_witness_sat += 1;
                    if (self.last_fp_node_vals) |old_nv| self.allocator.free(old_nv);
                    if (self.last_fp_rm_vals) |old_rv| self.allocator.free(old_rv);
                    self.last_fp_node_vals = node_vals;
                    self.last_fp_rm_vals = rm_vals;
                    self.last_fp_from_softfloat = true;
                    return .sat;
                }
                self.allocator.free(node_vals);
                self.allocator.free(rm_vals);
            }

            self.fp_engine.stats.bitblast_fallbacks += 1;
            self.smt.sat.backtrack(0);
            self.smt.backtrack(0);
            const saved_scopes = self.smt.sat.scope_lits.items.len;
            self.smt.sat.scope_lits.items.len = 0;
            defer self.smt.sat.scope_lits.items.len = saved_scopes;

            var fp_b = self.smt.fpBuilder();
            for (0..self.fp_engine.rm_nodes.items.len) |rm_idx| {
                _ = try self.ensureRmLoweredBounded(&fp_b, @intCast(rm_idx));
            }
            for (active_idxs.items) |aidx| {
                if (self.fp_engine.atoms.items[aidx].blasted) continue;
                const aig_lit = try self.fp_engine.lowerAtomToAig(&fp_b, aidx);
                const sat_lit = try self.smt.blastBvPred(aig_lit);
                const plit: sat.Lit = self.fp_engine.atoms.items[aidx].pos_lit_raw;
                try self.smt.assertClause(&.{ sat.neg(plit), sat_lit });
                try self.smt.assertClause(&.{ plit, sat.neg(sat_lit) });
                self.fp_engine.atoms.items[aidx].blasted = true;
            }
        }
        return .unknown;
    }

    fn populateFpModelFromBitBlast(self: *SmtLibRunner) Allocator.Error!void {
        const n_nodes = self.fp_engine.nodes.items.len;
        const node_vals = try self.allocator.alloc(u64, n_nodes);
        errdefer self.allocator.free(node_vals);
        const rm_vals = try self.allocator.alloc(fp_mod.RoundingMode, self.fp_engine.rm_var_count);
        errdefer self.allocator.free(rm_vals);
        @memset(rm_vals, .rne);

        for (self.fp_engine.rm_nodes.items) |rn| {
            if (rn == .symbolic_var) {
                if (rn.symbolic_var.cached_bv) |cb| {
                    const code = self.smt.getBvValue(cb);
                    rm_vals[rn.symbolic_var.var_idx] = if (code <= 4) @enumFromInt(@as(u8, @intCast(code))) else .rne;
                }
            }
        }

        const var_vals = try self.allocator.alloc(u64, self.fp_engine.var_nodes.items.len);
        defer self.allocator.free(var_vals);
        for (self.fp_engine.var_nodes.items, 0..) |vnid, vi| {
            const nd = self.fp_engine.nodes.items[vnid];
            var_vals[vi] = if (nd.cached_fp) |cf| self.smt.getFpValue(cf) else nd.fmt.info().pos_zero;
        }

        for (self.fp_engine.nodes.items, 0..) |nd, idx| {
            if (nd.cached_fp) |cf| {
                node_vals[idx] = self.smt.getFpValue(cf);
            } else {
                node_vals[idx] = switch (nd.op) {
                    .const_ => |raw| raw,
                    .var_ => |vi| var_vals[vi],
                    .neg => |a| fp_mod.SoftFloat.neg(nd.fmt, node_vals[a]),
                    .abs => |a| fp_mod.SoftFloat.abs(nd.fmt, node_vals[a]),
                    .add => |p| fp_mod.SoftFloat.addRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a], node_vals[p.b]),
                    .sub => |p| fp_mod.SoftFloat.subRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a], node_vals[p.b]),
                    .mul => |p| fp_mod.SoftFloat.mulRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a], node_vals[p.b]),
                    .div => |p| fp_mod.SoftFloat.divRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a], node_vals[p.b]),
                    .fma => |p| fp_mod.SoftFloat.fmaRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a], node_vals[p.b], node_vals[p.c]),
                    .sqrt => |p| fp_mod.SoftFloat.sqrtRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a]),
                    .round_to_integral => |p| fp_mod.SoftFloat.roundToIntegralRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), nd.fmt, node_vals[p.a]),
                    .min_num => |p| fp_mod.SoftFloat.minNum(nd.fmt, node_vals[p.a], node_vals[p.b]),
                    .max_num => |p| fp_mod.SoftFloat.maxNum(nd.fmt, node_vals[p.a], node_vals[p.b]),
                    .cast => |p| fp_mod.SoftFloat.castRm(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), self.fp_engine.nodes.items[p.src].fmt, node_vals[p.src], nd.fmt),
                    .cast_satfinite => |p| fp_mod.SoftFloat.castRmPolicy(resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals), self.fp_engine.nodes.items[p.src].fmt, node_vals[p.src], nd.fmt, .satfinite),
                    .bv_bits => |b| self.smt.getBvValue(b),
                    .bv_conv => |p| blk: {
                        const c = self.smt.getBvValue(p.src_bv);
                        const rm = resolveRmFromSlice(&self.fp_engine, p.rm, rm_vals);
                        const pol: fp_mod.OverflowPolicy = if (p.satfinite) .satfinite else .ieee_or_nan;
                        if (!p.is_signed) break :blk fp_mod.SoftFloat.fromUnsignedIntRmPolicy(rm, nd.fmt, c, pol);
                        const w = p.src_bv.width;
                        const sh: u7 = @intCast(128 - @as(u16, w));
                        const sv: i128 = @as(i128, @bitCast(@as(u128, c) << sh)) >> sh;
                        break :blk fp_mod.SoftFloat.fromSignedIntRmPolicy(rm, nd.fmt, sv, pol);
                    },
                };
            }
        }
        if (self.last_fp_node_vals) |old_nv| self.allocator.free(old_nv);
        if (self.last_fp_rm_vals) |old_rv| self.allocator.free(old_rv);
        self.last_fp_node_vals = node_vals;
        self.last_fp_rm_vals = rm_vals;
        self.last_fp_from_softfloat = false;
    }

    fn resolveRmFromSlice(eng: *const fp_mod.FpTheoryEngine, rm_id: fp_mod.FpRmId, rm_vals: []const fp_mod.RoundingMode) fp_mod.RoundingMode {
        return switch (eng.rm_nodes.items[rm_id]) {
            .concrete => |c| c,
            .symbolic_var => |sv| if (sv.var_idx < rm_vals.len) rm_vals[sv.var_idx] else .rne,
        };
    }

    fn getRmModelVal(self: *const SmtLibRunner, rm_id: fp_mod.FpRmId) fp_mod.RoundingMode {
        return switch (self.fp_engine.rm_nodes.items[rm_id]) {
            .concrete => |c| c,
            .symbolic_var => |sv| blk: {
                if (self.last_fp_rm_vals) |rv| {
                    if (sv.var_idx < rv.len) break :blk rv[sv.var_idx];
                }
                if (sv.cached_bv) |cb| {
                    const code = self.smt.getBvValue(cb);
                    if (code <= 4) break :blk @enumFromInt(@as(u8, @intCast(code)));
                }
                break :blk .rne;
            },
        };
    }

    fn getFpNodeModelBits(self: *const SmtLibRunner, nid: fp_mod.FpNodeId) u64 {
        if (self.last_fp_node_vals) |nv| {
            if (nid < nv.len) return nv[nid];
        }
        const nd = self.fp_engine.nodes.items[nid];
        if (nd.cached_fp) |cf| return self.smt.getFpValue(cf);
        return switch (nd.op) {
            .const_ => |raw| raw,
            .var_ => nd.fmt.info().pos_zero,
            .neg => |a| fp_mod.SoftFloat.neg(nd.fmt, self.getFpNodeModelBits(a)),
            .abs => |a| fp_mod.SoftFloat.abs(nd.fmt, self.getFpNodeModelBits(a)),
            .add => |p| fp_mod.SoftFloat.addRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b)),
            .sub => |p| fp_mod.SoftFloat.subRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b)),
            .mul => |p| fp_mod.SoftFloat.mulRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b)),
            .div => |p| fp_mod.SoftFloat.divRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b)),
            .fma => |p| fp_mod.SoftFloat.fmaRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b), self.getFpNodeModelBits(p.c)),
            .sqrt => |p| fp_mod.SoftFloat.sqrtRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a)),
            .round_to_integral => |p| fp_mod.SoftFloat.roundToIntegralRm(self.getRmModelVal(p.rm), nd.fmt, self.getFpNodeModelBits(p.a)),
            .min_num => |p| fp_mod.SoftFloat.minNum(nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b)),
            .max_num => |p| fp_mod.SoftFloat.maxNum(nd.fmt, self.getFpNodeModelBits(p.a), self.getFpNodeModelBits(p.b)),
            .cast => |p| fp_mod.SoftFloat.castRm(self.getRmModelVal(p.rm), self.fp_engine.nodes.items[p.src].fmt, self.getFpNodeModelBits(p.src), nd.fmt),
            .cast_satfinite => |p| fp_mod.SoftFloat.castRmPolicy(self.getRmModelVal(p.rm), self.fp_engine.nodes.items[p.src].fmt, self.getFpNodeModelBits(p.src), nd.fmt, .satfinite),
            .bv_bits => |b| self.smt.getBvValue(b),
            .bv_conv => |p| blk: {
                const c = self.smt.getBvValue(p.src_bv);
                const rm = self.getRmModelVal(p.rm);
                const pol: fp_mod.OverflowPolicy = if (p.satfinite) .satfinite else .ieee_or_nan;
                if (!p.is_signed) break :blk fp_mod.SoftFloat.fromUnsignedIntRmPolicy(rm, nd.fmt, c, pol);
                const w = p.src_bv.width;
                const sh: u7 = @intCast(128 - @as(u16, w));
                const sv: i128 = @as(i128, @bitCast(@as(u128, c) << sh)) >> sh;
                break :blk fp_mod.SoftFloat.fromSignedIntRmPolicy(rm, nd.fmt, sv, pol);
            },
        };
    }

    /// Evaluates two floating-point SMT-LIB2 expressions `lhs_src` and `rhs_src` under all assertions
    /// currently active in `self` (preserving incremental `push`/`pop` state) and checks whether
    /// `ulpDistance(lhs, rhs) <= max_ulps` holds for ALL models!
    /// Returns `true` if proved (`UNSAT` of violation, setting `out_worst_ulp.* = 0`), or `false` if a
    /// counterexample exists (`SAT` witness stored in `self`, setting `out_worst_ulp.* = ulp_dist`).
    pub fn checkMixedUlp(
        self: *SmtLibRunner,
        lhs_src: []const u8,
        rhs_src: []const u8,
        max_ulps: u64,
        out_worst_ulp: ?*u64,
    ) SmtLibError!bool {
        var pl: Parser = .{ .src = lhs_src };
        var sexpr_l = (try pl.parseNext(self.allocator)) orelse return error.ParseError;
        defer sexpr_l.deinit(self.allocator);
        pl.skipWs();
        if (pl.pos != pl.src.len) return error.ParseError;

        var pr: Parser = .{ .src = rhs_src };
        var sexpr_r = (try pr.parseNext(self.allocator)) orelse return error.ParseError;
        defer sexpr_r.deinit(self.allocator);
        pr.skipWs();
        if (pr.pos != pr.src.len) return error.ParseError;

        try self.flushRetiredAssumptionGuards();
        self.smt.backtrackToRoot();
        const fp_nodes_mark = self.fp_engine.nodes.items.len;
        const rm_nodes_mark = self.fp_engine.rm_nodes.items.len;
        const fp_atoms_mark = self.fp_engine.atoms.items.len;
        var vl = try self.evalTerm(sexpr_l);
        defer vl.deinit(self.allocator);
        var vr = try self.evalTerm(sexpr_r);
        defer vr.deinit(self.allocator);
        if (vl.defLit() != null or vr.defLit() != null) return error.UnsupportedTerm;

        if (vl != .fp or vr != .fp or vl.fp.fmt != vr.fp.fmt) return error.TypeMismatch;
        const fmt = vl.fp.fmt;
        const nl = vl.fp.node;
        const nr = vr.fp.node;

        // Tier-1 fast check (`FpAbsVal` + structural mixed-precision exact-product / roundtrip theorem)
        // when proof emission is not requested:
        if (self.fp_engine.enable_abs_pruning) {
            // Collect currently-active unit FP atoms at root/scope:
            var active_idxs: std.ArrayList(usize) = .empty;
            defer active_idxs.deinit(self.allocator);
            var active_signs: std.ArrayList(bool) = .empty;
            defer active_signs.deinit(self.allocator);

            self.smt.backtrackToRoot();
            defer self.smt.backtrackToRoot();
            if (self.smt.sat.scope_lits.items.len > 0) {
                try self.smt.sat.trail_lim.append(self.allocator, @intCast(self.smt.sat.trail.items.len));
                for (self.smt.sat.scope_lits.items) |act_lit| {
                    const av = self.smt.sat.litVal(act_lit);
                    if (av == .false_) {
                        self.last_result = .unsat;
                        if (out_worst_ulp) |ow| ow.* = 0;
                        return true;
                    }
                    if (av == .unassigned) try self.smt.sat.enqueue(act_lit, sat.invalid_clause);
                }
                if ((try self.smt.sat.propagate()) != null) {
                    self.last_result = .unsat;
                    if (out_worst_ulp) |ow| ow.* = 0;
                    return true;
                }
            }
            for (self.fp_engine.atoms.items, 0..) |at, idx| {
                const lv = self.smt.sat.litVal(at.pos_lit_raw);
                if (lv != .unassigned) {
                    try active_idxs.append(self.allocator, idx);
                    try active_signs.append(self.allocator, lv == .true_);
                }
            }

            const n_nodes = self.fp_engine.nodes.items.len;
            const doms = try self.allocator.alloc(fp_mod.FpAbsVal, n_nodes);
            defer self.allocator.free(doms);
            if (self.fp_engine.propagateAbstractDomains(active_idxs.items, active_signs.items, doms)) {
                self.last_result = .unsat;
                if (out_worst_ulp) |ow| ow.* = 0;
                return true;
            }
            if (fp_mixed_mod.canProveEngineNodesZeroUlp(&self.fp_engine, doms, nl, nr)) {
                if (self.fp_engine.atoms.items.len == fp_atoms_mark) {
                    self.fp_engine.nodes.shrinkRetainingCapacity(fp_nodes_mark);
                    self.fp_engine.rm_nodes.shrinkRetainingCapacity(rm_nodes_mark);
                }
                self.fp_engine.stats.abs_pruned_unsat += 1;
                self.last_result = .unsat;
                if (out_worst_ulp) |ow| ow.* = 0;
                return true;
            }
        }

        // Tier 2 (`SoftFloat`) + Tier 3 (`FpBuilder` bit-blasting) via incremental assumption `~(ulp_le nl nr max_ulps)`:
        var ulp_lit: ?sat.Lit = null;
        for (self.fp_engine.atoms.items) |at| {
            if (at.kind == .ulp_le and at.a == nl and at.b == nr and at.imm_ulps == max_ulps) {
                ulp_lit = at.pos_lit_raw;
                break;
            }
        }
        if (ulp_lit == null) {
            const fresh = try self.smt.newBoolVar();
            _ = try self.fp_engine.addUlpAtom(fresh, nl, nr, max_ulps);
            ulp_lit = fresh;
        }
        const violate_lit = sat.neg(ulp_lit.?);
        const assumps = [_]sat.Lit{violate_lit};
        const res = try self.runCheckSatOrOptimize(&assumps);
        switch (res) {
            .unsat => {
                if (out_worst_ulp) |ow| ow.* = 0;
                return true;
            },
            .sat => {
                if (out_worst_ulp) |ow| {
                    const bl = self.getFpNodeModelBits(nl);
                    const br = self.getFpNodeModelBits(nr);
                    ow.* = fp_mod.SoftFloat.ulpDistance(fmt, bl, br);
                }
                return false;
            },
            .unknown => return error.UnsupportedTerm,
        }
    }

    fn writeFpBitLiteral(writer: anytype, fmt: fp_mod.FpFormat, raw: u64) Allocator.Error!void {
        const fi = fmt.info();
        if (fp_mod.SoftFloat.isNaN(fmt, raw)) {
            try writer.print("(_ NaN {d} {d})", .{ fi.exp_bits, fi.sig_bits });
            return;
        }
        const s = fp_mod.SoftFloat.signBit(fmt, raw);
        const e = fp_mod.SoftFloat.rawExp(fmt, raw);
        const f = fp_mod.SoftFloat.rawFrac(fmt, raw);
        try writer.print("(fp #b{d} #b", .{s});
        var eb_i: usize = fi.exp_bits;
        while (eb_i > 0) {
            eb_i -= 1;
            const b: u1 = @intCast((e >> @intCast(eb_i)) & 1);
            try writer.print("{d}", .{b});
        }
        try writer.writeAll(" #b");
        var fb_i: usize = fi.frac_bits;
        while (fb_i > 0) {
            fb_i -= 1;
            const b: u1 = @intCast((f >> @intCast(fb_i)) & 1);
            try writer.print("{d}", .{b});
        }
        try writer.writeAll(")");
    }

    // =========================================================================
    // Phase 16 (`v1.6.0`): `HORN` (`ChcSolver`), `QF_NRA_TRANS` (`TransSolver`),
    // and Zero-Copy Batch Guard Checking (`checkBatchGuards`)
    // =========================================================================

    fn appendChcCommand(self: *SmtLibRunner, cmd: SExpr) Allocator.Error!void {
        var lw = ListWriter{ .allocator = self.allocator, .list = &self.chc_script_buf };
        try writeSExpr(&lw, cmd);
        try lw.writeAll("\n");
    }

    fn runHornSolve(self: *SmtLibRunner, query_cmd: ?SExpr) SmtLibError!smt_mod.SolveResult {
        self.last_solve_kind = .horn_chc;
        if (self.last_chc_model_str) |old_m| {
            if (old_m.len > 0) self.allocator.free(old_m);
            self.last_chc_model_str = null;
        }

        var full_buf: std.ArrayList(u8) = .empty;
        defer full_buf.deinit(self.allocator);
        try full_buf.appendSlice(self.allocator, self.chc_script_buf.items);
        if (query_cmd) |qcmd| {
            var lw = ListWriter{ .allocator = self.allocator, .list = &full_buf };
            try writeSExpr(&lw, qcmd);
            try lw.writeAll("\n");
        } else {
            try full_buf.appendSlice(self.allocator, "(check-sat)\n");
        }

        var chc_res: chc_mod.ChcResult = if (self.portfolio_threads > 1) blk: {
            const p_out = chc_mod.PortfolioChc.solveSmtLib(self.allocator, full_buf.items, 32, self.portfolio_threads) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.UnsupportedChcConstruct => return error.UnsupportedTerm,
                error.TypeMismatch => return error.TypeMismatch,
                error.ArityMismatch => return error.ArityMismatch,
                error.UnknownRelation, error.UnknownVariable => return error.UnknownSymbol,
                else => return error.ParseError,
            };
            break :blk p_out.result;
        } else chc_mod.ChcSolver.solveSmtLib(self.allocator, full_buf.items, 32) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.UnsupportedChcConstruct => return error.UnsupportedTerm,
            error.TypeMismatch => return error.TypeMismatch,
            error.ArityMismatch => return error.ArityMismatch,
            error.UnknownRelation, error.UnknownVariable => return error.UnknownSymbol,
            else => return error.ParseError,
        };
        defer chc_res.deinit();

        const is_query_cmd = (query_cmd != null);
        switch (chc_res) {
            .safe => |*inv| {
                if (!inv.proof_checked) return .unknown;
                self.last_chc_model_str = try inv.formatSmtLibModel(self.allocator);
                // In SMT-LIB2 `(check-sat)` on `HORN`: `sat` = safe (inductive invariant exists);
                // in Z3 `(query Bad)`: `unsat` = query is unreachable (safe)!
                return if (is_query_cmd) .unsat else .sat;
            },
            .unsafe => return if (is_query_cmd) .sat else .unsat,
            .unknown => return .unknown,
        }
    }

    fn evalNraModelVar(self: *const SmtLibRunner, nm: []const f64, vid: u32) f64 {
        if (vid < nm.len) return nm[vid];
        for (self.trans_defs.items) |td| {
            if (td.out_var == vid) {
                var arg_v = td.arg_const;
                for (td.arg_terms) |t| arg_v += t.coeff * self.evalNraModelVar(nm, t.var_id);
                const a_iv = trans_mod.RealInterval.exact(arg_v);
                const r_iv = switch (td.op) {
                    .neg => trans_mod.RealInterval.neg(a_iv),
                    .abs => trans_mod.RealInterval.abs(a_iv),
                    .sqrt => trans_mod.RealInterval.sqrt(a_iv),
                    .exp => trans_mod.RealInterval.exp(a_iv),
                    .log => trans_mod.RealInterval.log(a_iv),
                    .tanh => trans_mod.RealInterval.tanh(a_iv),
                    .sigmoid => trans_mod.RealInterval.sigmoid(a_iv),
                    .silu => trans_mod.RealInterval.silu(a_iv),
                    .rsqrt => trans_mod.RealInterval.rsqrt(a_iv),
                    .sin => trans_mod.RealInterval.sin(a_iv),
                    .cos => trans_mod.RealInterval.cos(a_iv),
                };
                return if (r_iv.empty) 0.0 else r_iv.midpoint();
            }
        }
        for (self.div_defs.items) |dd| {
            if (dd.out_var == vid) {
                var num_v = dd.num_const;
                for (dd.num_terms) |t| num_v += t.coeff * self.evalNraModelVar(nm, t.var_id);
                var den_v = dd.den_const;
                for (dd.den_terms) |t| den_v += t.coeff * self.evalNraModelVar(nm, t.var_id);
                return if (@abs(den_v) > 0.0) num_v / den_v else 0.0;
            }
        }
        for (self.nra_solver.prods.items) |pr| {
            if (pr.prod == vid) {
                return self.evalNraModelVar(nm, pr.lhs) * self.evalNraModelVar(nm, pr.rhs);
            }
        }
        // Resolve `realToVar` affine definitions (`1.0 * vid + sum_{k >= 1} c_k * v_k == rhs`) created during `(get-value ...)`!
        var iq_i: usize = 0;
        while (iq_i + 1 < self.nra_solver.ineqs.items.len) : (iq_i += 1) {
            const iq1 = self.nra_solver.ineqs.items[iq_i];
            const iq2 = self.nra_solver.ineqs.items[iq_i + 1];
            if (iq1.terms.len >= 1 and iq1.terms.len == iq2.terms.len and
                iq1.terms[0].var_id == vid and
                @abs(iq1.rhs + iq2.rhs) <= 1e-12 and
                @abs(iq1.terms[0].coeff - 1.0) <= 1e-12)
            {
                var valid_dag = true;
                for (iq1.terms, iq2.terms) |t1, t2| {
                    if (t1.var_id != t2.var_id or @abs(t1.coeff + t2.coeff) > 1e-12) {
                        valid_dag = false;
                        break;
                    }
                }
                for (iq1.terms[1..]) |t| {
                    if (t.var_id >= vid) {
                        valid_dag = false;
                        break;
                    }
                }
                if (valid_dag) {
                    var sum: f64 = iq1.rhs;
                    for (iq1.terms[1..]) |t| {
                        sum -= t.coeff * self.evalNraModelVar(nm, t.var_id);
                    }
                    return sum;
                }
            }
        }
        return 0.0;
    }

    fn ratLinearFormsEql(
        t1: []const rat_simplex.Term,
        c1: *const rat_simplex.BigRat,
        t2: []const rat_simplex.Term,
        c2: *const rat_simplex.BigRat,
    ) bool {
        if (!rat_simplex.BigRat.eql(c1, c2)) return false;
        if (t1.len != t2.len) return false;
        for (t1) |*a| {
            var matched = false;
            for (t2) |*b| {
                if (a.var_id == b.var_id and rat_simplex.BigRat.eql(&a.coeff, &b.coeff)) {
                    matched = true;
                    break;
                }
            }
            if (!matched) return false;
        }
        return true;
    }

    fn f64LinearFormsEql(
        t1: []const nia_mod.NraSolver.Term,
        c1: f64,
        t2: []const nia_mod.NraSolver.Term,
        c2: f64,
    ) bool {
        if (c1 != c2) return false;
        if (t1.len != t2.len) return false;
        for (t1) |a| {
            var matched = false;
            for (t2) |b| {
                if (a.var_id == b.var_id and a.coeff == b.coeff) {
                    matched = true;
                    break;
                }
            }
            if (!matched) return false;
        }
        return true;
    }

    fn mkTransUnaryReal(self: *SmtLibRunner, op: trans_mod.UnaryOp, arg: *const LinearReal) SmtLibError!LinearReal {
        // Hash-cons identical `(op, arg)` definitions within active scopes (functional congruence `f(a) == f(a)`!):
        var existing_rv: ?u32 = null;
        for (self.trans_defs.items) |*td| {
            if (td.op != op) continue;
            if (arg.has_exact_rat and td.has_exact_rat) {
                if (ratLinearFormsEql(arg.rat_terms.items, &arg.rat_const, td.arg_rat_terms, &td.arg_rat_const)) {
                    existing_rv = td.out_var;
                    break;
                }
            } else if (!arg.has_exact_rat and !td.has_exact_rat) {
                if (f64LinearFormsEql(arg.terms.items, arg.constant, td.arg_terms, td.arg_const)) {
                    existing_rv = td.out_var;
                    break;
                }
            }
        }

        const rv: u32 = if (existing_rv) |erv| erv else blk_new: {
            // Ensure every referenced variable in `arg` has `< rv` topological index (already true since `rv` is appended last).
            const new_rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
            const terms_copy: []nia_mod.NraSolver.Term = if (arg.terms.items.len > 0)
                try self.allocator.dupe(nia_mod.NraSolver.Term, arg.terms.items)
            else
                &.{};
            var terms_owned = true;
            errdefer if (terms_owned and terms_copy.len > 0) self.allocator.free(terms_copy);
            var rt_copy: []rat_simplex.Term = &.{};
            var rt_built: usize = 0;
            errdefer if (terms_owned) {
                for (rt_copy[0..rt_built]) |*t| t.deinit();
                if (rt_copy.len > 0) self.allocator.free(rt_copy);
            };
            var rc_copy = rat_simplex.BigRat.zero;
            errdefer if (terms_owned) rc_copy.deinit();
            if (arg.has_exact_rat) {
                if (arg.rat_terms.items.len > 0) {
                    rt_copy = try self.allocator.alloc(rat_simplex.Term, arg.rat_terms.items.len);
                    for (arg.rat_terms.items, 0..) |*t, i| {
                        rt_copy[i] = try t.clone(self.allocator);
                        rt_built = i + 1;
                    }
                }
                rc_copy = try arg.rat_const.clone(self.allocator);
            }
            try self.trans_defs.append(self.allocator, .{
                .out_var = new_rv,
                .op = op,
                .arg_terms = terms_copy,
                .arg_const = arg.constant,
                .arg_rat_terms = rt_copy,
                .arg_rat_const = rc_copy,
                .has_exact_rat = arg.has_exact_rat,
            });
            terms_owned = false;
            break :blk_new new_rv;
        };
        var out_def = arg.def_lit;
        const false_lit = sat.neg(self.true_lit);
        if (out_def != false_lit and (op == .log or op == .rsqrt or op == .sqrt)) {
            const need_strict = (op == .log or op == .rsqrt);
            const dom_lit: sat.Lit = if (arg.isConstRat()) |ar| blk: {
                const ok = if (need_strict) ar.isPos() else !ar.isNeg();
                break :blk if (ok) self.true_lit else false_lit;
            } else if (arg.isConst()) |ac| blk: {
                const ok = if (need_strict) (ac > 0.0) else (ac >= 0.0);
                break :blk if (ok) self.true_lit else false_lit;
            } else blk: {
                const bg_mark = self.nra_branch_guards.items.len;
                defer self.nra_branch_guards.shrinkRetainingCapacity(bg_mark);
                if (arg.def_lit) |adl| try self.pushUniqueBranchGuard(adl);
                var zero_lr: LinearReal = .{};
                break :blk try self.mkRawRealCmp(if (need_strict) ">" else ">=", arg, &zero_lr);
            };
            out_def = try self.combineDefLits(out_def, dom_lit);
        }
        var out: LinearReal = .{ .def_lit = out_def };
        errdefer out.deinit(self.allocator);
        try out.appendUnitVar(self.allocator, rv);
        return out;
    }

    fn addTransRelCmp(
        ts: *trans_mod.TransSolver,
        lhs: trans_mod.TransNodeId,
        op_kind: enum { le, lt, ge, gt, eq, ne },
        rhs: trans_mod.TransNodeId,
    ) Allocator.Error!void {
        switch (op_kind) {
            .le => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .le),
            .lt => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .lt),
            .ge => try ts.addUnitAtom(try ts.mkBinary(.sub, rhs, lhs), .le),
            .gt => try ts.addUnitAtom(try ts.mkBinary(.sub, rhs, lhs), .lt),
            .eq => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .eq),
            .ne => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .ne),
        }
    }

    fn buildTransRatLinearNode(
        allocator: Allocator,
        ts: *trans_mod.TransSolver,
        var_nodes: []const trans_mod.TransNodeId,
        terms: []const rat_simplex.Term,
        constant: *const rat_simplex.BigRat,
    ) Allocator.Error!trans_mod.TransNodeId {
        var acc: ?trans_mod.TransNodeId = null;
        for (terms) |*t| {
            if (!t.coeff.isPos()) continue;
            const vn = var_nodes[t.var_id];
            const term_node = if (t.coeff.isOne())
                vn
            else blk: {
                const civ = try t.coeff.toRealInterval(allocator);
                break :blk try ts.mkBinary(.mul, try ts.mkConstInterval(civ), vn);
            };
            acc = if (acc) |prev| try ts.mkBinary(.add, prev, term_node) else term_node;
        }
        for (terms) |*t| {
            if (!t.coeff.isNeg()) continue;
            const vn = var_nodes[t.var_id];
            var abs_c = try t.coeff.abs(allocator);
            defer abs_c.deinit();
            const pos_mag = if (abs_c.isOne())
                vn
            else blk: {
                const civ = try abs_c.toRealInterval(allocator);
                break :blk try ts.mkBinary(.mul, try ts.mkConstInterval(civ), vn);
            };
            acc = if (acc) |prev| try ts.mkBinary(.sub, prev, pos_mag) else try ts.mkUnary(.neg, pos_mag);
        }
        if (acc) |prev| {
            if (!constant.isZero()) {
                const civ = try constant.toRealInterval(allocator);
                const cn = try ts.mkConstInterval(civ);
                return ts.mkBinary(.add, prev, cn);
            }
            return prev;
        }
        const civ = try constant.toRealInterval(allocator);
        return ts.mkConstInterval(civ);
    }

    fn buildTransLinearNode(
        ts: *trans_mod.TransSolver,
        var_nodes: []const trans_mod.TransNodeId,
        terms: []const nia_mod.NraSolver.Term,
        constant: f64,
    ) Allocator.Error!trans_mod.TransNodeId {
        // Place positive terms first so `u - v` lowers directly to `.sub(u, v)` for MVT tightening!
        var acc: ?trans_mod.TransNodeId = null;
        for (terms) |t| {
            if (t.coeff <= 0.0) continue;
            const vn = var_nodes[t.var_id];
            const term_node = if (t.coeff == 1.0) vn else try ts.mkBinary(.mul, try ts.mkConst(t.coeff), vn);
            acc = if (acc) |prev| try ts.mkBinary(.add, prev, term_node) else term_node;
        }
        for (terms) |t| {
            if (t.coeff >= 0.0) continue;
            const vn = var_nodes[t.var_id];
            const pos_mag = if (t.coeff == -1.0) vn else try ts.mkBinary(.mul, try ts.mkConst(-t.coeff), vn);
            acc = if (acc) |prev| try ts.mkBinary(.sub, prev, pos_mag) else try ts.mkUnary(.neg, pos_mag);
        }
        if (acc) |prev| {
            if (constant != 0.0) {
                const cn = try ts.mkConst(constant);
                return ts.mkBinary(.add, prev, cn);
            }
            return prev;
        }
        return ts.mkConst(constant);
    }

    fn solveNraViaTrans(
        self: *SmtLibRunner,
        active_indices: []const usize,
        active_signs: []const bool,
    ) Allocator.Error!nia_mod.NraSolver.Result {
        const n = self.nra_solver.vars.items.len;
        if (n == 0) return .unknown;

        var ts = trans_mod.TransSolver.init(self.allocator);
        defer ts.deinit();

        // Classify each `nra_solver` variable `0 .. n - 1`:
        const trans_idx = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(trans_idx);
        @memset(trans_idx, null);
        for (self.trans_defs.items, 0..) |td, i| {
            if (td.out_var < n) trans_idx[td.out_var] = i;
        }

        const div_idx = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(div_idx);
        @memset(div_idx, null);
        const skip_prod = try self.allocator.alloc(bool, n);
        defer self.allocator.free(skip_prod);
        @memset(skip_prod, false);
        const consumed_iq = try self.allocator.alloc(bool, self.nra_solver.ineqs.items.len);
        defer self.allocator.free(consumed_iq);
        @memset(consumed_iq, false);

        for (self.div_defs.items, 0..) |dd, i| {
            if (dd.out_var < n) div_idx[dd.out_var] = i;
            if (dd.prod_var < n) skip_prod[dd.prod_var] = true;
            if (dd.eq_iq_idx != std.math.maxInt(usize) and dd.eq_iq_idx + 1 < consumed_iq.len) {
                consumed_iq[dd.eq_iq_idx] = true;
                consumed_iq[dd.eq_iq_idx + 1] = true;
            }
        }

        const prod_map = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(prod_map);
        @memset(prod_map, null);
        for (self.nra_solver.prods.items, 0..) |pr, i| {
            if (pr.prod < n and !skip_prod[pr.prod]) prod_map[pr.prod] = i;
        }

        const aff_iq_idx = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(aff_iq_idx);
        @memset(aff_iq_idx, null);
        var iq_i: usize = 0;
        while (iq_i + 1 < self.nra_solver.ineqs.items.len) : (iq_i += 1) {
            if (consumed_iq[iq_i] or consumed_iq[iq_i + 1]) continue;
            const iq1 = self.nra_solver.ineqs.items[iq_i];
            const iq2 = self.nra_solver.ineqs.items[iq_i + 1];
            if (iq1.terms.len >= 1 and iq1.terms.len == iq2.terms.len and
                iq1.rhs == -iq2.rhs and iq1.terms[0].coeff == 1.0)
            {
                const def_v = iq1.terms[0].var_id;
                if (def_v < n and trans_idx[def_v] == null and div_idx[def_v] == null and
                    prod_map[def_v] == null and aff_iq_idx[def_v] == null)
                {
                    var valid_dag = true;
                    for (iq1.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or t1.coeff != -t2.coeff) {
                            valid_dag = false;
                            break;
                        }
                    }
                    for (iq1.terms[1..]) |t| if (t.var_id >= def_v) {
                        valid_dag = false;
                        break;
                    };
                    if (valid_dag) {
                        aff_iq_idx[def_v] = iq_i;
                        consumed_iq[iq_i] = true;
                        consumed_iq[iq_i + 1] = true;
                        iq_i += 1;
                    }
                }
            }
        }

        // Detect exact acyclic unit-coefficient active equalities (`±1.0 * v + rest == rhs`, 0 rounding error!)
        // so coupled polynomial systems (e.g. 8D kinematics) eliminate redundant variables cleanly:
        const ActiveSubst = struct { atom_idx: usize, sign: f64 };
        const active_subst = try self.allocator.alloc(?ActiveSubst, n);
        defer self.allocator.free(active_subst);
        @memset(active_subst, null);
        const skip_atom = try self.allocator.alloc(bool, active_indices.len);
        defer if (skip_atom.len > 0) self.allocator.free(skip_atom);
        @memset(skip_atom, false);

        const ReachCtx = struct {
            runner: *const SmtLibRunner,
            trans_idx: []const ?usize,
            div_idx: []const ?usize,
            prod_map: []const ?usize,
            aff_iq_idx: []const ?usize,
            active_subst: []const ?ActiveSubst,
            seen: []bool,

            fn reaches(ctx: *@This(), v: usize, target: usize) bool {
                if (v == target) return true;
                if (v >= ctx.seen.len or ctx.seen[v]) return false;
                ctx.seen[v] = true;
                if (ctx.trans_idx[v]) |ti| {
                    const td = ctx.runner.trans_defs.items[ti];
                    if (td.has_exact_rat) {
                        for (td.arg_rat_terms) |*t| if (!t.coeff.isZero() and ctx.reaches(t.var_id, target)) return true;
                    } else {
                        for (td.arg_terms) |t| if (t.coeff != 0.0 and ctx.reaches(t.var_id, target)) return true;
                    }
                } else if (ctx.div_idx[v]) |di| {
                    const dd = ctx.runner.div_defs.items[di];
                    if (dd.has_exact_rat) {
                        for (dd.num_rat_terms) |*t| if (!t.coeff.isZero() and ctx.reaches(t.var_id, target)) return true;
                        for (dd.den_rat_terms) |*t| if (!t.coeff.isZero() and ctx.reaches(t.var_id, target)) return true;
                    } else {
                        for (dd.num_terms) |t| if (t.coeff != 0.0 and ctx.reaches(t.var_id, target)) return true;
                        for (dd.den_terms) |t| if (t.coeff != 0.0 and ctx.reaches(t.var_id, target)) return true;
                    }
                } else if (ctx.prod_map[v]) |pi| {
                    const pr = ctx.runner.nra_solver.prods.items[pi];
                    if (ctx.reaches(pr.lhs, target) or ctx.reaches(pr.rhs, target)) return true;
                } else if (ctx.aff_iq_idx[v]) |ai| {
                    for (ctx.runner.nra_solver.ineqs.items[ai].terms[1..]) |t| {
                        if (t.coeff != 0.0 and ctx.reaches(t.var_id, target)) return true;
                    }
                    for (ctx.runner.exact_nra_eqs.items) |eq| {
                        if (eq.owner_var == v and eq.aux_prod_var == null) {
                            for (eq.terms) |*t| if (t.var_id != v and !t.coeff.isZero() and ctx.reaches(t.var_id, target)) return true;
                            break;
                        }
                    }
                } else if (ctx.active_subst[v]) |asb| {
                    const na = ctx.runner.nra_atoms.items[asb.atom_idx];
                    if (na.has_exact_rat) {
                        for (na.rat_terms) |*t| if (t.var_id != v and !t.coeff.isZero() and ctx.reaches(t.var_id, target)) return true;
                    } else {
                        for (na.terms) |t| if (t.var_id != v and t.coeff != 0.0 and ctx.reaches(t.var_id, target)) return true;
                    }
                }
                return false;
            }
        };

        const reach_seen = try self.allocator.alloc(bool, n);
        defer self.allocator.free(reach_seen);
        var rctx: ReachCtx = .{
            .runner = self,
            .trans_idx = trans_idx,
            .div_idx = div_idx,
            .prod_map = prod_map,
            .aff_iq_idx = aff_iq_idx,
            .active_subst = active_subst,
            .seen = reach_seen,
        };

        for (0..active_indices.len) |i| {
            if (skip_atom[i] or !active_signs[i]) continue;
            const na_i = self.nra_atoms.items[active_indices[i]];
            if (na_i.strict_pos) continue;
            var match_j: ?usize = null;
            for ((i + 1)..active_indices.len) |j| {
                if (skip_atom[j] or !active_signs[j]) continue;
                const na_j = self.nra_atoms.items[active_indices[j]];
                if (na_j.strict_pos or na_i.has_exact_rat != na_j.has_exact_rat) continue;
                if (na_i.has_exact_rat) {
                    if (na_i.rat_terms.len != na_j.rat_terms.len) continue;
                    var neg_rhs_j = try na_j.rat_rhs.neg(self.allocator);
                    const rhs_ok = rat_simplex.BigRat.eql(&na_i.rat_rhs, &neg_rhs_j);
                    neg_rhs_j.deinit();
                    if (!rhs_ok) continue;
                    var exact_opp = true;
                    for (na_i.rat_terms, na_j.rat_terms) |*t1, *t2| {
                        if (t1.var_id != t2.var_id) {
                            exact_opp = false;
                            break;
                        }
                        var neg_c2 = try t2.coeff.neg(self.allocator);
                        const cok = rat_simplex.BigRat.eql(&t1.coeff, &neg_c2);
                        neg_c2.deinit();
                        if (!cok) {
                            exact_opp = false;
                            break;
                        }
                    }
                    if (exact_opp) {
                        match_j = j;
                        break;
                    }
                } else {
                    if (na_i.terms.len != na_j.terms.len or na_i.rhs != -na_j.rhs) continue;
                    var exact_opp = true;
                    for (na_i.terms, na_j.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or t1.coeff != -t2.coeff) {
                            exact_opp = false;
                            break;
                        }
                    }
                    if (exact_opp) {
                        match_j = j;
                        break;
                    }
                }
            }
            const j = match_j orelse continue;
            if (na_i.has_exact_rat) {
                for (na_i.rat_terms) |*cand| {
                    const dv = cand.var_id;
                    const is_unit_pos = cand.coeff.isOne();
                    const is_unit_neg = rat_simplex.BigRat.eql(&cand.coeff, &rat_simplex.BigRat.neg_one);
                    if (dv >= n or (!is_unit_pos and !is_unit_neg)) continue;
                    if (trans_idx[dv] != null or div_idx[dv] != null or skip_prod[dv] or
                        prod_map[dv] != null or aff_iq_idx[dv] != null or active_subst[dv] != null) continue;
                    var cyclic = false;
                    for (na_i.rat_terms) |*ot| {
                        if (ot.var_id == dv or ot.coeff.isZero()) continue;
                        @memset(reach_seen, false);
                        if (rctx.reaches(ot.var_id, dv)) {
                            cyclic = true;
                            break;
                        }
                    }
                    if (!cyclic) {
                        active_subst[dv] = .{ .atom_idx = active_indices[i], .sign = if (is_unit_pos) 1.0 else -1.0 };
                        skip_atom[i] = true;
                        skip_atom[j] = true;
                        break;
                    }
                }
            } else {
                for (na_i.terms) |cand| {
                    const dv = cand.var_id;
                    if (dv >= n or @abs(cand.coeff) != 1.0) continue;
                    if (trans_idx[dv] != null or div_idx[dv] != null or skip_prod[dv] or
                        prod_map[dv] != null or aff_iq_idx[dv] != null or active_subst[dv] != null) continue;
                    var cyclic = false;
                    for (na_i.terms) |ot| {
                        if (ot.var_id == dv or ot.coeff == 0.0) continue;
                        @memset(reach_seen, false);
                        if (rctx.reaches(ot.var_id, dv)) {
                            cyclic = true;
                            break;
                        }
                    }
                    if (!cyclic) {
                        active_subst[dv] = .{ .atom_idx = active_indices[i], .sign = if (cand.coeff > 0.0) 1.0 else -1.0 };
                        skip_atom[i] = true;
                        skip_atom[j] = true;
                        break;
                    }
                }
            }
        }

        const var_nodes = try self.allocator.alloc(trans_mod.TransNodeId, n);
        defer self.allocator.free(var_nodes);
        const primary_var_map = try self.allocator.alloc(?u32, n);
        defer self.allocator.free(primary_var_map);
        @memset(primary_var_map, null);
        const node_state = try self.allocator.alloc(u8, n);
        defer self.allocator.free(node_state);
        @memset(node_state, 0);

        const NodeBuilder = struct {
            runner: *const SmtLibRunner,
            ts: *trans_mod.TransSolver,
            trans_idx: []const ?usize,
            div_idx: []const ?usize,
            skip_prod: []const bool,
            prod_map: []const ?usize,
            aff_iq_idx: []const ?usize,
            active_subst: []const ?ActiveSubst,
            var_nodes: []trans_mod.TransNodeId,
            primary_var_map: []?u32,
            node_state: []u8,

            fn ensure(b: *@This(), v: usize) Allocator.Error!trans_mod.TransNodeId {
                if (b.node_state[v] == 2) return b.var_nodes[v];
                var name_buf: [32]u8 = undefined;
                if (b.node_state[v] == 1) {
                    const vname = std.fmt.bufPrint(&name_buf, "_v{d}", .{v}) catch "_v";
                    const tv = try b.ts.addVar(vname, trans_mod.RealInterval.entire);
                    b.primary_var_map[v] = tv;
                    b.var_nodes[v] = try b.ts.mkVar(tv);
                    b.node_state[v] = 2;
                    return b.var_nodes[v];
                }
                b.node_state[v] = 1;
                if (b.trans_idx[v]) |ti| {
                    const td = &b.runner.trans_defs.items[ti];
                    const arg_n = if (td.has_exact_rat) blk_tr: {
                        for (td.arg_rat_terms) |*t| if (!t.coeff.isZero()) {
                            _ = try b.ensure(t.var_id);
                        };
                        break :blk_tr try buildTransRatLinearNode(b.runner.allocator, b.ts, b.var_nodes, td.arg_rat_terms, &td.arg_rat_const);
                    } else blk_tf: {
                        for (td.arg_terms) |t| if (t.coeff != 0.0) {
                            _ = try b.ensure(t.var_id);
                        };
                        break :blk_tf try buildTransLinearNode(b.ts, b.var_nodes, td.arg_terms, td.arg_const);
                    };
                    b.var_nodes[v] = try b.ts.mkUnary(td.op, arg_n);
                } else if (b.div_idx[v]) |di| {
                    const dd = &b.runner.div_defs.items[di];
                    const num_n = if (dd.has_exact_rat) blk_nr: {
                        for (dd.num_rat_terms) |*t| if (!t.coeff.isZero()) {
                            _ = try b.ensure(t.var_id);
                        };
                        break :blk_nr try buildTransRatLinearNode(b.runner.allocator, b.ts, b.var_nodes, dd.num_rat_terms, &dd.num_rat_const);
                    } else blk_nf: {
                        for (dd.num_terms) |t| if (t.coeff != 0.0) {
                            _ = try b.ensure(t.var_id);
                        };
                        break :blk_nf try buildTransLinearNode(b.ts, b.var_nodes, dd.num_terms, dd.num_const);
                    };
                    const den_n = if (dd.has_exact_rat) blk_dr: {
                        for (dd.den_rat_terms) |*t| if (!t.coeff.isZero()) {
                            _ = try b.ensure(t.var_id);
                        };
                        break :blk_dr try buildTransRatLinearNode(b.runner.allocator, b.ts, b.var_nodes, dd.den_rat_terms, &dd.den_rat_const);
                    } else blk_df: {
                        for (dd.den_terms) |t| if (t.coeff != 0.0) {
                            _ = try b.ensure(t.var_id);
                        };
                        break :blk_df try buildTransLinearNode(b.ts, b.var_nodes, dd.den_terms, dd.den_const);
                    };
                    b.var_nodes[v] = try b.ts.mkBinary(.div, num_n, den_n);
                } else if (b.skip_prod[v]) {
                    b.var_nodes[v] = try b.ts.mkConst(0.0);
                } else if (b.prod_map[v]) |pi| {
                    const pr = b.runner.nra_solver.prods.items[pi];
                    if (pr.lhs != v and pr.rhs != v and b.node_state[pr.lhs] != 1 and b.node_state[pr.rhs] != 1) {
                        const ln = try b.ensure(pr.lhs);
                        const rn = try b.ensure(pr.rhs);
                        b.var_nodes[v] = try b.ts.mkBinary(.mul, ln, rn);
                    } else {
                        const vname = std.fmt.bufPrint(&name_buf, "_v{d}", .{v}) catch "_v";
                        const tv = try b.ts.addVar(vname, trans_mod.RealInterval.entire);
                        b.primary_var_map[v] = tv;
                        b.var_nodes[v] = try b.ts.mkVar(tv);
                    }
                } else if (b.aff_iq_idx[v]) |ai| {
                    var exact_eq_opt: ?*const ExactLinearEq = null;
                    for (b.runner.exact_nra_eqs.items) |*eq| {
                        if (eq.owner_var == v and eq.aux_prod_var == null) {
                            exact_eq_opt = eq;
                            break;
                        }
                    }
                    if (exact_eq_opt) |eq| {
                        // `1*v + sum_{j != v} c_j * x_j == rhs` => `v = rhs - sum c_j * x_j`:
                        var neg_rt: std.ArrayList(rat_simplex.Term) = .empty;
                        defer {
                            for (neg_rt.items) |*t| t.deinit();
                            neg_rt.deinit(b.runner.allocator);
                        }
                        for (eq.terms) |*t| {
                            if (t.var_id == v or t.coeff.isZero()) continue;
                            _ = try b.ensure(t.var_id);
                            var nc = try t.coeff.neg(b.runner.allocator);
                            errdefer nc.deinit();
                            try neg_rt.append(b.runner.allocator, .{ .var_id = t.var_id, .coeff = nc });
                        }
                        b.var_nodes[v] = try buildTransRatLinearNode(b.runner.allocator, b.ts, b.var_nodes, neg_rt.items, &eq.rhs);
                    } else {
                        const iq = b.runner.nra_solver.ineqs.items[ai];
                        for (iq.terms[1..]) |t| if (t.coeff != 0.0) {
                            _ = try b.ensure(t.var_id);
                        };
                        var neg_terms = try b.runner.allocator.alloc(nia_mod.NraSolver.Term, iq.terms.len - 1);
                        defer b.runner.allocator.free(neg_terms);
                        for (iq.terms[1..], 0..) |t, k| neg_terms[k] = .{ .var_id = t.var_id, .coeff = -t.coeff };
                        b.var_nodes[v] = try buildTransLinearNode(b.ts, b.var_nodes, neg_terms, iq.rhs);
                    }
                } else if (b.active_subst[v]) |asb| {
                    const na = &b.runner.nra_atoms.items[asb.atom_idx];
                    if (na.has_exact_rat) {
                        var rhs_rt: std.ArrayList(rat_simplex.Term) = .empty;
                        defer {
                            for (rhs_rt.items) |*t| t.deinit();
                            rhs_rt.deinit(b.runner.allocator);
                        }
                        const neg_sign = (asb.sign < 0.0);
                        for (na.rat_terms) |*t| {
                            if (t.var_id == v or t.coeff.isZero()) continue;
                            _ = try b.ensure(t.var_id);
                            var c = if (neg_sign) try t.coeff.clone(b.runner.allocator) else try t.coeff.neg(b.runner.allocator);
                            errdefer c.deinit();
                            try rhs_rt.append(b.runner.allocator, .{ .var_id = t.var_id, .coeff = c });
                        }
                        var rhs_c = if (neg_sign) try na.rat_rhs.neg(b.runner.allocator) else try na.rat_rhs.clone(b.runner.allocator);
                        defer rhs_c.deinit();
                        b.var_nodes[v] = try buildTransRatLinearNode(b.runner.allocator, b.ts, b.var_nodes, rhs_rt.items, &rhs_c);
                    } else {
                        var rhs_terms: std.ArrayList(nia_mod.NraSolver.Term) = .empty;
                        defer rhs_terms.deinit(b.runner.allocator);
                        for (na.terms) |t| {
                            if (t.var_id == v or t.coeff == 0.0) continue;
                            _ = try b.ensure(t.var_id);
                            try rhs_terms.append(b.runner.allocator, .{ .var_id = t.var_id, .coeff = -asb.sign * t.coeff });
                        }
                        b.var_nodes[v] = try buildTransLinearNode(b.ts, b.var_nodes, rhs_terms.items, asb.sign * na.rhs);
                    }
                } else {
                    const vname = std.fmt.bufPrint(&name_buf, "_v{d}", .{v}) catch "_v";
                    const tv = try b.ts.addVar(vname, trans_mod.RealInterval.entire);
                    b.primary_var_map[v] = tv;
                    b.var_nodes[v] = try b.ts.mkVar(tv);
                }
                b.node_state[v] = 2;
                return b.var_nodes[v];
            }
        };

        var nb: NodeBuilder = .{
            .runner = self,
            .ts = &ts,
            .trans_idx = trans_idx,
            .div_idx = div_idx,
            .skip_prod = skip_prod,
            .prod_map = prod_map,
            .aff_iq_idx = aff_iq_idx,
            .active_subst = active_subst,
            .var_nodes = var_nodes,
            .primary_var_map = primary_var_map,
            .node_state = node_state,
        };
        for (0..n) |v| {
            _ = try nb.ensure(v);
        }

        // Remaining unconsumed permanent `nra_solver.ineqs` (`sum <= rhs`):
        for (self.nra_solver.ineqs.items, 0..) |iq, idx| {
            if (consumed_iq[idx]) continue;
            const lhs_n = try buildTransLinearNode(&ts, var_nodes, iq.terms, 0.0);
            const rhs_n = try ts.mkConst(iq.rhs);
            try addTransRelCmp(&ts, lhs_n, .le, rhs_n);
        }

        // Active Boolean-controlled `nra_atoms` (and their branch-local `req_vars`):
        for (active_indices, active_signs, 0..) |aidx, is_pos, k| {
            const na = &self.nra_atoms.items[aidx];
            for (na.req_vars) |rvid| {
                if (rvid < n) {
                    try ts.addRequiredDefinedNode(var_nodes[rvid]);
                }
            }
            if (skip_atom[k]) continue;
            const lhs_n = if (na.has_exact_rat)
                try buildTransRatLinearNode(self.allocator, &ts, var_nodes, na.rat_terms, &rat_simplex.BigRat.zero)
            else
                try buildTransLinearNode(&ts, var_nodes, na.terms, 0.0);
            const rhs_n = if (na.has_exact_rat)
                try ts.mkConstInterval(try na.rat_rhs.toRealInterval(self.allocator))
            else
                try ts.mkConst(na.rhs);
            if (is_pos) {
                try addTransRelCmp(&ts, lhs_n, if (na.strict_pos) .lt else .le, rhs_n);
            } else {
                try addTransRelCmp(&ts, lhs_n, if (na.strict_neg) .gt else .ge, rhs_n);
            }
        }

        var tres = ts.solve() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .unknown,
        };
        defer tres.deinit(self.allocator);
        switch (tres) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => |tm_vals| {
                const pt_box = try self.allocator.alloc(trans_mod.RealInterval, tm_vals.len);
                defer if (pt_box.len > 0) self.allocator.free(pt_box);
                for (tm_vals, 0..) |pv, idx| pt_box[idx] = trans_mod.RealInterval.exact(pv);

                const node_ivs = try self.allocator.alloc(trans_mod.RealInterval, ts.nodes.items.len);
                defer if (node_ivs.len > 0) self.allocator.free(node_ivs);
                ts.evalAllOnBox(pt_box, node_ivs);

                const full_vals = try self.allocator.alloc(f64, n);
                errdefer self.allocator.free(full_vals);
                for (0..n) |v| {
                    if (primary_var_map[v]) |tv| {
                        full_vals[v] = if (tv < tm_vals.len) tm_vals[tv] else 0.0;
                    } else if (skip_prod[v]) {
                        full_vals[v] = 0.0;
                    } else {
                        const iv = node_ivs[var_nodes[v]];
                        full_vals[v] = if (iv.empty) 0.0 else iv.midpoint();
                    }
                }
                if (self.enable_exact_cad and self.trans_defs.items.len == 0 and self.div_defs.items.len == 0) {
                    if (!(try self.certifyNraSatWitness(full_vals, active_indices, active_signs))) {
                        self.allocator.free(full_vals);
                        return .unknown;
                    }
                }
                return .{ .sat = full_vals };
            },
        }
    }

    /// Parses an exact decimal/rational atom into a certified outward-rounded `RealInterval` (`1` ULP!).
    fn parseDecimalInterval(atom: []const u8) ?trans_mod.RealInterval {
        if (atom.len == 0) return null;
        var s = atom;
        var neg = false;
        if (s[0] == '-') {
            neg = true;
            s = s[1..];
            if (s.len == 0) return null;
        } else if (s[0] == '+') {
            s = s[1..];
            if (s.len == 0) return null;
        }
        // Check pure decimal `digits[.digits]` without exponent for exact `num / 10^k` outward division:
        if (std.mem.indexOfAny(u8, s, "eE") == null) {
            var int_acc: u128 = 0;
            var frac_digits: u32 = 0;
            var seen_dot = false;
            var digits_ok = true;
            var any_digit = false;
            for (s) |ch| {
                if (ch == '.') {
                    if (seen_dot) {
                        digits_ok = false;
                        break;
                    }
                    seen_dot = true;
                } else if (ch >= '0' and ch <= '9') {
                    any_digit = true;
                    if (int_acc > (std.math.maxInt(u128) - 9) / 10 or frac_digits >= 22) {
                        digits_ok = false;
                        break;
                    }
                    int_acc = int_acc * 10 + (ch - '0');
                    if (seen_dot) frac_digits += 1;
                } else {
                    digits_ok = false;
                    break;
                }
            }
            if (digits_ok and any_digit and int_acc <= (@as(u128, 1) << 53)) {
                const num_f: f64 = @floatFromInt(int_acc);
                const signed_num = if (neg) -num_f else num_f;
                if (frac_digits == 0) return trans_mod.RealInterval.exact(signed_num);
                var pow10: u128 = 1;
                var k: u32 = 0;
                while (k < frac_digits) : (k += 1) pow10 *= 10;
                if (pow10 <= (@as(u128, 1) << 53)) {
                    return trans_mod.RealInterval.div(
                        trans_mod.RealInterval.exact(signed_num),
                        trans_mod.RealInterval.exact(@floatFromInt(pow10)),
                    );
                }
            }
        }
        const fv = std.fmt.parseFloat(f64, atom) catch return null;
        if (std.math.isNan(fv) or std.math.isInf(fv)) return null;
        // Widen general float parse by 1 ULP on each side for rigorous outward inclusion:
        return trans_mod.RealInterval.init(std.math.nextAfter(f64, fv, -std.math.inf(f64)), std.math.nextAfter(f64, fv, std.math.inf(f64)));
    }

    const TransLetEntry = struct {
        name: []const u8,
        val: union(enum) {
            real_n: trans_mod.TransNodeId,
            bool_s: struct { sx: SExpr, let_depth: usize },
        },
    };

    const TransAstEnv = struct {
        runner: ?*const SmtLibRunner = null,
        names: std.StringHashMapUnmanaged(trans_mod.TransNodeId) = .empty,
        int_names: std.StringHashMapUnmanaged(void) = .empty,
        saw_int_ref: bool = false,
        let_stack: std.ArrayList(TransLetEntry) = .empty,
        scoped_req_nodes: ?*std.ArrayList(trans_mod.TransNodeId) = null,

        fn deinit(self: *TransAstEnv, allocator: Allocator) void {
            self.names.deinit(allocator);
            self.int_names.deinit(allocator);
            self.let_stack.deinit(allocator);
        }
    };

    const BoolShadowEntry = struct { name: []const u8, is_bool: bool };

    /// Conservatively verifies whether `raw_sx` is strictly a `Bool`-sorted SMT-LIB2 expression
    /// (never misclassifying unsupported `Real`/`Int`/`BV`/`FP`/`Array`/`String` terms as Boolean!).
    fn isTransBoolSExprRec(
        env: *const TransAstEnv,
        allocator: Allocator,
        raw_sx: SExpr,
        shadow: *std.ArrayList(BoolShadowEntry),
        depth: u32,
    ) Allocator.Error!bool {
        if (depth > 64) return false;
        const sx = stripTransSExprAnnotations(raw_sx);
        switch (sx) {
            .str_lit => return false,
            .atom => |a| {
                if (std.mem.eql(u8, a, "true") or std.mem.eql(u8, a, "false")) return true;
                var si = shadow.items.len;
                while (si > 0) {
                    si -= 1;
                    if (std.mem.eql(u8, shadow.items[si].name, a)) {
                        return shadow.items[si].is_bool;
                    }
                }
                var li = env.let_stack.items.len;
                while (li > 0) {
                    li -= 1;
                    if (std.mem.eql(u8, env.let_stack.items[li].name, a)) {
                        return env.let_stack.items[li].val == .bool_s;
                    }
                }
                if (env.runner) |r| {
                    if (r.defined_funs.get(a)) |df_idx| {
                        const df = r.defined_fun_list.items[df_idx];
                        return df.params.len == 0 and df.ret_sort == .bool_;
                    }
                    if (r.funs.get(a)) |fidx| {
                        const decl = r.fun_list.items[fidx];
                        return decl.arg_sorts.len == 0 and decl.ret_sort == .bool_;
                    }
                }
                return false;
            },
            .list => |items| {
                if (items.len == 0 or items[0] != .atom) return false;
                const op = items[0].atom;
                const args = items[1..];
                if (std.mem.eql(u8, op, "let")) {
                    if (args.len != 2 or args[0] != .list) return false;
                    const blist = args[0].list;
                    const b_flags = try allocator.alloc(bool, blist.len);
                    defer if (b_flags.len > 0) allocator.free(b_flags);
                    for (blist, 0..) |b, bi| {
                        if (b != .list or b.list.len != 2 or b.list[0] != .atom) return false;
                        b_flags[bi] = try isTransBoolSExprRec(env, allocator, b.list[1], shadow, depth + 1);
                    }
                    const mark = shadow.items.len;
                    defer shadow.shrinkRetainingCapacity(mark);
                    for (blist, b_flags) |b, is_b| {
                        try shadow.append(allocator, .{ .name = b.list[0].atom, .is_bool = is_b });
                    }
                    return isTransBoolSExprRec(env, allocator, args[1], shadow, depth + 1);
                }
                if (std.mem.eql(u8, op, "ite")) {
                    if (args.len != 3) return false;
                    if (!(try isTransBoolSExprRec(env, allocator, args[0], shadow, depth + 1))) return false;
                    if (!(try isTransBoolSExprRec(env, allocator, args[1], shadow, depth + 1))) return false;
                    return isTransBoolSExprRec(env, allocator, args[2], shadow, depth + 1);
                }
                const shadowed_builtin = if (env.runner) |r| r.funs.contains(op) else false;
                if (!shadowed_builtin) {
                    if (std.mem.eql(u8, op, "not")) return args.len == 1;
                    if (std.mem.eql(u8, op, "and") or std.mem.eql(u8, op, "or")) return true;
                    if (std.mem.eql(u8, op, "=>") or std.mem.eql(u8, op, "xor") or
                        std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct"))
                    {
                        return args.len >= 2;
                    }
                    if (std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, "<=") or
                        std.mem.eql(u8, op, ">") or std.mem.eql(u8, op, ">="))
                    {
                        return args.len == 2;
                    }
                }
                if (env.runner) |r| {
                    if (r.defined_funs.get(op)) |df_idx| {
                        const df = r.defined_fun_list.items[df_idx];
                        return df.ret_sort == .bool_ and args.len == df.params.len;
                    }
                    if (r.funs.get(op)) |fidx| {
                        const decl = r.fun_list.items[fidx];
                        return decl.ret_sort == .bool_ and args.len == decl.arg_sorts.len;
                    }
                }
                return false;
            },
        }
    }

    fn isTransBoolSExpr(env: *const TransAstEnv, allocator: Allocator, raw_sx: SExpr) Allocator.Error!bool {
        var shadow: std.ArrayList(BoolShadowEntry) = .empty;
        defer shadow.deinit(allocator);
        return isTransBoolSExprRec(env, allocator, raw_sx, &shadow, 0);
    }

    fn stripTransSExprAnnotations(sx: SExpr) SExpr {
        if (sx == .list and sx.list.len >= 2 and sx.list[0] == .atom and std.mem.eql(u8, sx.list[0].atom, "!")) {
            return stripTransSExprAnnotations(sx.list[1]);
        }
        return sx;
    }

    fn lowerSExprToTransNode(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        raw_sx: SExpr,
    ) SmtLibError!trans_mod.TransNodeId {
        const sx = stripTransSExprAnnotations(raw_sx);
        switch (sx) {
            .str_lit => return error.TypeMismatch,
            .atom => |at| {
                var li = env.let_stack.items.len;
                while (li > 0) {
                    li -= 1;
                    if (std.mem.eql(u8, env.let_stack.items[li].name, at)) {
                        return switch (env.let_stack.items[li].val) {
                            .real_n => |rn| rn,
                            .bool_s => error.TypeMismatch,
                        };
                    }
                }
                if (parseDecimalInterval(at)) |iv| {
                    return ts.mkConstInterval(iv);
                }
                if (env.names.get(at)) |vn| {
                    if (env.int_names.contains(at)) env.saw_int_ref = true;
                    return vn;
                }
                if (env.runner) |r| {
                    if (r.defined_funs.get(at)) |df_idx| {
                        const df = r.defined_fun_list.items[df_idx];
                        if (df.params.len == 0 and (df.ret_sort == .real or df.ret_sort == .int)) {
                            if (df.ret_sort == .int) env.saw_int_ref = true;
                            const saved_let = env.let_stack;
                            env.let_stack = .empty;
                            defer {
                                env.let_stack.deinit(allocator);
                                env.let_stack = saved_let;
                            }
                            var body_sx = try df.body.toBorrowed(allocator);
                            defer body_sx.deinit(allocator);
                            return lowerSExprToTransNode(ts, env, allocator, body_sx);
                        }
                    }
                }
                return error.UnknownSymbol;
            },
            .list => |items| {
                if (items.len == 0 or items[0] != .atom) return error.ParseError;
                const op = items[0].atom;
                const args = items[1..];
                if (std.mem.eql(u8, op, "let")) {
                    if (args.len != 2 or args[0] != .list) return error.ParseError;
                    const blist = args[0].list;
                    // Evaluate all parallel `let` RHS terms in the outer environment first!
                    const bnodes = try allocator.alloc(trans_mod.TransNodeId, blist.len);
                    defer if (bnodes.len > 0) allocator.free(bnodes);
                    for (blist, 0..) |b, bi| {
                        if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
                        for (blist[0..bi]) |pb| {
                            if (std.mem.eql(u8, pb.list[0].atom, b.list[0].atom)) return error.ParseError;
                        }
                        bnodes[bi] = try lowerSExprToTransNode(ts, env, allocator, b.list[1]);
                        if (!ts.isTotalEverywhere(bnodes[bi])) {
                            if (env.scoped_req_nodes) |sr| {
                                try sr.append(allocator, bnodes[bi]);
                            } else {
                                try ts.addRequiredDefinedNode(bnodes[bi]);
                            }
                        }
                    }
                    const mark = env.let_stack.items.len;
                    defer env.let_stack.shrinkRetainingCapacity(mark);
                    for (blist, bnodes) |b, bn| {
                        try env.let_stack.append(allocator, .{ .name = b.list[0].atom, .val = .{ .real_n = bn } });
                    }
                    return lowerSExprToTransNode(ts, env, allocator, args[1]);
                }
                if (std.mem.eql(u8, op, "to_real")) {
                    if (args.len != 1) return error.ArityMismatch;
                    return lowerSExprToTransNode(ts, env, allocator, args[0]);
                }
                if (std.mem.eql(u8, op, "-")) {
                    if (args.len == 1) {
                        const a0 = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                        return ts.mkUnary(.neg, a0);
                    }
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                    for (args[1..]) |a| {
                        const rhs = try lowerSExprToTransNode(ts, env, allocator, a);
                        acc = try ts.mkBinary(.sub, acc, rhs);
                    }
                    return acc;
                }
                if (std.mem.eql(u8, op, "+")) {
                    if (args.len == 0) return error.ArityMismatch;
                    var acc = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                    for (args[1..]) |a| {
                        const rhs = try lowerSExprToTransNode(ts, env, allocator, a);
                        acc = try ts.mkBinary(.add, acc, rhs);
                    }
                    return acc;
                }
                if (std.mem.eql(u8, op, "*")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                    for (args[1..]) |a| {
                        const rhs = try lowerSExprToTransNode(ts, env, allocator, a);
                        acc = try ts.mkBinary(.mul, acc, rhs);
                    }
                    return acc;
                }
                if (std.mem.eql(u8, op, "/")) {
                    if (args.len != 2) return error.ArityMismatch;
                    const num = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                    const den = try lowerSExprToTransNode(ts, env, allocator, args[1]);
                    return ts.mkBinary(.div, num, den);
                }
                if (std.mem.eql(u8, op, "min") or std.mem.eql(u8, op, "max")) {
                    if (args.len != 2) return error.ArityMismatch;
                    const lhs = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                    const rhs = try lowerSExprToTransNode(ts, env, allocator, args[1]);
                    return ts.mkBinary(if (std.mem.eql(u8, op, "min")) .min else .max, lhs, rhs);
                }
                const uop: ?trans_mod.UnaryOp = if (std.mem.eql(u8, op, "abs"))
                    .abs
                else if (std.mem.eql(u8, op, "exp"))
                    .exp
                else if (std.mem.eql(u8, op, "log") or std.mem.eql(u8, op, "ln"))
                    .log
                else if (std.mem.eql(u8, op, "tanh"))
                    .tanh
                else if (std.mem.eql(u8, op, "sigmoid"))
                    .sigmoid
                else if (std.mem.eql(u8, op, "silu"))
                    .silu
                else if (std.mem.eql(u8, op, "rsqrt"))
                    .rsqrt
                else if (std.mem.eql(u8, op, "sqrt"))
                    .sqrt
                else if (std.mem.eql(u8, op, "sin"))
                    .sin
                else if (std.mem.eql(u8, op, "cos"))
                    .cos
                else
                    null;
                if (uop) |u| {
                    if (args.len != 1) return error.ArityMismatch;
                    const a0 = try lowerSExprToTransNode(ts, env, allocator, args[0]);
                    return ts.mkUnary(u, a0);
                }
                if (env.runner) |r| {
                    if (r.defined_funs.get(op)) |df_idx| {
                        const df = r.defined_fun_list.items[df_idx];
                        if (args.len != df.params.len) return error.ArityMismatch;
                        if (df.ret_sort != .real and df.ret_sort != .int) return error.TypeMismatch;
                        const pnodes = try allocator.alloc(trans_mod.TransNodeId, args.len);
                        defer if (pnodes.len > 0) allocator.free(pnodes);
                        for (args, 0..) |ag, ai| {
                            pnodes[ai] = try lowerSExprToTransNode(ts, env, allocator, ag);
                            if (!ts.isTotalEverywhere(pnodes[ai])) {
                                if (env.scoped_req_nodes) |sr| {
                                    try sr.append(allocator, pnodes[ai]);
                                } else {
                                    try ts.addRequiredDefinedNode(pnodes[ai]);
                                }
                            }
                        }
                        const saved_let = env.let_stack;
                        env.let_stack = .empty;
                        defer {
                            env.let_stack.deinit(allocator);
                            env.let_stack = saved_let;
                        }
                        for (df.params, pnodes) |pnm, pn| {
                            try env.let_stack.append(allocator, .{ .name = pnm, .val = .{ .real_n = pn } });
                        }
                        var body_sx = try df.body.toBorrowed(allocator);
                        defer body_sx.deinit(allocator);
                        return lowerSExprToTransNode(ts, env, allocator, body_sx);
                    }
                }
                return error.UnsupportedTerm;
            },
        }
    }

    const TransRelKind = enum { le, lt, ge, gt, eq, ne };

    fn buildTransAtomKind(
        ts: *trans_mod.TransSolver,
        lhs: trans_mod.TransNodeId,
        rk: TransRelKind,
        rhs: trans_mod.TransNodeId,
    ) Allocator.Error!trans_mod.TransAtom {
        return switch (rk) {
            .le => .{ .expr = try ts.mkBinary(.sub, lhs, rhs), .kind = .le },
            .lt => .{ .expr = try ts.mkBinary(.sub, lhs, rhs), .kind = .lt },
            .ge => .{ .expr = try ts.mkBinary(.sub, rhs, lhs), .kind = .le },
            .gt => .{ .expr = try ts.mkBinary(.sub, rhs, lhs), .kind = .lt },
            .eq => .{ .expr = try ts.mkBinary(.sub, lhs, rhs), .kind = .eq },
            .ne => .{ .expr = try ts.mkBinary(.sub, lhs, rhs), .kind = .ne },
        };
    }

    fn combineReqNodes(
        ts: *trans_mod.TransSolver,
        existing: ?trans_mod.TransNodeId,
        nodes: []const trans_mod.TransNodeId,
    ) Allocator.Error!?trans_mod.TransNodeId {
        var acc = existing;
        for (nodes) |n| {
            acc = if (acc) |prev| try ts.mkBinary(.add, prev, n) else n;
        }
        return acc;
    }

    fn appendNotDefinedTransAtoms(
        ts: *trans_mod.TransSolver,
        nid: trans_mod.TransNodeId,
        out_atoms: *std.ArrayList(trans_mod.TransAtom),
        allocator: Allocator,
    ) Allocator.Error!void {
        switch (ts.nodes.items[nid]) {
            .constant, .variable => {},
            .unary => |u| {
                try appendNotDefinedTransAtoms(ts, u.arg, out_atoms, allocator);
                switch (u.op) {
                    .log, .rsqrt => try out_atoms.append(allocator, .{ .expr = u.arg, .kind = .le }),
                    .sqrt => try out_atoms.append(allocator, .{ .expr = u.arg, .kind = .lt }),
                    else => {},
                }
            },
            .binary => |b| {
                try appendNotDefinedTransAtoms(ts, b.lhs, out_atoms, allocator);
                try appendNotDefinedTransAtoms(ts, b.rhs, out_atoms, allocator);
                if (b.op == .div) {
                    try out_atoms.append(allocator, .{ .expr = b.rhs, .kind = .eq });
                }
            },
        }
    }

    fn collectTransDisjAtoms(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        raw_sx: SExpr,
        negated: bool,
        out_atoms: *std.ArrayList(trans_mod.TransAtom),
        tautology: *bool,
    ) SmtLibError!bool {
        const sx = stripTransSExprAnnotations(raw_sx);
        if (sx == .atom) {
            if (std.mem.eql(u8, sx.atom, "true")) {
                if (!negated) tautology.* = true;
                return true;
            }
            if (std.mem.eql(u8, sx.atom, "false")) {
                if (negated) tautology.* = true;
                return true;
            }
            var li = env.let_stack.items.len;
            while (li > 0) {
                li -= 1;
                if (std.mem.eql(u8, env.let_stack.items[li].name, sx.atom)) {
                    switch (env.let_stack.items[li].val) {
                        .real_n => return false,
                        .bool_s => |bs| {
                            const saved_let = env.let_stack;
                            env.let_stack = .empty;
                            defer {
                                env.let_stack.deinit(allocator);
                                env.let_stack = saved_let;
                            }
                            try env.let_stack.appendSlice(allocator, saved_let.items[0..bs.let_depth]);
                            return collectTransDisjAtoms(ts, env, allocator, bs.sx, negated, out_atoms, tautology);
                        },
                    }
                }
            }
            if (env.runner) |r| {
                if (r.defined_funs.get(sx.atom)) |df_idx| {
                    const df = r.defined_fun_list.items[df_idx];
                    if (df.params.len == 0 and df.ret_sort == .bool_) {
                        const saved_let = env.let_stack;
                        env.let_stack = .empty;
                        defer {
                            env.let_stack.deinit(allocator);
                            env.let_stack = saved_let;
                        }
                        var body_sx = try df.body.toBorrowed(allocator);
                        defer body_sx.deinit(allocator);
                        return collectTransDisjAtoms(ts, env, allocator, body_sx, negated, out_atoms, tautology);
                    }
                }
            }
            return false;
        }
        if (sx != .list or sx.list.len == 0 or sx.list[0] != .atom) return false;
        const op = sx.list[0].atom;
        const args = sx.list[1..];
        if (std.mem.eql(u8, op, "not")) {
            if (args.len != 1) return error.ArityMismatch;
            return collectTransDisjAtoms(ts, env, allocator, args[0], !negated, out_atoms, tautology);
        }
        if (std.mem.eql(u8, op, "let")) {
            if (args.len != 2 or args[0] != .list) return error.ParseError;
            const blist = args[0].list;
            const l_mark = env.let_stack.items.len;
            defer env.let_stack.shrinkRetainingCapacity(l_mark);

            var local_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
            defer local_reqs.deinit(allocator);
            const saved_sr = env.scoped_req_nodes;
            env.scoped_req_nodes = &local_reqs;
            defer env.scoped_req_nodes = saved_sr;

            const PendingLet = union(enum) { real_n: trans_mod.TransNodeId, bool_s: SExpr };
            const pending = try allocator.alloc(PendingLet, blist.len);
            defer if (pending.len > 0) allocator.free(pending);
            for (blist, 0..) |b, bi| {
                if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
                for (blist[0..bi]) |pb| {
                    if (std.mem.eql(u8, pb.list[0].atom, b.list[0].atom)) return error.ParseError;
                }
                var probe_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
                defer probe_reqs.deinit(allocator);
                const prev_saw_int = env.saw_int_ref;
                env.scoped_req_nodes = &probe_reqs;
                const probe_res = lowerSExprToTransNode(ts, env, allocator, b.list[1]);
                env.scoped_req_nodes = &local_reqs;
                if (probe_res) |rn| {
                    try local_reqs.appendSlice(allocator, probe_reqs.items);
                    if (!ts.isTotalEverywhere(rn)) {
                        try local_reqs.append(allocator, rn);
                    }
                    pending[bi] = .{ .real_n = rn };
                } else |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => {
                        env.saw_int_ref = prev_saw_int;
                        if (!(try isTransBoolSExpr(env, allocator, b.list[1]))) return false;
                        pending[bi] = .{ .bool_s = b.list[1] };
                    },
                }
            }
            for (blist, pending) |b, pv| {
                switch (pv) {
                    .real_n => |rn| try env.let_stack.append(allocator, .{ .name = b.list[0].atom, .val = .{ .real_n = rn } }),
                    .bool_s => |bs| try env.let_stack.append(allocator, .{
                        .name = b.list[0].atom,
                        .val = .{ .bool_s = .{ .sx = bs, .let_depth = l_mark } },
                    }),
                }
            }
            var body_taut = false;
            const before_atoms = out_atoms.items.len;
            if (!(try collectTransDisjAtoms(ts, env, allocator, args[1], negated, out_atoms, &body_taut))) return false;
            if (local_reqs.items.len == 0) {
                if (body_taut) tautology.* = true;
            } else if (!negated) {
                for (out_atoms.items[before_atoms..]) |*at| {
                    at.req_node = try combineReqNodes(ts, at.req_node, local_reqs.items);
                }
                if (body_taut) {
                    const req_id = try combineReqNodes(ts, null, local_reqs.items);
                    try out_atoms.append(allocator, .{
                        .expr = try ts.mkConst(0.0),
                        .kind = .eq,
                        .req_node = req_id,
                    });
                }
            } else {
                // `not (Def(local_reqs) /\ body)` <=> `(not Def(local_reqs)) \/ (not body)`:
                if (body_taut) {
                    tautology.* = true;
                } else {
                    for (local_reqs.items) |rn| {
                        try appendNotDefinedTransAtoms(ts, rn, out_atoms, allocator);
                    }
                }
            }
            return true;
        }
        if ((std.mem.eql(u8, op, "or") and !negated) or (std.mem.eql(u8, op, "and") and negated)) {
            for (args) |a| {
                if (!(try collectTransDisjAtoms(ts, env, allocator, a, negated, out_atoms, tautology))) return false;
            }
            return true;
        }
        if (std.mem.eql(u8, op, "=>") and !negated and args.len == 2) {
            if (!(try collectTransDisjAtoms(ts, env, allocator, args[0], true, out_atoms, tautology))) return false;
            if (!(try collectTransDisjAtoms(ts, env, allocator, args[1], false, out_atoms, tautology))) return false;
            return true;
        }
        const base_rk: ?TransRelKind = if (std.mem.eql(u8, op, "<="))
            .le
        else if (std.mem.eql(u8, op, "<"))
            .lt
        else if (std.mem.eql(u8, op, ">="))
            .ge
        else if (std.mem.eql(u8, op, ">"))
            .gt
        else if (std.mem.eql(u8, op, "="))
            .eq
        else if (std.mem.eql(u8, op, "distinct"))
            .ne
        else
            null;
        if (base_rk) |rk0| {
            if (args.len != 2) return error.ArityMismatch;
            const rk: TransRelKind = if (!negated) rk0 else switch (rk0) {
                .le => .gt,
                .lt => .ge,
                .ge => .lt,
                .gt => .le,
                .eq => .ne,
                .ne => .eq,
            };
            var atom_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
            defer atom_reqs.deinit(allocator);
            const saved_sr = env.scoped_req_nodes;
            env.scoped_req_nodes = &atom_reqs;
            defer env.scoped_req_nodes = saved_sr;

            const lhs = lowerSExprToTransNode(ts, env, allocator, args[0]) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
            const rhs = lowerSExprToTransNode(ts, env, allocator, args[1]) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
            const is_negated_pred = (negated != (rk0 == .ne));
            if (is_negated_pred) {
                try appendNotDefinedTransAtoms(ts, lhs, out_atoms, allocator);
                try appendNotDefinedTransAtoms(ts, rhs, out_atoms, allocator);
                for (atom_reqs.items) |rn| {
                    try appendNotDefinedTransAtoms(ts, rn, out_atoms, allocator);
                }
            }
            var at = try buildTransAtomKind(ts, lhs, rk, rhs);
            if (atom_reqs.items.len > 0) {
                at.req_node = try combineReqNodes(ts, at.req_node, atom_reqs.items);
            }
            try out_atoms.append(allocator, at);
            return true;
        }
        if (env.runner) |r| {
            if (r.defined_funs.get(op)) |df_idx| {
                const df = r.defined_fun_list.items[df_idx];
                if (df.ret_sort == .bool_ and args.len == df.params.len) {
                    var all_real = true;
                    for (df.param_sorts) |ps| if (ps != .real) {
                        all_real = false;
                        break;
                    };
                    if (all_real) {
                        var local_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
                        defer local_reqs.deinit(allocator);
                        const saved_sr = env.scoped_req_nodes;
                        env.scoped_req_nodes = &local_reqs;
                        defer env.scoped_req_nodes = saved_sr;

                        const pnodes = try allocator.alloc(trans_mod.TransNodeId, args.len);
                        defer if (pnodes.len > 0) allocator.free(pnodes);
                        for (args, 0..) |ag, ai| {
                            pnodes[ai] = lowerSExprToTransNode(ts, env, allocator, ag) catch |err| switch (err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => return false,
                            };
                            if (!ts.isTotalEverywhere(pnodes[ai])) {
                                try local_reqs.append(allocator, pnodes[ai]);
                            }
                        }
                        const saved_let = env.let_stack;
                        env.let_stack = .empty;
                        defer {
                            env.let_stack.deinit(allocator);
                            env.let_stack = saved_let;
                        }
                        for (df.params, pnodes) |pnm, pn| {
                            try env.let_stack.append(allocator, .{ .name = pnm, .val = .{ .real_n = pn } });
                        }
                        var body_sx = try df.body.toBorrowed(allocator);
                        defer body_sx.deinit(allocator);
                        var body_taut = false;
                        const before_atoms = out_atoms.items.len;
                        if (!(try collectTransDisjAtoms(ts, env, allocator, body_sx, negated, out_atoms, &body_taut))) return false;
                        if (local_reqs.items.len == 0) {
                            if (body_taut) tautology.* = true;
                        } else if (!negated) {
                            for (out_atoms.items[before_atoms..]) |*at| {
                                at.req_node = try combineReqNodes(ts, at.req_node, local_reqs.items);
                            }
                            if (body_taut) {
                                const req_id = try combineReqNodes(ts, null, local_reqs.items);
                                try out_atoms.append(allocator, .{
                                    .expr = try ts.mkConst(0.0),
                                    .kind = .eq,
                                    .req_node = req_id,
                                });
                            }
                        } else {
                            if (body_taut) {
                                tautology.* = true;
                            } else {
                                for (local_reqs.items) |rn| {
                                    try appendNotDefinedTransAtoms(ts, rn, out_atoms, allocator);
                                }
                            }
                        }
                        return true;
                    }
                }
            }
        }
        return false;
    }

    fn lowerAssertSExprToTransPolarity(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        raw_sx: SExpr,
        negated: bool,
    ) SmtLibError!bool {
        const sx = stripTransSExprAnnotations(raw_sx);
        if (sx == .atom) {
            if (std.mem.eql(u8, sx.atom, "true")) {
                if (negated) try ts.addClause(&.{});
                return true;
            }
            if (std.mem.eql(u8, sx.atom, "false")) {
                if (!negated) try ts.addClause(&.{});
                return true;
            }
            var li = env.let_stack.items.len;
            while (li > 0) {
                li -= 1;
                if (std.mem.eql(u8, env.let_stack.items[li].name, sx.atom)) {
                    switch (env.let_stack.items[li].val) {
                        .real_n => return false,
                        .bool_s => |bs| {
                            const saved_let = env.let_stack;
                            env.let_stack = .empty;
                            defer {
                                env.let_stack.deinit(allocator);
                                env.let_stack = saved_let;
                            }
                            try env.let_stack.appendSlice(allocator, saved_let.items[0..bs.let_depth]);
                            return lowerAssertSExprToTransPolarity(ts, env, allocator, bs.sx, negated);
                        },
                    }
                }
            }
            if (env.runner) |r| {
                if (r.defined_funs.get(sx.atom)) |df_idx| {
                    const df = r.defined_fun_list.items[df_idx];
                    if (df.params.len == 0 and df.ret_sort == .bool_) {
                        const saved_let = env.let_stack;
                        env.let_stack = .empty;
                        defer {
                            env.let_stack.deinit(allocator);
                            env.let_stack = saved_let;
                        }
                        var body_sx = try df.body.toBorrowed(allocator);
                        defer body_sx.deinit(allocator);
                        return lowerAssertSExprToTransPolarity(ts, env, allocator, body_sx, negated);
                    }
                }
            }
            return false;
        }
        if (sx != .list or sx.list.len == 0 or sx.list[0] != .atom) return false;
        const op = sx.list[0].atom;
        const args = sx.list[1..];
        if (std.mem.eql(u8, op, "not")) {
            if (args.len != 1) return error.ArityMismatch;
            return lowerAssertSExprToTransPolarity(ts, env, allocator, args[0], !negated);
        }
        if (std.mem.eql(u8, op, "let") and !negated) {
            if (args.len != 2 or args[0] != .list) return error.ParseError;
            const blist = args[0].list;
            const l_mark = env.let_stack.items.len;
            defer env.let_stack.shrinkRetainingCapacity(l_mark);

            var pending_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
            defer pending_reqs.deinit(allocator);
            const PendingLet = union(enum) { real_n: trans_mod.TransNodeId, bool_s: SExpr };
            const pending = try allocator.alloc(PendingLet, blist.len);
            defer if (pending.len > 0) allocator.free(pending);
            for (blist, 0..) |b, bi| {
                if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
                for (blist[0..bi]) |pb| {
                    if (std.mem.eql(u8, pb.list[0].atom, b.list[0].atom)) return error.ParseError;
                }
                var probe_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
                defer probe_reqs.deinit(allocator);
                const saved_sr = env.scoped_req_nodes;
                const prev_saw_int = env.saw_int_ref;
                env.scoped_req_nodes = &probe_reqs;
                const probe_res = lowerSExprToTransNode(ts, env, allocator, b.list[1]);
                env.scoped_req_nodes = saved_sr;
                if (probe_res) |rn| {
                    try pending_reqs.appendSlice(allocator, probe_reqs.items);
                    if (!ts.isTotalEverywhere(rn)) {
                        try pending_reqs.append(allocator, rn);
                    }
                    pending[bi] = .{ .real_n = rn };
                } else |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => {
                        env.saw_int_ref = prev_saw_int;
                        if (!(try isTransBoolSExpr(env, allocator, b.list[1]))) return false;
                        pending[bi] = .{ .bool_s = b.list[1] };
                    },
                }
            }
            for (pending_reqs.items) |prn| try ts.addRequiredDefinedNode(prn);
            for (blist, pending) |b, pv| {
                switch (pv) {
                    .real_n => |rn| try env.let_stack.append(allocator, .{ .name = b.list[0].atom, .val = .{ .real_n = rn } }),
                    .bool_s => |bs| try env.let_stack.append(allocator, .{
                        .name = b.list[0].atom,
                        .val = .{ .bool_s = .{ .sx = bs, .let_depth = l_mark } },
                    }),
                }
            }
            return lowerAssertSExprToTransPolarity(ts, env, allocator, args[1], negated);
        }
        if ((std.mem.eql(u8, op, "and") and !negated) or (std.mem.eql(u8, op, "or") and negated)) {
            for (args) |a| {
                if (!(try lowerAssertSExprToTransPolarity(ts, env, allocator, a, negated))) return false;
            }
            return true;
        }
        if (std.mem.eql(u8, op, "=>") and negated and args.len == 2) {
            if (!(try lowerAssertSExprToTransPolarity(ts, env, allocator, args[0], false))) return false;
            if (!(try lowerAssertSExprToTransPolarity(ts, env, allocator, args[1], true))) return false;
            return true;
        }
        if (!negated) {
            if (env.runner) |r| {
                if (r.defined_funs.get(op)) |df_idx| {
                    const df = r.defined_fun_list.items[df_idx];
                    if (df.ret_sort == .bool_ and args.len == df.params.len) {
                        var all_real = true;
                        for (df.param_sorts) |ps| if (ps != .real) {
                            all_real = false;
                            break;
                        };
                        if (all_real) {
                            const pnodes = try allocator.alloc(trans_mod.TransNodeId, args.len);
                            defer if (pnodes.len > 0) allocator.free(pnodes);
                            for (args, 0..) |ag, ai| {
                                pnodes[ai] = lowerSExprToTransNode(ts, env, allocator, ag) catch |err| switch (err) {
                                    error.OutOfMemory => return error.OutOfMemory,
                                    else => return false,
                                };
                                if (!ts.isTotalEverywhere(pnodes[ai])) {
                                    try ts.addRequiredDefinedNode(pnodes[ai]);
                                }
                            }
                            const saved_let = env.let_stack;
                            env.let_stack = .empty;
                            defer {
                                env.let_stack.deinit(allocator);
                                env.let_stack = saved_let;
                            }
                            for (df.params, pnodes) |pnm, pn| {
                                try env.let_stack.append(allocator, .{ .name = pnm, .val = .{ .real_n = pn } });
                            }
                            var body_sx = try df.body.toBorrowed(allocator);
                            defer body_sx.deinit(allocator);
                            return lowerAssertSExprToTransPolarity(ts, env, allocator, body_sx, false);
                        }
                    }
                }
            }
        }
        var disj_atoms: std.ArrayList(trans_mod.TransAtom) = .empty;
        defer disj_atoms.deinit(allocator);
        var taut = false;
        if (try collectTransDisjAtoms(ts, env, allocator, sx, negated, &disj_atoms, &taut)) {
            if (!taut) try ts.addClause(disj_atoms.items);
            return true;
        }
        return false;
    }

    fn lowerAssertSExprToTrans(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        sx: SExpr,
    ) SmtLibError!bool {
        return lowerAssertSExprToTransPolarity(ts, env, allocator, sx, false);
    }

    fn isNamedLabelActive(self: *const SmtLibRunner, lbl: []const u8) bool {
        for (self.named_assertions.items) |na| {
            if (std.mem.eql(u8, na.name, lbl)) return na.tracked_in_core;
        }
        return true;
    }

    /// Lowers a target/objective `SExpr` into a `TransNodeId` while keeping objective-local partial
    /// `let`/`define-fun` definedness obligations scoped to `target_node` (`target_node + 0.0 * rn`)
    /// rather than leaking them into global constraint feasibility (`ts.required_defined_nodes`)!
    fn lowerTargetSExprToTransNode(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        esx: SExpr,
    ) SmtLibError!trans_mod.TransNodeId {
        var target_reqs: std.ArrayList(trans_mod.TransNodeId) = .empty;
        defer target_reqs.deinit(allocator);
        const saved_sr = env.scoped_req_nodes;
        env.scoped_req_nodes = &target_reqs;
        defer env.scoped_req_nodes = saved_sr;

        var target_node = try lowerSExprToTransNode(ts, env, allocator, esx);
        if (target_reqs.items.len > 0) {
            const zero_node = try ts.mkConst(0.0);
            for (target_reqs.items, 0..) |rn, i| {
                if (rn == target_node) continue;
                var dup = false;
                for (target_reqs.items[0..i]) |prev| {
                    if (prev == rn) {
                        dup = true;
                        break;
                    }
                }
                if (dup) continue;
                const z_rn = try ts.mkBinary(.mul, zero_node, rn);
                target_node = try ts.mkBinary(.add, target_node, z_rn);
            }
        }
        return target_node;
    }

    /// Rigorously encloses `expr_src` over all active assertions in `self` using directed-rounding
    /// Taylor-Model / Chebyshev enclosures (`TransSolver.encloseBound`) and checks `[enc.lo, enc.hi] subseteq [lo_bound, hi_bound]`.
    pub fn checkTranscendentalBound(
        self: *SmtLibRunner,
        expr_src: []const u8,
        lo_bound: f64,
        hi_bound: f64,
        out_lo: ?*f64,
        out_hi: ?*f64,
    ) SmtLibError!trans_mod.BoundCheckResult {
        try self.flushRetiredAssumptionGuards();
        if (std.math.isNan(lo_bound) or std.math.isNan(hi_bound) or lo_bound > hi_bound) {
            return error.InvalidConstraint;
        }
        var ts = trans_mod.TransSolver.init(self.allocator);
        defer ts.deinit();

        var env: TransAstEnv = .{ .runner = self };
        defer env.deinit(self.allocator);

        for (self.fun_list.items) |decl| {
            if (decl.arg_sorts.len == 0 and (decl.ret_sort == .real or decl.ret_sort == .int)) {
                const tv = try ts.addVar(decl.name, trans_mod.RealInterval.entire);
                const vn = try ts.mkVar(tv);
                try env.names.put(self.allocator, decl.name, vn);
                if (decl.ret_sort == .int) {
                    try env.int_names.put(self.allocator, decl.name, {});
                }
            }
        }

        var ep = Parser{ .src = expr_src };
        const esx_val = (try ep.parseNext(self.allocator)) orelse return error.ParseError;
        var esx = esx_val;
        defer esx.deinit(self.allocator);
        if ((try ep.parseNext(self.allocator))) |extra_val| {
            var extra = extra_val;
            extra.deinit(self.allocator);
            return error.ParseError;
        }
        const target_node = try lowerTargetSExprToTransNode(&ts, &env, self.allocator, esx);

        if (self.smt.sat.unsat_at_root) {
            if (out_lo) |pl| pl.* = std.math.inf(f64);
            if (out_hi) |ph| ph.* = -std.math.inf(f64);
            return .{ .proved = true, .enclosure = trans_mod.RealInterval.empty_set };
        }

        // Lower all active assertions in `self.replay_log` (failing closed if any active assertion cannot be lowered!):
        var had_unlowered = env.saw_int_ref;
        for (self.replay_log.items) |entry| {
            if (!entry.is_assert) continue;
            if (entry.named_label) |lbl| {
                if (!self.isNamedLabelActive(lbl)) continue;
            }
            var ap = Parser{ .src = entry.text };
            const asx_opt = try ap.parseNext(self.allocator);
            if (asx_opt) |asx_val| {
                var asx = asx_val;
                defer asx.deinit(self.allocator);
                const ok = lowerAssertSExprToTrans(&ts, &env, self.allocator, asx) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => false,
                };
                if (!ok) had_unlowered = true;
            }
        }
        if (env.saw_int_ref) had_unlowered = true;
        if (had_unlowered) {
            var named_assumps: std.ArrayList(sat.Lit) = .empty;
            defer named_assumps.deinit(self.allocator);
            for (self.named_assertions.items) |na| {
                if (na.tracked_in_core) try named_assumps.append(self.allocator, na.lit);
            }
            if ((try self.runCheckSatRaw(named_assumps.items)) == .unsat) {
                if (out_lo) |pl| pl.* = std.math.inf(f64);
                if (out_hi) |ph| ph.* = -std.math.inf(f64);
                return .{ .proved = true, .enclosure = trans_mod.RealInterval.empty_set };
            }
            return error.UnsupportedTerm;
        }

        const bres = ts.encloseBound(target_node, lo_bound, hi_bound, 256) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.InvalidConstraint,
        };
        if (out_lo) |pl| pl.* = bres.enclosure.lo;
        if (out_hi) |ph| ph.* = bres.enclosure.hi;
        return bres;
    }

    fn populateNraModelFromTransWitness(self: *SmtLibRunner, witness: []const f64) Allocator.Error!void {
        const n = self.nra_solver.vars.items.len;
        if (n == 0) return;

        const nm = try self.allocator.alloc(f64, n);
        errdefer self.allocator.free(nm);
        @memset(nm, 0.0);

        const is_primary = try self.allocator.alloc(bool, n);
        defer self.allocator.free(is_primary);
        @memset(is_primary, false);

        var w_idx: usize = 0;
        for (self.fun_list.items) |decl| {
            if (decl.arg_sorts.len == 0 and (decl.ret_sort == .real or decl.ret_sort == .int)) {
                const w_val: f64 = if (w_idx < witness.len) witness[w_idx] else 0.0;
                w_idx += 1;
                if (decl.ret_sort == .real) {
                    if (decl.const_real_var) |rv| {
                        if (rv < n) {
                            nm[rv] = w_val;
                            is_primary[rv] = true;
                        }
                    }
                }
            }
        }

        // Evaluate derived `nra_solver` variables (`trans_defs`, `div_defs`, `prods`, and `realToVar` affine eqs) in topological order:
        const aff_iq_idx = try self.allocator.alloc(?usize, n);
        defer self.allocator.free(aff_iq_idx);
        @memset(aff_iq_idx, null);
        var iq_i: usize = 0;
        while (iq_i + 1 < self.nra_solver.ineqs.items.len) : (iq_i += 1) {
            const iq1 = self.nra_solver.ineqs.items[iq_i];
            const iq2 = self.nra_solver.ineqs.items[iq_i + 1];
            if (iq1.terms.len >= 1 and iq1.terms.len == iq2.terms.len and
                @abs(iq1.rhs + iq2.rhs) <= 1e-12 and @abs(iq1.terms[0].coeff - 1.0) <= 1e-12)
            {
                const def_v = iq1.terms[0].var_id;
                if (def_v < n and !is_primary[def_v] and aff_iq_idx[def_v] == null) {
                    var valid_dag = true;
                    for (iq1.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or @abs(t1.coeff + t2.coeff) > 1e-12) {
                            valid_dag = false;
                            break;
                        }
                    }
                    for (iq1.terms[1..]) |t| {
                        if (t.var_id >= def_v) {
                            valid_dag = false;
                            break;
                        }
                    }
                    if (valid_dag) {
                        aff_iq_idx[def_v] = iq_i;
                        iq_i += 1;
                    }
                }
            }
        }

        for (0..n) |v_usize| {
            if (is_primary[v_usize]) continue;
            const vid: u32 = @intCast(v_usize);
            if (aff_iq_idx[v_usize]) |ai| {
                const iq = self.nra_solver.ineqs.items[ai];
                var sum: f64 = iq.rhs;
                for (iq.terms[1..]) |t| sum -= t.coeff * nm[t.var_id];
                nm[v_usize] = sum;
            } else {
                // Temporarily expose `nm[0..v_usize]` so `evalNraModelVar` resolves `trans_defs`/`div_defs`/`prods` at `vid`:
                nm[v_usize] = self.evalNraModelVar(nm[0..v_usize], vid);
            }
        }

        if (self.last_nra_model) |old_m| self.allocator.free(old_m);
        self.last_nra_model = nm;
    }

    /// Global Transcendental Optimization (`OMT_TRANS`) with tri-state `OptStatus` (`sat` / `unsat` / `unknown`).
    pub fn optimizeTranscendental(
        self: *SmtLibRunner,
        expr_src: []const u8,
        direction: trans_mod.OptDirection,
        out_lo: ?*f64,
        out_hi: ?*f64,
    ) SmtLibError!trans_mod.OptTransResult {
        try self.flushRetiredAssumptionGuards();
        var named_assumps: std.ArrayList(sat.Lit) = .empty;
        defer named_assumps.deinit(self.allocator);
        for (self.named_assertions.items) |na| {
            if (na.tracked_in_core) try named_assumps.append(self.allocator, na.lit);
        }
        return self.optimizeTranscendentalInternal(expr_src, direction, named_assumps.items, &.{}, out_lo, out_hi);
    }

    fn optimizeTranscendentalInternal(
        self: *SmtLibRunner,
        expr_src: []const u8,
        direction: trans_mod.OptDirection,
        all_smt_assumps: []const sat.Lit,
        extra_assumption_sexprs: []const SExpr,
        out_lo: ?*f64,
        out_hi: ?*f64,
    ) SmtLibError!trans_mod.OptTransResult {
        var ts = trans_mod.TransSolver.init(self.allocator);
        defer ts.deinit();

        var env: TransAstEnv = .{ .runner = self };
        defer env.deinit(self.allocator);

        for (self.fun_list.items) |decl| {
            if (decl.arg_sorts.len == 0 and (decl.ret_sort == .real or decl.ret_sort == .int)) {
                const tv = try ts.addVar(decl.name, trans_mod.RealInterval.entire);
                const vn = try ts.mkVar(tv);
                try env.names.put(self.allocator, decl.name, vn);
                if (decl.ret_sort == .int) {
                    try env.int_names.put(self.allocator, decl.name, {});
                }
            }
        }

        var ep = Parser{ .src = expr_src };
        const esx_val = (try ep.parseNext(self.allocator)) orelse return error.ParseError;
        var esx = esx_val;
        defer esx.deinit(self.allocator);
        if ((try ep.parseNext(self.allocator))) |extra_val| {
            var extra = extra_val;
            extra.deinit(self.allocator);
            return error.ParseError;
        }
        const target_node = try lowerTargetSExprToTransNode(&ts, &env, self.allocator, esx);

        if (self.smt.sat.unsat_at_root) {
            return .{ .status = .unsat, .feasible = false, .opt_bounds = trans_mod.RealInterval.empty_set };
        }

        var had_unlowered = env.saw_int_ref;
        for (self.replay_log.items) |entry| {
            if (!entry.is_assert) continue;
            if (entry.named_label) |lbl| {
                if (!self.isNamedLabelActive(lbl)) continue;
            }
            var ap = Parser{ .src = entry.text };
            const asx_opt = try ap.parseNext(self.allocator);
            if (asx_opt) |asx_val| {
                var asx = asx_val;
                defer asx.deinit(self.allocator);
                const ok = lowerAssertSExprToTrans(&ts, &env, self.allocator, asx) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => false,
                };
                if (!ok) had_unlowered = true;
            }
        }
        for (extra_assumption_sexprs) |esx_a| {
            const ok = lowerAssertSExprToTrans(&ts, &env, self.allocator, esx_a) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => false,
            };
            if (!ok) had_unlowered = true;
        }
        if (env.saw_int_ref) had_unlowered = true;

        if (had_unlowered) {
            const base_res = try self.runCheckSatRaw(all_smt_assumps);
            if (base_res == .unsat) {
                return .{ .status = .unsat, .feasible = false, .opt_bounds = trans_mod.RealInterval.empty_set };
            }
            // Active non-Real/unlowered constraints remain -> fail closed to `.unknown` instead of dropping constraints!
            return .{
                .status = .unknown,
                .feasible = false,
                .incomplete = true,
                .opt_bounds = trans_mod.RealInterval.entire,
            };
        }

        const ores = ts.optimize(target_node, direction, 512, 1.0e-6) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.InvalidConstraint,
        };
        if (ores.status == .sat) {
            if (out_lo) |pl| pl.* = ores.opt_bounds.lo;
            if (out_hi) |ph| ph.* = ores.opt_bounds.hi;
        }
        return ores;
    }

    fn tryCollectGuardConjunctLits(self: *SmtLibRunner, sx: SExpr, out: *std.ArrayList(sat.Lit)) SmtLibError!bool {
        if (sx == .list and sx.list.len > 0 and sx.list[0] == .atom) {
            const op = sx.list[0].atom;
            const args = sx.list[1..];
            if (std.mem.eql(u8, op, "and")) {
                for (args) |a| {
                    if (!(try self.tryCollectGuardConjunctLits(a, out))) return false;
                }
                return true;
            }
            if (std.mem.eql(u8, op, "not") and args.len == 1) {
                const sub_start = out.items.len;
                if ((try self.tryCollectGuardConjunctLits(args[0], out)) and out.items.len == sub_start + 1) {
                    out.items[sub_start] = sat.neg(out.items[sub_start]);
                    return true;
                }
                out.shrinkRetainingCapacity(sub_start);
            }
            if (std.mem.eql(u8, op, "=") and args.len == 2) {
                var va = try self.evalTerm(args[0]);
                defer va.deinit(self.allocator);
                var vb = try self.evalTerm(args[1]);
                defer vb.deinit(self.allocator);
                if (va == .int and vb == .int and va.int.def_lit == null and vb.int.def_lit == null) {
                    var diff = try va.int.clone(self.allocator);
                    defer diff.deinit(self.allocator);
                    try diff.addScaled(self.allocator, &vb.int, -1);
                    const rhs = expr.checkedSub(0, diff.constant) orelse return error.Overflow;
                    try out.append(self.allocator, try self.smt.mkLiaLe(diff.terms.items, rhs));
                    try out.append(self.allocator, try self.smt.mkLiaGe(diff.terms.items, rhs));
                    return true;
                }
                const eq_lit = try self.evalEqPair(&va, &vb);
                try out.append(self.allocator, eq_lit);
                return true;
            }
        }
        const before_cl = self.smt.sat.clauses.items.len;
        const lit = try self.evalBool(sx);
        try out.append(self.allocator, lit);
        return self.smt.sat.clauses.items.len == before_cl;
    }

    /// Zero-copy batch incremental guard checker (`lemma_solver_check_batch`):
    /// Evaluates `guard_exprs[0..N]` against the current `push`/`pop` assertion state, pinning
    /// warm `inc_lia_tab` + 4-model integer cache + `BvPropSolver` ONCE across the entire batch!
    pub fn checkBatchGuards(
        self: *SmtLibRunner,
        guard_exprs: []const []const u8,
        out_results: []smt_mod.SolveResult,
    ) SmtLibError!void {
        if (guard_exprs.len != out_results.len) return error.ArityMismatch;
        const n = guard_exprs.len;
        if (n == 0) return;

        try self.flushRetiredAssumptionGuards();
        self.smt.backtrackToRoot();
        const base_clauses_len = self.smt.sat.clauses.items.len;
        const saved_scopes = self.smt.sat.scope_lits.items.len;

        var flat_lits: std.ArrayList(sat.Lit) = .empty;
        defer flat_lits.deinit(self.allocator);
        const offsets = try self.allocator.alloc(usize, n + 1);
        defer self.allocator.free(offsets);
        const fast_eligible = try self.allocator.alloc(bool, n);
        defer self.allocator.free(fast_eligible);
        const fallback_single = try self.allocator.alloc(sat.Lit, n);
        defer self.allocator.free(fallback_single);

        // Temporarily unscope while creating pure guard atoms/Tseitin definitions so guard literals
        // never permanently pollute the active scope!
        self.smt.sat.scope_lits.items.len = 0;
        {
            defer self.smt.sat.scope_lits.items.len = saved_scopes;
            for (guard_exprs, 0..) |gsrc, i| {
                var p = Parser{ .src = gsrc };
                const sx_val = (try p.parseNext(self.allocator)) orelse return error.ParseError;
                var sx = sx_val;
                defer sx.deinit(self.allocator);
                if ((try p.parseNext(self.allocator))) |extra_val| {
                    var extra = extra_val;
                    extra.deinit(self.allocator);
                    return error.ParseError;
                }
                if (isTopCommandKeyword(if (sx == .list and sx.list.len > 0 and sx.list[0] == .atom) sx.list[0].atom else "")) {
                    return error.UnsupportedCommand;
                }
                offsets[i] = flat_lits.items.len;
                const ok_conj = try self.tryCollectGuardConjunctLits(sx, &flat_lits);
                fast_eligible[i] = ok_conj;
                if (!ok_conj) {
                    if (flat_lits.items.len == offsets[i] + 1) {
                        fallback_single[i] = flat_lits.items[offsets[i]];
                    } else {
                        fallback_single[i] = try self.evalBool(sx);
                    }
                } else {
                    fallback_single[i] = 0;
                }
            }
            offsets[n] = flat_lits.items.len;
        }

        const conj_slices = try self.allocator.alloc([]const sat.Lit, n);
        defer self.allocator.free(conj_slices);
        const resolved = try self.allocator.alloc(bool, n);
        defer self.allocator.free(resolved);
        @memset(resolved, false);

        for (0..n) |i| {
            conj_slices[i] = if (fast_eligible[i]) flat_lits.items[offsets[i]..offsets[i + 1]] else &.{};
        }

        // Run pinned `inc_lia_tab` + 4-model ring + `BvPropSolver` batch pass if no global FP/NRA state is active:
        if (self.fp_engine.atoms.items.len == 0 and self.fp_engine.var_nodes.items.len == 0 and
            !self.hasNraState() and self.objectives.items.len == 0 and
            self.soft_clauses.items.len == 0)
        {
            var named_active = false;
            for (self.named_assertions.items) |na| if (na.tracked_in_core) {
                named_active = true;
                break;
            };
            if (!named_active) {
                try self.smt.tryBatchCheckPinnedGuards(base_clauses_len, fast_eligible, conj_slices, out_results, resolved);
            }
        }

        // Exact fallback for any unresolved guard (`disjunctions, fractional integer cuts, BV SAT, FP, NRA, UF, Arrays`):
        var assumps_buf: std.ArrayList(sat.Lit) = .empty;
        defer assumps_buf.deinit(self.allocator);
        for (0..n) |i| {
            if (resolved[i]) continue;
            assumps_buf.clearRetainingCapacity();
            for (self.named_assertions.items) |na| {
                if (na.tracked_in_core) try assumps_buf.append(self.allocator, na.lit);
            }
            if (fast_eligible[i]) {
                try assumps_buf.appendSlice(self.allocator, conj_slices[i]);
            } else {
                try assumps_buf.append(self.allocator, fallback_single[i]);
            }
            out_results[i] = try self.runCheckSatRaw(assumps_buf.items);
        }
        self.last_result = out_results[n - 1];
    }

    // --- Parallel Multi-Thread Batch Guard Engine (`v1.7.0`) ---

    const SmallGuardLin = struct {
        terms: [12]lia_mod.Term = undefined,
        len: u8 = 0,
        constant: i128 = 0,

        fn addTerm(self: *SmallGuardLin, vid: u32, coeff: i128) bool {
            if (coeff == 0) return true;
            for (0..self.len) |i| {
                if (self.terms[i].var_id == vid) {
                    const nc = expr.checkedAdd(self.terms[i].coeff, coeff) orelse return false;
                    if (nc == 0) {
                        var j = i;
                        while (j + 1 < self.len) : (j += 1) self.terms[j] = self.terms[j + 1];
                        self.len -= 1;
                    } else {
                        self.terms[i].coeff = nc;
                    }
                    return true;
                }
            }
            if (self.len >= 12) return false;
            var ins: usize = self.len;
            while (ins > 0 and self.terms[ins - 1].var_id > vid) : (ins -= 1) {
                self.terms[ins] = self.terms[ins - 1];
            }
            self.terms[ins] = .{ .var_id = vid, .coeff = coeff };
            self.len += 1;
            return true;
        }

        fn addScaled(self: *SmallGuardLin, other: *const SmallGuardLin, scale: i128) bool {
            if (scale == 0) return true;
            const c_prod = expr.checkedMul(other.constant, scale) orelse return false;
            self.constant = expr.checkedAdd(self.constant, c_prod) orelse return false;
            for (other.terms[0..other.len]) |t| {
                const tc = expr.checkedMul(t.coeff, scale) orelse return false;
                if (!self.addTerm(t.var_id, tc)) return false;
            }
            return true;
        }
    };

    const SmallGuardIneq = struct {
        terms: [12]lia_mod.Term = undefined,
        len: u8 = 0,
        rhs: i128 = 0,
    };

    const SmallGuardConj = struct {
        ineqs: [16]SmallGuardIneq = undefined,
        len: u8 = 0,

        fn pushLeZero(self: *SmallGuardConj, lin: *const SmallGuardLin) bool {
            if (self.len >= 16) return false;
            const rhs = expr.checkedSub(0, lin.constant) orelse return false;
            var iq: SmallGuardIneq = .{ .len = lin.len, .rhs = rhs };
            for (0..lin.len) |i| iq.terms[i] = lin.terms[i];
            self.ineqs[self.len] = iq;
            self.len += 1;
            return true;
        }
    };

    const FastTok = union(enum) {
        lparen,
        rparen,
        atom: []const u8,
        eof,
        invalid,
    };

    const FastGuardLexer = struct {
        src: []const u8,
        pos: usize = 0,

        fn skipWs(self: *FastGuardLexer) void {
            while (self.pos < self.src.len) {
                const c = self.src[self.pos];
                if (c == ' ' or c == '\t' or c == '\n' or c == '\r') {
                    self.pos += 1;
                } else if (c == ';') {
                    while (self.pos < self.src.len and self.src[self.pos] != '\n') self.pos += 1;
                } else break;
            }
        }

        fn next(self: *FastGuardLexer) FastTok {
            self.skipWs();
            if (self.pos >= self.src.len) return .eof;
            const c = self.src[self.pos];
            if (c == '(') {
                self.pos += 1;
                return .lparen;
            }
            if (c == ')') {
                self.pos += 1;
                return .rparen;
            }
            if (c == '"' or c == '|') return .invalid;
            const start = self.pos;
            while (self.pos < self.src.len) : (self.pos += 1) {
                const ch = self.src[self.pos];
                if (ch == ' ' or ch == '\t' or ch == '\n' or ch == '\r' or ch == '(' or ch == ')' or ch == ';') break;
            }
            return .{ .atom = self.src[start..self.pos] };
        }

        fn parseLin(
            self: *FastGuardLexer,
            funs: *const std.StringHashMapUnmanaged(usize),
            fun_list: []const FunDecl,
            depth: u8,
        ) ?SmallGuardLin {
            if (depth > 24) return null;
            return switch (self.next()) {
                .atom => |a| blk: {
                    if (std.fmt.parseInt(i128, a, 10)) |iv| {
                        break :blk SmallGuardLin{ .constant = iv };
                    } else |_| {}
                    const f_idx = funs.get(a) orelse break :blk null;
                    const decl = fun_list[f_idx];
                    if (decl.arg_sorts.len != 0 or decl.ret_sort != .int) break :blk null;
                    const ivar = decl.const_int_var orelse break :blk null;
                    var out: SmallGuardLin = .{};
                    if (!out.addTerm(ivar, 1)) break :blk null;
                    break :blk out;
                },
                .lparen => blk: {
                    const op_tok = self.next();
                    if (op_tok != .atom) break :blk null;
                    const op = op_tok.atom;
                    if (std.mem.eql(u8, op, "+")) {
                        var acc: SmallGuardLin = .{};
                        var argc: usize = 0;
                        while (true) {
                            self.skipWs();
                            if (self.pos < self.src.len and self.src[self.pos] == ')') {
                                self.pos += 1;
                                break;
                            }
                            const sub = self.parseLin(funs, fun_list, depth + 1) orelse break :blk null;
                            if (!acc.addScaled(&sub, 1)) break :blk null;
                            argc += 1;
                        }
                        if (argc == 0) break :blk null;
                        break :blk acc;
                    }
                    if (std.mem.eql(u8, op, "-")) {
                        const first = self.parseLin(funs, fun_list, depth + 1) orelse break :blk null;
                        self.skipWs();
                        if (self.pos < self.src.len and self.src[self.pos] == ')') {
                            self.pos += 1;
                            var neg_out: SmallGuardLin = .{};
                            if (!neg_out.addScaled(&first, -1)) break :blk null;
                            break :blk neg_out;
                        }
                        var acc = first;
                        while (true) {
                            self.skipWs();
                            if (self.pos < self.src.len and self.src[self.pos] == ')') {
                                self.pos += 1;
                                break;
                            }
                            const sub = self.parseLin(funs, fun_list, depth + 1) orelse break :blk null;
                            if (!acc.addScaled(&sub, -1)) break :blk null;
                        }
                        break :blk acc;
                    }
                    if (std.mem.eql(u8, op, "*")) {
                        var const_prod: i128 = 1;
                        var lin_part: ?SmallGuardLin = null;
                        var argc: usize = 0;
                        while (true) {
                            self.skipWs();
                            if (self.pos < self.src.len and self.src[self.pos] == ')') {
                                self.pos += 1;
                                break;
                            }
                            const sub = self.parseLin(funs, fun_list, depth + 1) orelse break :blk null;
                            argc += 1;
                            if (sub.len == 0) {
                                const_prod = expr.checkedMul(const_prod, sub.constant) orelse break :blk null;
                            } else if (lin_part == null) {
                                lin_part = sub;
                            } else {
                                break :blk null;
                            }
                        }
                        if (argc < 2) break :blk null;
                        if (lin_part) |lp| {
                            var out: SmallGuardLin = .{};
                            if (!out.addScaled(&lp, const_prod)) break :blk null;
                            break :blk out;
                        }
                        break :blk SmallGuardLin{ .constant = const_prod };
                    }
                    break :blk null;
                },
                else => null,
            };
        }

        fn parseBoolConj(
            self: *FastGuardLexer,
            funs: *const std.StringHashMapUnmanaged(usize),
            fun_list: []const FunDecl,
            negated: bool,
            out: *SmallGuardConj,
            depth: u8,
        ) bool {
            if (depth > 24) return false;
            return switch (self.next()) {
                .atom => |a| blk: {
                    if (std.mem.eql(u8, a, "true")) {
                        if (negated) {
                            const f_lin = SmallGuardLin{ .constant = 1 };
                            break :blk out.pushLeZero(&f_lin);
                        }
                        break :blk true;
                    }
                    if (std.mem.eql(u8, a, "false")) {
                        if (!negated) {
                            const f_lin = SmallGuardLin{ .constant = 1 };
                            break :blk out.pushLeZero(&f_lin);
                        }
                        break :blk true;
                    }
                    break :blk false;
                },
                .lparen => blk: {
                    const op_tok = self.next();
                    if (op_tok != .atom) break :blk false;
                    const op = op_tok.atom;
                    if (isTopCommandKeyword(op)) break :blk false;
                    if (std.mem.eql(u8, op, "not")) {
                        if (!self.parseBoolConj(funs, fun_list, !negated, out, depth + 1)) break :blk false;
                        break :blk self.next() == .rparen;
                    }
                    if (std.mem.eql(u8, op, "and") and !negated) {
                        var cnt: usize = 0;
                        while (true) {
                            self.skipWs();
                            if (self.pos < self.src.len and self.src[self.pos] == ')') {
                                self.pos += 1;
                                break;
                            }
                            if (!self.parseBoolConj(funs, fun_list, false, out, depth + 1)) break :blk false;
                            cnt += 1;
                        }
                        break :blk cnt > 0;
                    }
                    if (std.mem.eql(u8, op, "or") and negated) {
                        var cnt: usize = 0;
                        while (true) {
                            self.skipWs();
                            if (self.pos < self.src.len and self.src[self.pos] == ')') {
                                self.pos += 1;
                                break;
                            }
                            if (!self.parseBoolConj(funs, fun_list, true, out, depth + 1)) break :blk false;
                            cnt += 1;
                        }
                        break :blk cnt > 0;
                    }

                    const is_le = std.mem.eql(u8, op, "<=");
                    const is_lt = std.mem.eql(u8, op, "<");
                    const is_ge = std.mem.eql(u8, op, ">=");
                    const is_gt = std.mem.eql(u8, op, ">");
                    const is_eq = std.mem.eql(u8, op, "=");
                    const is_ne = std.mem.eql(u8, op, "distinct");
                    if (!(is_le or is_lt or is_ge or is_gt or is_eq or is_ne)) break :blk false;

                    if ((is_eq and negated) or (is_ne and !negated)) break :blk false;

                    const lhs = self.parseLin(funs, fun_list, depth + 1) orelse break :blk false;
                    const rhs = self.parseLin(funs, fun_list, depth + 1) orelse break :blk false;
                    if (self.next() != .rparen) break :blk false;

                    if ((is_eq and !negated) or (is_ne and negated)) {
                        var d1 = lhs;
                        if (!d1.addScaled(&rhs, -1)) break :blk false;
                        if (!out.pushLeZero(&d1)) break :blk false;
                        var d2 = rhs;
                        if (!d2.addScaled(&lhs, -1)) break :blk false;
                        break :blk out.pushLeZero(&d2);
                    }

                    // Normalize `<=, <, >=, >` (with `negated`) into `diff <= 0`!
                    const eff_op: enum { le, lt, ge, gt } = if (!negated)
                        (if (is_le) .le else if (is_lt) .lt else if (is_ge) .ge else .gt)
                    else
                        (if (is_le) .gt else if (is_lt) .ge else if (is_ge) .lt else .le);

                    var diff: SmallGuardLin = .{};
                    switch (eff_op) {
                        .le => {
                            diff = lhs;
                            if (!diff.addScaled(&rhs, -1)) break :blk false;
                        },
                        .lt => {
                            diff = lhs;
                            if (!diff.addScaled(&rhs, -1)) break :blk false;
                            diff.constant = expr.checkedAdd(diff.constant, 1) orelse break :blk false;
                        },
                        .ge => {
                            diff = rhs;
                            if (!diff.addScaled(&lhs, -1)) break :blk false;
                        },
                        .gt => {
                            diff = rhs;
                            if (!diff.addScaled(&lhs, -1)) break :blk false;
                            diff.constant = expr.checkedAdd(diff.constant, 1) orelse break :blk false;
                        },
                    }
                    break :blk out.pushLeZero(&diff);
                },
                else => false,
            };
        }
    };

    const WorkerSlackCache = struct {
        terms: [12]lia_mod.Term,
        len: u8,
        slack_var: u32,
    };

    const ParallelGuardWorkerCtx = struct {
        allocator: Allocator,
        funs: *const std.StringHashMapUnmanaged(usize),
        fun_list: []const FunDecl,
        base_atoms: []const smt_mod.LiaAtom,
        base_slacks: []const ?u32,
        var_lo: []const ?i128,
        var_hi: []const ?i128,
        n_vars: u32,
        guard_exprs: []const []const u8,
        chunk_lo: usize,
        chunk_hi: usize,
        base_tab: *const simplex_mod.SparseTableau,
        seed_model: ?[]const i128 = null,
        tab_opt: ?simplex_mod.SparseTableau = null,
        cand_scratch: []i128 = &.{},
        model_ring: [8][]i128 = .{ &.{}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{}, &.{} },
        ring_cnt: usize = 0,
        ring_wr: usize = 0,
        slacks: std.ArrayList(WorkerSlackCache) = .empty,
        out_results: []smt_mod.SolveResult,
        resolved: []bool,
        had_oom: bool = false,

        fn deinit(self: *ParallelGuardWorkerCtx) void {
            for (self.model_ring[0..self.ring_cnt]) |mr| {
                if (mr.len > 0) self.allocator.free(mr);
            }
            self.ring_cnt = 0;
            if (self.cand_scratch.len > 0) {
                self.allocator.free(self.cand_scratch);
                self.cand_scratch = &.{};
            }
            self.slacks.deinit(self.allocator);
            self.slacks = .empty;
            if (self.tab_opt) |*t| {
                t.deinit();
                self.tab_opt = null;
            }
        }
    };

    fn searchWorkerWarmBb(
        alloc: Allocator,
        t: *simplex_mod.SparseTableau,
        nv: u32,
        cand_out: []i128,
        depth: u8,
    ) Allocator.Error!enum { found_int, proved_unsat, inconclusive } {
        var frac_v: ?u32 = null;
        for (0..nv) |vi| {
            if (t.vals.items[vi].den != 1) {
                frac_v = @intCast(vi);
                break;
            }
        }
        if (frac_v == null) {
            for (0..t.total_vars) |tv| {
                const val = t.vals.items[tv];
                if (t.lo.items[tv]) |lb| if (val.cmp(simplex_mod.Rat.fromInt(lb.val)) == .lt) return .inconclusive;
                if (t.hi.items[tv]) |ub| if (val.cmp(simplex_mod.Rat.fromInt(ub.val)) == .gt) return .inconclusive;
            }
            for (0..nv) |vi| cand_out[vi] = t.vals.items[vi].num;
            return .found_int;
        }
        if (depth == 0) return .inconclusive;
        const fv = frac_v.?;
        const rv = t.vals.items[fv];
        const fl = @divFloor(rv.num, rv.den);
        const cl = expr.checkedAdd(fl, 1) orelse return .inconclusive;
        var both_unsat = true;
        for ([_]struct { is_ub: bool, bnd: i128 }{ .{ .is_ub = false, .bnd = cl }, .{ .is_ub = true, .bnd = fl } }) |br| {
            const um = t.undo.items.len;
            defer t.popBoundsTo(um);
            if (t.pushBound(fv, br.is_ub, br.bnd, 0) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    both_unsat = false;
                    continue;
                },
            }) |fw| {
                alloc.free(fw);
                continue;
            }
            const chk = t.checkFeasible(512) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    both_unsat = false;
                    continue;
                },
            };
            switch (chk) {
                .unsat => |fw| alloc.free(fw),
                .feasible => switch (try searchWorkerWarmBb(alloc, t, nv, cand_out, depth - 1)) {
                    .found_int => return .found_int,
                    .proved_unsat => {},
                    .inconclusive => both_unsat = false,
                },
            }
        }
        return if (both_unsat) .proved_unsat else .inconclusive;
    }

    fn runParallelGuardWorker(ctx: *ParallelGuardWorkerCtx) void {
        defer ctx.deinit();
        var gi = ctx.chunk_lo;
        while (gi < ctx.chunk_hi) : (gi += 1) {
            var lex = FastGuardLexer{ .src = ctx.guard_exprs[gi] };
            var conj: SmallGuardConj = .{};
            if (!lex.parseBoolConj(ctx.funs, ctx.fun_list, false, &conj, 0)) continue;
            if (lex.next() != .eof) continue;

            if (conj.len == 0) {
                if (ctx.seed_model != null or ctx.ring_cnt > 0 or ctx.n_vars == 0) {
                    ctx.out_results[gi] = .sat;
                    ctx.resolved[gi] = true;
                }
                continue;
            }

            // Check 1 (`~15 ns`): Constant + FBBT Implied Box Interval Filter (`box UNSAT => polytope UNSAT`)!
            var box_unsat = false;
            for (conj.ineqs[0..conj.len]) |*iq| {
                if (iq.len == 0) {
                    if (iq.rhs < 0) {
                        box_unsat = true;
                        break;
                    }
                    continue;
                }
                var min_lhs: i128 = 0;
                var can_min = true;
                for (iq.terms[0..iq.len]) |t| {
                    const b_opt = if (t.coeff > 0)
                        (if (t.var_id < ctx.var_lo.len) ctx.var_lo[t.var_id] else null)
                    else
                        (if (t.var_id < ctx.var_hi.len) ctx.var_hi[t.var_id] else null);
                    const bv_val = b_opt orelse {
                        can_min = false;
                        break;
                    };
                    const prod = expr.checkedMul(t.coeff, bv_val) orelse {
                        can_min = false;
                        break;
                    };
                    min_lhs = expr.checkedAdd(min_lhs, prod) orelse {
                        can_min = false;
                        break;
                    };
                }
                if (can_min and min_lhs > iq.rhs) {
                    box_unsat = true;
                    break;
                }
            }
            if (box_unsat) {
                ctx.out_results[gi] = .unsat;
                ctx.resolved[gi] = true;
                continue;
            }

            // Check 2 (`~20 ns`): Zero-Copy Seed Model + 8-Slot Integer Witness Ring Evaluation!
            {
                var hit = false;
                if (ctx.seed_model) |sm| {
                    var ok_seed = true;
                    for (conj.ineqs[0..conj.len]) |*iq| {
                        var sum: i128 = 0;
                        var ovf = false;
                        for (iq.terms[0..iq.len]) |t| {
                            const mv = if (t.var_id < sm.len) sm[t.var_id] else 0;
                            const p = expr.checkedMul(t.coeff, mv) orelse {
                                ovf = true;
                                break;
                            };
                            sum = expr.checkedAdd(sum, p) orelse {
                                ovf = true;
                                break;
                            };
                        }
                        if (ovf or sum > iq.rhs) {
                            ok_seed = false;
                            break;
                        }
                    }
                    if (ok_seed) hit = true;
                }
                if (!hit and ctx.ring_cnt > 0) {
                    for (ctx.model_ring[0..ctx.ring_cnt]) |m_vals| {
                        var ok_all = true;
                        for (conj.ineqs[0..conj.len]) |*iq| {
                            var sum: i128 = 0;
                            var ovf = false;
                            for (iq.terms[0..iq.len]) |t| {
                                const mv = if (t.var_id < m_vals.len) m_vals[t.var_id] else 0;
                                const p = expr.checkedMul(t.coeff, mv) orelse {
                                    ovf = true;
                                    break;
                                };
                                sum = expr.checkedAdd(sum, p) orelse {
                                    ovf = true;
                                    break;
                                };
                            }
                            if (ovf or sum > iq.rhs) {
                                ok_all = false;
                                break;
                            }
                        }
                        if (ok_all) {
                            hit = true;
                            break;
                        }
                    }
                }
                if (hit) {
                    ctx.out_results[gi] = .sat;
                    ctx.resolved[gi] = true;
                    continue;
                }
            }

            // Check 3 (`~250 ns`): Lazy Worker-Local Cloned `SparseTableau` + Depth-6 Warm B&B!
            if (ctx.tab_opt == null) {
                const cloned = ctx.base_tab.cloneWithAllocator(ctx.allocator) catch |err| switch (err) {
                    error.OutOfMemory => {
                        ctx.had_oom = true;
                        return;
                    },
                    else => continue,
                };
                ctx.tab_opt = cloned;
                if (ctx.n_vars > 0) {
                    ctx.cand_scratch = ctx.allocator.alloc(i128, ctx.n_vars) catch {
                        ctx.had_oom = true;
                        return;
                    };
                }
            }
            const tab_ptr = &ctx.tab_opt.?;
            const guard_undo = tab_ptr.undo.items.len;
            var bound_conflict = false;
            var worker_bail = false;

            for (conj.ineqs[0..conj.len]) |*iq| {
                if (iq.len == 0) {
                    if (iq.rhs < 0) {
                        bound_conflict = true;
                        break;
                    }
                    continue;
                }
                if (iq.len == 1) {
                    const v = iq.terms[0].var_id;
                    const c = iq.terms[0].coeff;
                    if (c > 0) {
                        const ub = @divFloor(iq.rhs, c);
                        const fw_opt = tab_ptr.pushBound(v, true, ub, 0) catch |err| switch (err) {
                            error.OutOfMemory => {
                                ctx.had_oom = true;
                                tab_ptr.popBoundsTo(guard_undo);
                                return;
                            },
                            else => {
                                worker_bail = true;
                                break;
                            },
                        };
                        if (fw_opt) |fw| {
                            ctx.allocator.free(fw);
                            bound_conflict = true;
                            break;
                        }
                    } else {
                        const abs_c = expr.checkedSub(0, c) orelse {
                            worker_bail = true;
                            break;
                        };
                        const neg_lb = @divFloor(iq.rhs, abs_c);
                        const lb = expr.checkedSub(0, neg_lb) orelse {
                            worker_bail = true;
                            break;
                        };
                        const fw_opt = tab_ptr.pushBound(v, false, lb, 0) catch |err| switch (err) {
                            error.OutOfMemory => {
                                ctx.had_oom = true;
                                tab_ptr.popBoundsTo(guard_undo);
                                return;
                            },
                            else => {
                                worker_bail = true;
                                break;
                            },
                        };
                        if (fw_opt) |fw| {
                            ctx.allocator.free(fw);
                            bound_conflict = true;
                            break;
                        }
                    }
                    continue;
                }

                // Multi-variable linear inequality `sum c_k x_k <= rhs`:
                // 1. Check existing base `lia_atoms` slack variables (`0` new rows!),
                // 2. Check worker-local slack cache,
                // 3. Otherwise add an unbounded slack row to `ctx.tab`!
                const terms_slice = iq.terms[0..iq.len];
                var slack_opt: ?u32 = null;
                var neg_slack: bool = false;

                for (ctx.base_atoms, 0..) |ba, a_idx| {
                    if (a_idx >= ctx.base_slacks.len) break;
                    const sv = ctx.base_slacks[a_idx] orelse continue;
                    if (ba.terms.len != terms_slice.len) continue;
                    var same = true;
                    var opp = true;
                    for (ba.terms, terms_slice) |bt, gt| {
                        if (bt.var_id != gt.var_id) {
                            same = false;
                            opp = false;
                            break;
                        }
                        if (bt.coeff != gt.coeff) same = false;
                        if (bt.coeff != -gt.coeff) opp = false;
                    }
                    if (same) {
                        slack_opt = sv;
                        neg_slack = false;
                        break;
                    }
                    if (opp) {
                        slack_opt = sv;
                        neg_slack = true;
                        break;
                    }
                }

                if (slack_opt == null) {
                    for (ctx.slacks.items) |ws| {
                        if (ws.len != iq.len) continue;
                        var same = true;
                        for (0..iq.len) |ti| {
                            if (ws.terms[ti].var_id != iq.terms[ti].var_id or ws.terms[ti].coeff != iq.terms[ti].coeff) {
                                same = false;
                                break;
                            }
                        }
                        if (same) {
                            slack_opt = ws.slack_var;
                            break;
                        }
                    }
                }

                if (slack_opt == null) {
                    const new_sv = tab_ptr.addUnboundedSlackRow(terms_slice) catch |err| switch (err) {
                        error.OutOfMemory => {
                            ctx.had_oom = true;
                            tab_ptr.popBoundsTo(guard_undo);
                            return;
                        },
                        else => {
                            worker_bail = true;
                            break;
                        },
                    };
                    var cache_entry: WorkerSlackCache = .{ .terms = undefined, .len = iq.len, .slack_var = new_sv };
                    for (0..iq.len) |ti| cache_entry.terms[ti] = iq.terms[ti];
                    ctx.slacks.append(ctx.allocator, cache_entry) catch {
                        ctx.had_oom = true;
                        tab_ptr.popBoundsTo(guard_undo);
                        return;
                    };
                    slack_opt = new_sv;
                }

                const sv = slack_opt.?;
                const fw_opt = if (!neg_slack)
                    tab_ptr.pushBound(sv, true, iq.rhs, 0)
                else blk_neg: {
                    const lb = expr.checkedSub(0, iq.rhs) orelse {
                        worker_bail = true;
                        break;
                    };
                    break :blk_neg tab_ptr.pushBound(sv, false, lb, 0);
                };
                const fw_res = fw_opt catch |err| switch (err) {
                    error.OutOfMemory => {
                        ctx.had_oom = true;
                        tab_ptr.popBoundsTo(guard_undo);
                        return;
                    },
                    else => {
                        worker_bail = true;
                        break;
                    },
                };
                if (fw_res) |fw| {
                    ctx.allocator.free(fw);
                    bound_conflict = true;
                    break;
                }
            }

            if (worker_bail) {
                tab_ptr.popBoundsTo(guard_undo);
                continue;
            }
            if (bound_conflict) {
                tab_ptr.popBoundsTo(guard_undo);
                ctx.out_results[gi] = .unsat;
                ctx.resolved[gi] = true;
                continue;
            }

            const chk = tab_ptr.checkFeasible(4096) catch |err| switch (err) {
                error.OutOfMemory => {
                    ctx.had_oom = true;
                    tab_ptr.popBoundsTo(guard_undo);
                    return;
                },
                else => {
                    tab_ptr.popBoundsTo(guard_undo);
                    continue;
                },
            };
            switch (chk) {
                .unsat => |fw| {
                    ctx.allocator.free(fw);
                    tab_ptr.popBoundsTo(guard_undo);
                    ctx.out_results[gi] = .unsat;
                    ctx.resolved[gi] = true;
                },
                .feasible => {
                    const bb = searchWorkerWarmBb(ctx.allocator, tab_ptr, ctx.n_vars, ctx.cand_scratch, 6) catch {
                        ctx.had_oom = true;
                        tab_ptr.popBoundsTo(guard_undo);
                        return;
                    };
                    tab_ptr.popBoundsTo(guard_undo);
                    switch (bb) {
                        .found_int => {
                            if (ctx.n_vars > 0) {
                                if (ctx.ring_cnt < 8) {
                                    const dup = ctx.allocator.dupe(i128, ctx.cand_scratch) catch {
                                        ctx.had_oom = true;
                                        return;
                                    };
                                    ctx.model_ring[ctx.ring_cnt] = dup;
                                    ctx.ring_cnt += 1;
                                    ctx.ring_wr = ctx.ring_cnt % 8;
                                } else {
                                    @memcpy(ctx.model_ring[ctx.ring_wr], ctx.cand_scratch);
                                    ctx.ring_wr = (ctx.ring_wr + 1) % 8;
                                }
                            }
                            ctx.out_results[gi] = .sat;
                            ctx.resolved[gi] = true;
                        },
                        .proved_unsat => {
                            ctx.out_results[gi] = .unsat;
                            ctx.resolved[gi] = true;
                        },
                        .inconclusive => {},
                    }
                },
            }
        }
    }

    const ParallelGuardPool = struct {
        const WorkerArg = struct {
            pool: *ParallelGuardPool,
            slot: u32,
        };

        threads: [15]?std.Thread = [_]?std.Thread{null} ** 15,
        args: [15]WorkerArg = undefined,
        num_spawned: u32 = 0,
        active_limit: std.atomic.Value(u32) = std.atomic.Value(u32).init(0),
        ctxs_ptr: std.atomic.Value(usize) = std.atomic.Value(usize).init(0),
        rem_done: std.atomic.Value(u32) = std.atomic.Value(u32).init(0),
        shutdown: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
        epoch: std.atomic.Value(u32) = std.atomic.Value(u32).init(0),

        fn workerLoop(arg: *const WorkerArg) void {
            const p = arg.pool;
            const slot = arg.slot;
            var seen_epoch: u32 = 0;
            while (true) {
                var spins: usize = 0;
                while (true) {
                    if (p.shutdown.load(.acquire)) return;
                    const cur = p.epoch.load(.acquire);
                    if (cur != seen_epoch) {
                        seen_epoch = cur;
                        break;
                    }
                    if (spins < 512) {
                        spins += 1;
                        std.atomic.spinLoopHint();
                    } else {
                        std.Thread.yield() catch {};
                    }
                }
                if (p.shutdown.load(.acquire)) return;
                const lim = p.active_limit.load(.acquire);
                if (slot < lim) {
                    const base: [*]ParallelGuardWorkerCtx = @ptrFromInt(p.ctxs_ptr.load(.acquire));
                    runParallelGuardWorker(&base[slot]);
                    _ = p.rem_done.fetchSub(1, .acq_rel);
                }
            }
        }

        fn ensureWorkers(self: *ParallelGuardPool, eff_threads: usize) void {
            const target: u32 = @intCast(@min(eff_threads, 16));
            while (self.num_spawned + 1 < target) {
                const slot = self.num_spawned + 1;
                const idx = slot - 1;
                self.args[idx] = .{ .pool = self, .slot = slot };
                self.threads[idx] = std.Thread.spawn(.{}, workerLoop, .{&self.args[idx]}) catch break;
                self.num_spawned += 1;
            }
        }

        fn dispatch(self: *ParallelGuardPool, ctxs: []ParallelGuardWorkerCtx) void {
            self.ensureWorkers(ctxs.len);
            const avail_bg = @min(@as(u32, @intCast(ctxs.len - 1)), self.num_spawned);
            const lim: u32 = avail_bg + 1;
            if (avail_bg > 0) {
                self.ctxs_ptr.store(@intFromPtr(ctxs.ptr), .release);
                self.active_limit.store(lim, .release);
                self.rem_done.store(avail_bg, .release);
                _ = self.epoch.fetchAdd(1, .acq_rel);
            }
            runParallelGuardWorker(&ctxs[0]);
            var extra: usize = lim;
            while (extra < ctxs.len) : (extra += 1) {
                runParallelGuardWorker(&ctxs[extra]);
            }
            if (avail_bg > 0) {
                var spins: usize = 0;
                while (self.rem_done.load(.acquire) != 0) {
                    if (spins < 1024) {
                        spins += 1;
                        std.atomic.spinLoopHint();
                    } else {
                        std.Thread.yield() catch {};
                    }
                }
            }
        }

        fn destroy(self: *ParallelGuardPool, alloc: Allocator) void {
            self.shutdown.store(true, .release);
            _ = self.epoch.fetchAdd(1, .acq_rel);
            for (0..self.num_spawned) |i| {
                if (self.threads[i]) |th| th.join();
            }
            alloc.destroy(self);
        }
    };

    /// Deterministic Parallel Multi-Thread Batch Guard Engine (`v1.7.0`):
    /// Partitions `guard_exprs[0..N]` across `num_threads` independent workers (`each holding a cloned
    /// warm `SparseTableau` + 8-model integer witness ring + zero-alloc stack guard parser`), with
    /// exact sequential fallback for any non-LIA / disjunctive guard!
    pub fn checkBatchGuardsParallel(
        self: *SmtLibRunner,
        guard_exprs: []const []const u8,
        out_results: []smt_mod.SolveResult,
        num_threads: usize,
    ) SmtLibError!void {
        if (guard_exprs.len != out_results.len) return error.ArityMismatch;
        const n = guard_exprs.len;
        if (n == 0) return;

        var named_active = false;
        for (self.named_assertions.items) |na| if (na.tracked_in_core) {
            named_active = true;
            break;
        };

        try self.flushRetiredAssumptionGuards();
        if (named_active or
            self.fp_engine.atoms.items.len > 0 or self.fp_engine.var_nodes.items.len > 0 or
            self.hasNraState() or self.objectives.items.len > 0 or
            self.trans_objectives.items.len > 0 or self.soft_clauses.items.len > 0 or
            self.defined_fun_list.items.len > 0 or self.let_env.items.len > 0)
        {
            return self.checkBatchGuards(guard_exprs, out_results);
        }

        switch (try self.smt.preparePinnedLiaBatch()) {
            .unsupported => return self.checkBatchGuards(guard_exprs, out_results),
            .base_unsat => {
                // Validate guard syntax even when base context is UNSAT:
                for (guard_exprs) |gsrc| {
                    var lex = FastGuardLexer{ .src = gsrc };
                    var dummy: SmallGuardConj = .{};
                    if (!lex.parseBoolConj(&self.funs, self.fun_list.items, false, &dummy, 0) or lex.next() != .eof) {
                        return self.checkBatchGuards(guard_exprs, out_results);
                    }
                }
                @memset(out_results, .unsat);
                self.last_result = .unsat;
                return;
            },
            .ready => |ready_val| {
                var ready = ready_val;
                defer self.smt.finishPinnedLiaBatch(&ready);

                const base_tab = &self.smt.inc_lia_tab.?;
                const n_vars = self.smt.lia_var_count;

                const total_v = base_tab.total_vars;
                const all_lo = try self.allocator.alloc(?i128, total_v);
                defer if (all_lo.len > 0) self.allocator.free(all_lo);
                const all_hi = try self.allocator.alloc(?i128, total_v);
                defer if (all_hi.len > 0) self.allocator.free(all_hi);
                for (0..total_v) |tv| {
                    all_lo[tv] = if (base_tab.lo.items[tv]) |lb| lb.val else null;
                    all_hi[tv] = if (base_tab.hi.items[tv]) |ub| ub.val else null;
                }

                // 2-pass exact `Rat` FBBT over `base_tab.rows` (`basic[r] = sum e.coeff * nonbasic[e.col]`)
                // so derived SSA/TMA offset variables (`off = base + stride * idx`) get exact `[lo, hi]` bounds!
                for (0..2) |_| {
                    for (0..base_tab.num_basic) |ri| {
                        const bv = base_tab.basic.items[ri];
                        const row_items = base_tab.rows.items[ri].items;

                        // 1. Implied bounds on `bv` from nonbasic entries:
                        var min_s = simplex_mod.Rat.zero;
                        var has_min = true;
                        var max_s = simplex_mod.Rat.zero;
                        var has_max = true;
                        for (row_items) |e| {
                            const nb = base_tab.nonbasic.items[e.col];
                            const c_pos = e.coeff.num > 0;
                            if (has_min) {
                                if (if (c_pos) all_lo[nb] else all_hi[nb]) |bnd| {
                                    min_s = min_s.add(e.coeff.mul(simplex_mod.Rat.fromInt(bnd)) catch {
                                        has_min = false;
                                        continue;
                                    }) catch blk_m: {
                                        has_min = false;
                                        break :blk_m simplex_mod.Rat.zero;
                                    };
                                } else has_min = false;
                            }
                            if (has_max) {
                                if (if (c_pos) all_hi[nb] else all_lo[nb]) |bnd| {
                                    max_s = max_s.add(e.coeff.mul(simplex_mod.Rat.fromInt(bnd)) catch {
                                        has_max = false;
                                        continue;
                                    }) catch blk_x: {
                                        has_max = false;
                                        break :blk_x simplex_mod.Rat.zero;
                                    };
                                } else has_max = false;
                            }
                        }
                        if (has_min) {
                            // `bv >= ceil(min_s)` for integer original variables `bv < n_vars`
                            const cl: ?i128 = if (bv < n_vars)
                                (if (min_s.den == 1) min_s.num else if (expr.floorDiv(min_s.num, min_s.den)) |fd| expr.checkedAdd(fd, 1) else null)
                            else if (min_s.den == 1)
                                min_s.num
                            else
                                null;
                            if (cl) |cval| {
                                if (all_lo[bv] == null or cval > all_lo[bv].?) all_lo[bv] = cval;
                            }
                        }
                        if (has_max) {
                            const fl: ?i128 = if (max_s.den == 1) max_s.num else if (bv < n_vars) expr.floorDiv(max_s.num, max_s.den) else null;
                            if (fl) |fval| {
                                if (all_hi[bv] == null or fval < all_hi[bv].?) all_hi[bv] = fval;
                            }
                        }

                        // 2. When `bv` itself is bounded (e.g., pinned equality slack `[0, 0]`), propagate back to each `nb`!
                        if (row_items.len <= 8 and (all_lo[bv] != null or all_hi[bv] != null)) {
                            for (row_items, 0..) |target_e, ti| {
                                const target_nb = base_tab.nonbasic.items[target_e.col];
                                if (target_nb >= n_vars) continue;
                                // `target_e.coeff * target_nb = bv - sum_{j != ti} e_j.coeff * nb_j`
                                var rhs_min = if (all_lo[bv]) |bl| simplex_mod.Rat.fromInt(bl) else simplex_mod.Rat.zero;
                                var ok_rmin = (all_lo[bv] != null);
                                var rhs_max = if (all_hi[bv]) |bh| simplex_mod.Rat.fromInt(bh) else simplex_mod.Rat.zero;
                                var ok_rmax = (all_hi[bv] != null);
                                for (row_items, 0..) |other_e, oj| {
                                    if (oj == ti) continue;
                                    const onb = base_tab.nonbasic.items[other_e.col];
                                    const oc_pos = other_e.coeff.num > 0;
                                    if (ok_rmin) {
                                        if (if (oc_pos) all_hi[onb] else all_lo[onb]) |ob| {
                                            rhs_min = rhs_min.sub(other_e.coeff.mul(simplex_mod.Rat.fromInt(ob)) catch {
                                                ok_rmin = false;
                                                continue;
                                            }) catch blk_rm: {
                                                ok_rmin = false;
                                                break :blk_rm simplex_mod.Rat.zero;
                                            };
                                        } else ok_rmin = false;
                                    }
                                    if (ok_rmax) {
                                        if (if (oc_pos) all_lo[onb] else all_hi[onb]) |ob| {
                                            rhs_max = rhs_max.sub(other_e.coeff.mul(simplex_mod.Rat.fromInt(ob)) catch {
                                                ok_rmax = false;
                                                continue;
                                            }) catch blk_rx: {
                                                ok_rmax = false;
                                                break :blk_rx simplex_mod.Rat.zero;
                                            };
                                        } else ok_rmax = false;
                                    }
                                }
                                if (target_e.coeff.num > 0) {
                                    if (ok_rmin) {
                                        if (rhs_min.div(target_e.coeff) catch null) |q| {
                                            const cl = if (q.den == 1) q.num else if (expr.floorDiv(q.num, q.den)) |fd| expr.checkedAdd(fd, 1) else null;
                                            if (cl) |cv| if (all_lo[target_nb] == null or cv > all_lo[target_nb].?) {
                                                all_lo[target_nb] = cv;
                                            };
                                        }
                                    }
                                    if (ok_rmax) {
                                        if (rhs_max.div(target_e.coeff) catch null) |q| {
                                            const fl = if (q.den == 1) q.num else expr.floorDiv(q.num, q.den);
                                            if (fl) |fv| if (all_hi[target_nb] == null or fv < all_hi[target_nb].?) {
                                                all_hi[target_nb] = fv;
                                            };
                                        }
                                    }
                                } else {
                                    if (ok_rmax) {
                                        if (rhs_max.div(target_e.coeff) catch null) |q| {
                                            const cl = if (q.den == 1) q.num else if (expr.floorDiv(q.num, q.den)) |fd| expr.checkedAdd(fd, 1) else null;
                                            if (cl) |cv| if (all_lo[target_nb] == null or cv > all_lo[target_nb].?) {
                                                all_lo[target_nb] = cv;
                                            };
                                        }
                                    }
                                    if (ok_rmin) {
                                        if (rhs_min.div(target_e.coeff) catch null) |q| {
                                            const fl = if (q.den == 1) q.num else expr.floorDiv(q.num, q.den);
                                            if (fl) |fv| if (all_hi[target_nb] == null or fv < all_hi[target_nb].?) {
                                                all_hi[target_nb] = fv;
                                            };
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                const var_lo = all_lo[0..n_vars];
                const var_hi = all_hi[0..n_vars];

                const resolved = try self.allocator.alloc(bool, n);
                defer self.allocator.free(resolved);
                @memset(resolved, false);

                const eff_threads: usize = if (num_threads <= 1 or n < 16)
                    1
                else
                    @min(@min(num_threads, 16), (n + 15) / 16);

                const MutexAlloc = struct {
                    backing: Allocator,
                    mtx: std.atomic.Mutex = .unlocked,

                    fn allocator(ma: *@This()) Allocator {
                        return .{
                            .ptr = ma,
                            .vtable = &.{
                                .alloc = allocFn,
                                .resize = resizeFn,
                                .remap = remapFn,
                                .free = freeFn,
                            },
                        };
                    }
                    fn lock(ma: *@This()) void {
                        while (!ma.mtx.tryLock()) std.atomic.spinLoopHint();
                    }
                    fn allocFn(p: *anyopaque, len: usize, alignment: std.mem.Alignment, ret_addr: usize) ?[*]u8 {
                        const ma: *@This() = @ptrCast(@alignCast(p));
                        ma.lock();
                        defer ma.mtx.unlock();
                        return ma.backing.rawAlloc(len, alignment, ret_addr);
                    }
                    fn resizeFn(p: *anyopaque, buf: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) bool {
                        const ma: *@This() = @ptrCast(@alignCast(p));
                        ma.lock();
                        defer ma.mtx.unlock();
                        return ma.backing.rawResize(buf, alignment, new_len, ret_addr);
                    }
                    fn remapFn(p: *anyopaque, buf: []u8, alignment: std.mem.Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
                        const ma: *@This() = @ptrCast(@alignCast(p));
                        ma.lock();
                        defer ma.mtx.unlock();
                        return ma.backing.rawRemap(buf, alignment, new_len, ret_addr);
                    }
                    fn freeFn(p: *anyopaque, buf: []u8, alignment: std.mem.Alignment, ret_addr: usize) void {
                        const ma: *@This() = @ptrCast(@alignCast(p));
                        ma.lock();
                        defer ma.mtx.unlock();
                        ma.backing.rawFree(buf, alignment, ret_addr);
                    }
                };
                var mtx_alloc = MutexAlloc{ .backing = self.allocator };
                const worker_alloc: Allocator = if (eff_threads > 1 and !@import("builtin").is_test)
                    std.heap.smp_allocator
                else if (eff_threads > 1)
                    mtx_alloc.allocator()
                else
                    self.allocator;

                var ctxs = try self.allocator.alloc(ParallelGuardWorkerCtx, eff_threads);
                defer {
                    for (ctxs) |*c| c.deinit();
                    self.allocator.free(ctxs);
                }

                for (0..eff_threads) |w| {
                    const chunk_lo = (w * n) / eff_threads;
                    const chunk_hi = ((w + 1) * n) / eff_threads;
                    ctxs[w] = .{
                        .allocator = worker_alloc,
                        .funs = &self.funs,
                        .fun_list = self.fun_list.items,
                        .base_atoms = self.smt.lia_atoms.items,
                        .base_slacks = self.smt.lia_atom_slacks.items,
                        .var_lo = var_lo,
                        .var_hi = var_hi,
                        .n_vars = n_vars,
                        .guard_exprs = guard_exprs,
                        .chunk_lo = chunk_lo,
                        .chunk_hi = chunk_hi,
                        .base_tab = base_tab,
                        .seed_model = ready.seed_model,
                        .out_results = out_results,
                        .resolved = resolved,
                    };
                }

                if (eff_threads == 1) {
                    runParallelGuardWorker(&ctxs[0]);
                } else if (@import("builtin").is_test) {
                    var threads: [16]?std.Thread = [_]?std.Thread{null} ** 16;
                    for (1..eff_threads) |w| {
                        threads[w] = std.Thread.spawn(.{}, runParallelGuardWorker, .{&ctxs[w]}) catch blk_inline: {
                            runParallelGuardWorker(&ctxs[w]);
                            break :blk_inline null;
                        };
                    }
                    runParallelGuardWorker(&ctxs[0]);
                    for (1..eff_threads) |w| {
                        if (threads[w]) |th| th.join();
                    }
                } else {
                    if (self.parallel_pool == null) {
                        const pp = try self.allocator.create(ParallelGuardPool);
                        pp.* = .{};
                        self.parallel_pool = pp;
                    }
                    self.parallel_pool.?.dispatch(ctxs[0..eff_threads]);
                }

                for (ctxs) |*c| {
                    if (c.had_oom) return error.OutOfMemory;
                }

                // Finish pinned LIA scope BEFORE running any sequential CDCL(T) fallback on unresolved guards!
                self.smt.finishPinnedLiaBatch(&ready);

                var unresolved_idx: std.ArrayList(usize) = .empty;
                defer unresolved_idx.deinit(self.allocator);
                var unresolved_exprs: std.ArrayList([]const u8) = .empty;
                defer unresolved_exprs.deinit(self.allocator);

                for (0..n) |gi| {
                    if (!resolved[gi]) {
                        try unresolved_idx.append(self.allocator, gi);
                        try unresolved_exprs.append(self.allocator, guard_exprs[gi]);
                    }
                }

                if (unresolved_exprs.items.len > 0) {
                    const sub_out = try self.allocator.alloc(smt_mod.SolveResult, unresolved_exprs.items.len);
                    defer self.allocator.free(sub_out);
                    try self.checkBatchGuards(unresolved_exprs.items, sub_out);
                    for (unresolved_idx.items, 0..) |orig_gi, k| {
                        out_results[orig_gi] = sub_out[k];
                    }
                }

                self.last_result = out_results[n - 1];
                return;
            },
        }
    }
};
