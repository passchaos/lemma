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
const trans_mod = @import("transcendental.zig");

pub const SmtLibError = smt_mod.Error || fp_mod.FpError || error{
    ParseError,
    UnknownSymbol,
    TypeMismatch,
    UnsupportedCommand,
    UnsupportedTerm,
    ArityMismatch,
    NonLinearInt,
    NoModelAvailable,
    ScopeUnderflow,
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

    fn deinit(self: *LinearInt, allocator: Allocator) void {
        self.terms.deinit(allocator);
    }

    fn clone(self: *const LinearInt, allocator: Allocator) Allocator.Error!LinearInt {
        var copy: LinearInt = .{ .constant = self.constant, .euf_term = self.euf_term };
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
    bv: bv_mod.BvVal,
    bv_wide: struct { width: u8, node: bv_prop_mod.NodeId },
    fp: struct { fmt: fp_mod.FpFormat, node: fp_mod.FpNodeId },
    rounding_mode: fp_mod.FpRmId,
    uf: struct { sort_id: u32, term: euf_mod.TermId },
    array: struct { sort_id: arrays_mod.ArraySortId, term: euf_mod.TermId },
    datatype: struct { sort_id: dt_mod.DatatypeId, term: euf_mod.TermId },
    string: euf_mod.TermId,
    reglan: str_mod.RegexId,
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

    fn sortOf(self: *const EvalVal) Sort {
        return switch (self.*) {
            .bool_ => .bool_,
            .int => .int,
            .real => .real,
            .bv => |b| .{ .bv = b.width },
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

    fn deinit(self: *LinearReal, allocator: Allocator) void {
        self.terms.deinit(allocator);
    }

    fn clone(self: *const LinearReal, allocator: Allocator) Allocator.Error!LinearReal {
        var copy: LinearReal = .{ .constant = self.constant };
        errdefer copy.deinit(allocator);
        try copy.terms.appendSlice(allocator, self.terms.items);
        return copy;
    }

    fn addScaled(self: *LinearReal, allocator: Allocator, other: *const LinearReal, scale: f64) Allocator.Error!void {
        self.constant += other.constant * scale;
        for (other.terms.items) |t| {
            const sc = t.coeff * scale;
            if (@abs(sc) < 1e-15) continue;
            var found = false;
            for (self.terms.items) |*dst| {
                if (dst.var_id == t.var_id) {
                    dst.coeff += sc;
                    found = true;
                    break;
                }
            }
            if (!found) try self.terms.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
        }
    }

    fn isConst(self: *const LinearReal) ?f64 {
        for (self.terms.items) |t| if (@abs(t.coeff) >= 1e-15) return null;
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

    fn deinit(self: *DefinedFun, allocator: Allocator) void {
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
    nlsat_cache: ?NlsatCache = null,

    fp_engine: fp_mod.FpTheoryEngine,
    last_fp_node_vals: ?[]u64 = null,
    last_fp_rm_vals: ?[]fp_mod.RoundingMode = null,
    last_fp_from_softfloat: bool = false,
    has_shared_euf_fp: bool = false,

    // Phase 16 (`v1.6.0`): `HORN` / `SPACER` CHC state & `QF_NRA_TRANS` transcendental defs
    is_horn_mode: bool = false,
    chc_script_buf: std.ArrayList(u8) = .empty,
    last_chc_model_str: ?[]u8 = null,
    trans_defs: std.ArrayList(TransVarDef) = .empty,
    div_defs: std.ArrayList(DivVarDef) = .empty,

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

        fn deinit(self: *TransVarDef, allocator: Allocator) void {
            if (self.arg_terms.len > 0) allocator.free(self.arg_terms);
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

        fn deinit(self: *DivVarDef, allocator: Allocator) void {
            if (self.num_terms.len > 0) allocator.free(self.num_terms);
            if (self.den_terms.len > 0) allocator.free(self.den_terms);
        }
    };

    pub fn deinit(self: *SmtLibRunner) void {
        for (self.div_defs.items) |*dd| dd.deinit(self.allocator);
        self.div_defs.deinit(self.allocator);
        for (self.trans_defs.items) |*td| td.deinit(self.allocator);
        self.trans_defs.deinit(self.allocator);
        if (self.last_chc_model_str) |cm| if (cm.len > 0) self.allocator.free(cm);
        self.chc_script_buf.deinit(self.allocator);
        if (self.last_fp_node_vals) |fv| self.allocator.free(fv);
        if (self.last_fp_rm_vals) |rv| self.allocator.free(rv);
        self.fp_engine.deinit();
        if (self.nlsat_cache) |*nc| nc.deinit(self.allocator);
        if (self.last_nra_model) |m| self.allocator.free(m);
        for (self.nra_atoms.items) |na| self.allocator.free(na.terms);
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

        var fresh = try initInternal(alloc, keep_proofs);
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

    pub fn pushScopes(self: *SmtLibRunner, levels: u32) SmtLibError!void {
        for (0..levels) |_| try self.smt.push();
    }

    /// Incremental stateful pop of `levels` assertion scopes (checks for underflow).
    pub fn popScopes(self: *SmtLibRunner, levels: u32) SmtLibError!void {
        if (levels > self.smt.sat.scope_lits.items.len) return error.ScopeUnderflow;
        for (0..levels) |_| try self.smt.pop();
        const cur_depth = self.smt.sat.scope_lits.items.len;
        while (self.named_assertions.items.len > 0 and self.named_assertions.items[self.named_assertions.items.len - 1].scope_depth > cur_depth) {
            const popped = self.named_assertions.pop().?;
            self.allocator.free(popped.name);
        }
        var write_i: usize = 0;
        for (self.replay_log.items) |*re| {
            if (re.is_assert and re.scope_depth > cur_depth) {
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
    pub fn evalModelValueToString(self: *SmtLibRunner, expr_src: []const u8) SmtLibError![]u8 {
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
                            if (lr.terms.items.len == 1 and lr.terms.items[0].coeff == 1.0 and lr.constant == 0.0) {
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
                        const rv = decl.const_real_var.?;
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
                        errdefer {
                            for (p_vals[0..built_p]) |*pv| {
                                if (pv.* == .let_arith) pv.let_arith.expr.deinit(alloc);
                            }
                            alloc.free(p_vals);
                        }

                        for (b_list, 0..) |pair, idx| {
                            if (pair != .list or pair.list.len != 2 or pair.list[0] != .atom) {
                                for (p_vals[0..built_p]) |*pv| if (pv.* == .let_arith) pv.let_arith.expr.deinit(alloc);
                                alloc.free(p_vals);
                                return error.ParseError;
                            }
                            p_names[idx] = pair.list[0].atom;
                            const saved_dom = self.inferred_domain;
                            if (self.buildArith(pair.list[1])) |at| {
                                if (self.aux_vars.items.len != 0) {
                                    var tmp_at = at;
                                    tmp_at.deinit(alloc);
                                    for (p_vals[0..built_p]) |*pv| if (pv.* == .let_arith) pv.let_arith.expr.deinit(alloc);
                                    alloc.free(p_vals);
                                    return error.UnsupportedQuantifierDomain;
                                }
                                p_vals[idx] = .{ .let_arith = .{
                                    .domain = self.inferred_domain orelse .int,
                                    .expr = at.expr,
                                    .den = at.den,
                                } };
                            } else |_| {
                                self.inferred_domain = saved_dom;
                                const bf = self.buildFormula(pair.list[1]) catch |err| {
                                    for (p_vals[0..built_p]) |*pv| if (pv.* == .let_arith) pv.let_arith.expr.deinit(alloc);
                                    alloc.free(p_vals);
                                    return err;
                                };
                                p_vals[idx] = .{ .let_bool = bf };
                            }
                            built_p = idx + 1;
                        }
                        for (0..b_list.len) |idx| {
                            self.pushEnv(p_names[idx], p_vals[idx]) catch |err| {
                                for (p_vals[idx..b_list.len]) |*pv| if (pv.* == .let_arith) pv.let_arith.expr.deinit(alloc);
                                alloc.free(p_vals);
                                return err;
                            };
                        }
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
                for (r.expr.terms) |t| {
                    const rv = ctx.free_real_vars.items[t.var_id] orelse return error.UnsupportedTerm;
                    try terms.append(self.allocator, .{ .var_id = rv, .coeff = @floatFromInt(t.coeff) });
                }
                const rhs_i = expr.checkedSub(0, r.expr.constant) orelse return error.Overflow;
                const rhs_f: f64 = @floatFromInt(rhs_i);
                break :blk try self.mkNraAtom(terms.items, rhs_f, r.strict, !r.strict);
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

        self.smt.backtrackToRoot();
        var va = try self.evalTerm(sx_a);
        defer va.deinit(self.allocator);
        var vb = try self.evalTerm(sx_b);
        defer vb.deinit(self.allocator);

        const wa: u8 = switch (va) {
            .bv => |b| b.width,
            .bv_wide => |bw| bw.width,
            else => return error.TypeMismatch,
        };
        const wb: u8 = switch (vb) {
            .bv => |b| b.width,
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
                const reg_a = abv_memory_mod.regionFromBvVal(&self.smt.bv, va.bv, la128);
                const reg_b = abv_memory_mod.regionFromBvVal(&self.smt.bv, vb.bv, lb128);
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
            const diff_ba = try self.smt.bv.bvSub(vb.bv, va.bv);
            const diff_ab = try self.smt.bv.bvSub(va.bv, vb.bv);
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

        var val = try self.evalTerm(ex);
        defer val.deinit(self.allocator);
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

        if (std.mem.eql(u8, op, "set-logic") or std.mem.eql(u8, op, "set-info")) {
            if (std.mem.eql(u8, op, "set-logic") and cmd.list.len >= 2 and cmd.list[1] == .atom) {
                const lg = cmd.list[1].atom;
                if (std.mem.eql(u8, lg, "HORN")) {
                    self.is_horn_mode = true;
                    try self.appendChcCommand(cmd);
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
                    try writer.writeAll("(:version \"1.6.0\")\n");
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
            _ = try self.declareSort(cmd.list[1].atom);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-datatype")) {
            try self.handleDeclareDatatype(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-datatypes")) {
            try self.handleDeclareDatatypes(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-rel") or std.mem.eql(u8, op, "declare-var") or std.mem.eql(u8, op, "rule")) {
            self.is_horn_mode = true;
            try self.appendChcCommand(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "query")) {
            self.is_horn_mode = true;
            const res = try self.runHornSolve(cmd);
            self.last_result = res;
            switch (res) {
                .sat => try writer.writeAll("sat\n"),
                .unsat => try writer.writeAll("unsat\n"),
                .unknown => try writer.writeAll("unknown\n"),
            }
        } else if (std.mem.eql(u8, op, "declare-const")) {
            if (self.is_horn_mode) {
                try self.appendChcCommand(cmd);
            } else {
                if (cmd.list.len != 3 or cmd.list[1] != .atom) return error.ParseError;
                const s = try self.parseSort(cmd.list[2]);
                try self.declareFun(cmd.list[1].atom, &.{}, s);
                try self.recordReplayCmd(cmd);
            }
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "declare-fun")) {
            if (self.is_horn_mode) {
                try self.appendChcCommand(cmd);
            } else {
                if (cmd.list.len != 4 or cmd.list[1] != .atom or cmd.list[2] != .list) return error.ParseError;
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
            try self.handleDefineFun(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "define-fun-rec")) {
            try self.handleDefineFunRec(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "define-funs-rec")) {
            try self.handleDefineFunsRec(cmd.list[1..]);
            try self.recordReplayCmd(cmd);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "assert")) {
            if (cmd.list.len != 2) return error.ParseError;
            if (self.is_horn_mode) {
                try self.appendChcCommand(cmd);
            } else {
                try self.handleAssert(cmd.list[1]);
            }
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "push")) {
            var n: u32 = 1;
            if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                n = std.fmt.parseInt(u32, cmd.list[1].atom, 10) catch return error.ParseError;
            }
            try self.pushScopes(n);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "pop")) {
            var n: u32 = 1;
            if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                n = std.fmt.parseInt(u32, cmd.list[1].atom, 10) catch return error.ParseError;
            }
            try self.popScopes(n);
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "assert-soft")) {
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
            if (cmd.list.len != 2) return error.ParseError;
            var li = try self.evalInt(cmd.list[1]);
            defer li.deinit(self.allocator);
            const dir: omt_mod.ObjDirection = if (std.mem.eql(u8, op, "minimize")) .minimize else .maximize;
            const copy = try self.allocator.dupe(lia_mod.Term, li.terms.items);
            errdefer self.allocator.free(copy);
            try self.objectives.append(self.allocator, .{ .direction = dir, .terms = copy, .constant = li.constant });
            if (self.opt_print_success) try writer.writeAll("success\n");
        } else if (std.mem.eql(u8, op, "check-sat")) {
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
                try self.writeModel(writer);
            }
        } else {
            return error.UnsupportedCommand;
        }
        return false;
    }

    fn reserveDtName(self: *SmtLibRunner, name: []const u8) SmtLibError!dt_mod.DatatypeId {
        if (self.dt_sorts.get(name)) |existing| return existing;
        const dt_id = try self.smt.reserveDatatype();
        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);
        try self.dt_names.append(self.allocator, copy);
        errdefer _ = self.dt_names.pop();
        try self.dt_sorts.put(self.allocator, copy, dt_id);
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
            var ids = try self.allocator.alloc(dt_mod.DatatypeId, args[1].list.len);
            defer self.allocator.free(ids);
            for (args[1].list, 0..) |entry, idx| {
                if (entry != .list or entry.list.len < 2 or entry.list[0] != .atom) return error.ParseError;
                ids[idx] = try self.reserveDtName(entry.list[0].atom);
            }
            for (args[1].list, 0..) |entry, idx| {
                try self.populateDatatypeSExpr(ids[idx], entry.list[1..]);
            }
            return;
        }

        // Standard SMT-LIB 2.6 syntax: `((Name1 0) ...) ( ((Ctor1 ...)) ... )`
        if (args[0].list.len != args[1].list.len) return error.ParseError;
        var ids = try self.allocator.alloc(dt_mod.DatatypeId, args[0].list.len);
        defer self.allocator.free(ids);
        for (args[0].list, 0..) |sort_decl, idx| {
            const dname = switch (sort_decl) {
                .atom => |a| a,
                .list => |l| if (l.len >= 1 and l[0] == .atom) l[0].atom else return error.ParseError,
                .str_lit => return error.ParseError,
            };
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
            .array => |a| a.term,
            .datatype => |d| d.term,
            .string => |st| st,
            .bv_wide => |bw| try self.smt.internSharedBvPropTerm(bw.width, bw.node),
            .reglan, .real, .rounding_mode => return error.UnsupportedTerm,
            .int => |*li| try self.intToEufTerm(li),
            .bv => |bv_val| blk: {
                const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                try self.smt.registerSharedBvTerm(et, bv_val);
                break :blk et;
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
                    if (self.smt.getSharedBvPropNode(term)) |sbp| {
                        break :blk .{ .bv_wide = .{ .width = sbp.width, .node = sbp.node } };
                    }
                    const nid = self.smt.bv_prop.bvVar(w) catch return error.OutOfMemory;
                    try self.smt.registerSharedBvPropTerm(term, w, nid);
                    break :blk .{ .bv_wide = .{ .width = w, .node = nid } };
                }
                if (self.smt.getSharedBvVal(term)) |existing| break :blk .{ .bv = existing };
                const fresh = try self.smt.bv.bvFresh(w);
                try self.smt.registerSharedBvTerm(term, fresh);
                break :blk .{ .bv = fresh };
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
                break :blk .{ .string = term };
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
                        decl.const_bv = try self.smt.bv.bvVar(name_copy, w);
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
            .str_lit => |bytes| return .{ .string = try self.smt.mkStrLiteral(bytes) },
            .atom => |a| {
                if (std.mem.eql(u8, a, "true")) return .{ .bool_ = self.true_lit };
                if (std.mem.eql(u8, a, "false")) return .{ .bool_ = sat.neg(self.true_lit) };
                if (std.mem.eql(u8, a, "re.none")) return .{ .reglan = self.smt.strings.re.reNone() };
                if (std.mem.eql(u8, a, "re.all")) return .{ .reglan = self.smt.strings.re.reAll() };
                if (std.mem.eql(u8, a, "re.allchar")) return .{ .reglan = self.smt.strings.re.reAllChar() };
                if (fp_mod.RoundingMode.fromSmtName(a)) |rm| {
                    return .{ .rounding_mode = try self.fp_engine.mkRmConst(rm) };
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
                        return .{ .bv = try bv_mod.BvBuilder.bvConst(@intCast(width_u16), val) };
                    } else {
                        const val = std.fmt.parseInt(u128, digits, if (is_hex) 16 else 2) catch return error.ParseError;
                        const w8: u8 = @intCast(width_u16);
                        const nid = self.smt.bv_prop.bvConst(val, w8) catch return error.OutOfMemory;
                        return .{ .bv_wide = .{ .width = w8, .node = nid } };
                    }
                }

                // Decimal real numeral (`3.14`, `0.5`) or integer numeral.
                if (a.len > 0 and a[0] >= '0' and a[0] <= '9') {
                    if (std.mem.indexOfScalar(u8, a, '.') != null) {
                        const fval = std.fmt.parseFloat(f64, a) catch return error.ParseError;
                        return .{ .real = .{ .constant = fval } };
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

                // Declared 0-arity constant.
                const fidx = self.funs.get(a) orelse return error.UnknownSymbol;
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
                        var lr: LinearReal = .{};
                        errdefer lr.deinit(self.allocator);
                        try lr.terms.append(self.allocator, .{ .var_id = decl.const_real_var.?, .coeff = 1.0 });
                        break :blk .{ .real = lr };
                    },
                    .bv => if (decl.const_bv) |cbv|
                        .{ .bv = cbv }
                    else
                        .{ .bv_wide = .{ .width = decl.const_bv_wide.?.width, .node = decl.const_bv_wide.?.node } },
                    .fp => |fmt| .{ .fp = .{ .fmt = fmt, .node = decl.const_fp_node.? } },
                    .rounding_mode => .{ .rounding_mode = decl.const_rm_id.? },
                    .uninterpreted => |sid| .{ .uf = .{ .sort_id = sid, .term = decl.const_euf_term.? } },
                    .array => |asid| .{ .array = .{ .sort_id = asid, .term = decl.const_euf_term.? } },
                    .datatype => |dt_id| .{ .datatype = .{ .sort_id = dt_id, .term = decl.const_euf_term.? } },
                    .string => .{ .string = decl.const_euf_term.? },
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
                            return .{ .bv = try bv_mod.BvBuilder.bvConst(w, val) };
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
                    defer {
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
                    for (args[0].list) |binding| {
                        if (binding != .list or binding.list.len != 2 or binding.list[0] != .atom) return error.ParseError;
                        var bv = try self.evalTerm(binding.list[1]);
                        errdefer bv.deinit(self.allocator);
                        try evaled.append(self.allocator, .{ .name = binding.list[0].atom, .val = bv });
                    }
                    while (evaled.items.len > 0) {
                        var b = evaled.orderedRemove(0);
                        errdefer b.val.deinit(self.allocator);
                        try self.let_env.append(self.allocator, .{ .name = b.name, .val = b.val });
                    }
                    return self.evalTerm(args[1]);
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
                    var acc = try self.evalBool(args[args.len - 1]);
                    var i: usize = args.len - 1;
                    while (i > 0) {
                        i -= 1;
                        acc = try self.smt.mkOr(sat.neg(try self.evalBool(args[i])), acc);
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
                    var t = try self.evalTerm(args[1]);
                    defer t.deinit(self.allocator);
                    var e = try self.evalTerm(args[2]);
                    defer e.deinit(self.allocator);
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
                    return switch (t) {
                        .bool_ => .{ .bool_ = try self.smt.mkBoolIte(cond, t.bool_, e.bool_) },
                        .bv => blk: {
                            // Bridge SAT literal cond into AIG? Better: create fresh BV var `res` constrained by SAT!
                            const res = try self.smt.bv.bvFresh(t.bv.width);
                            const eq_t = try self.smt.blastBvPred(try self.smt.bv.bvEq(res, t.bv));
                            const eq_e = try self.smt.blastBvPred(try self.smt.bv.bvEq(res, e.bv));
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .bv = res };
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
                            var li: LinearInt = .{};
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
                            break :blk .{ .uf = .{ .sort_id = tu.sort_id, .term = res_t } };
                        },
                        .array => |ta| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            try self.smt.registerArrayTerm(res_t, ta.sort_id);
                            const eq_t = try self.smt.mkEufEq(res_t, ta.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.array.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .array = .{ .sort_id = ta.sort_id, .term = res_t } };
                        },
                        .datatype => |td| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            try self.smt.registerDatatypeTerm(res_t, td.sort_id);
                            const eq_t = try self.smt.mkEufEq(res_t, td.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.datatype.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .datatype = .{ .sort_id = td.sort_id, .term = res_t } };
                        },
                        .string => |ts| blk: {
                            const res_t = try self.smt.newStrVar();
                            const eq_t = try self.smt.mkEufEq(res_t, ts);
                            const eq_e = try self.smt.mkEufEq(res_t, e.string);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .string = res_t };
                        },
                        .real => blk: {
                            const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                            const eq_t = try self.mkNraEqLit(&t.real, rv);
                            const eq_e = try self.mkNraEqLit(&e.real, rv);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            var lr: LinearReal = .{};
                            errdefer lr.deinit(self.allocator);
                            try lr.terms.append(self.allocator, .{ .var_id = rv, .coeff = 1.0 });
                            break :blk .{ .real = lr };
                        },
                        .bv_wide => |tw| blk: {
                            const ew = try self.toWideBv(&e);
                            const res_n = self.smt.bv_prop.bvVar(tw.width) catch return error.OutOfMemory;
                            const eq_t = try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(res_n, tw.node) catch return error.OutOfMemory);
                            const eq_e = try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(res_n, ew.node) catch return error.OutOfMemory);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .bv_wide = .{ .width = tw.width, .node = res_n } };
                        },
                        .fp => |tf| blk: {
                            const res_n = try self.fp_engine.mkVar(tf.fmt);
                            const eq_t = try self.mkFpAtomLit(.smt_eq, res_n, tf.node);
                            const eq_e = try self.mkFpAtomLit(.smt_eq, res_n, e.fp.node);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .fp = .{ .fmt = tf.fmt, .node = res_n } };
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
                    return .{ .bool_ = try self.mkLiaDivisibleLit(&iv, d_val) };
                }
                if (std.mem.eql(u8, op, "div") or std.mem.eql(u8, op, "mod")) {
                    if (args.len != 2) return error.ArityMismatch;
                    var lhs = try self.evalInt(args[0]);
                    defer lhs.deinit(self.allocator);
                    var rhs_i = try self.evalInt(args[1]);
                    defer rhs_i.deinit(self.allocator);
                    const raw_d = rhs_i.isConst() orelse return error.NonLinearInt;
                    if (raw_d == 0) return error.UnsupportedTerm;
                    const abs_d: i128 = if (raw_d < 0) -raw_d else raw_d;
                    const sign_d: i128 = if (raw_d < 0) -1 else 1;
                    if (lhs.isConst()) |lc| {
                        const q_c = sign_d * @divFloor(lc, abs_d);
                        const r_c = @mod(lc, abs_d);
                        return .{ .int = .{ .constant = if (std.mem.eql(u8, op, "div")) q_c else r_c } };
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

                    var out_li: LinearInt = .{};
                    errdefer out_li.deinit(self.allocator);
                    try out_li.terms.append(self.allocator, .{ .var_id = if (std.mem.eql(u8, op, "div")) q_lv else r_lv, .coeff = 1 });
                    return .{ .int = out_li };
                }

                // Polymorphic `=` and `distinct`
                if (std.mem.eql(u8, op, "=")) {
                    if (args.len < 2) return error.ArityMismatch;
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
                if (std.mem.eql(u8, op, "/")) {
                    if (args.len != 2) return error.ArityMismatch;
                    var num = try self.evalAsReal(args[0]);
                    errdefer num.deinit(self.allocator);
                    var den = try self.evalAsReal(args[1]);
                    defer den.deinit(self.allocator);
                    if (den.isConst()) |dc| {
                        if (@abs(dc) < 1e-15) return error.UnsupportedTerm;
                        var out: LinearReal = .{};
                        errdefer out.deinit(self.allocator);
                        try out.addScaled(self.allocator, &num, 1.0 / dc);
                        num.deinit(self.allocator);
                        return .{ .real = out };
                    }
                    // General symbolic division `q = num / den` <=> `q * den == num`!
                    const dv = try self.realToVar(&den);
                    const qv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                    const pv = try self.internNraProd(qv, dv);
                    const iq_mark = self.nra_solver.ineqs.items.len;
                    var diff = try num.clone(self.allocator);
                    defer diff.deinit(self.allocator);
                    try diff.terms.append(self.allocator, .{ .var_id = pv, .coeff = -1.0 });
                    try self.nra_solver.addEq(diff.terms.items, -diff.constant);
                    const nt_copy: []nia_mod.NraSolver.Term = if (num.terms.items.len > 0) try self.allocator.dupe(nia_mod.NraSolver.Term, num.terms.items) else &.{};
                    errdefer if (nt_copy.len > 0) self.allocator.free(nt_copy);
                    const dt_copy: []nia_mod.NraSolver.Term = if (den.terms.items.len > 0) try self.allocator.dupe(nia_mod.NraSolver.Term, den.terms.items) else &.{};
                    errdefer if (dt_copy.len > 0) self.allocator.free(dt_copy);
                    try self.div_defs.append(self.allocator, .{
                        .out_var = qv,
                        .eq_iq_idx = iq_mark,
                        .prod_var = pv,
                        .num_terms = nt_copy,
                        .num_const = num.constant,
                        .den_terms = dt_copy,
                        .den_const = den.constant,
                    });
                    num.deinit(self.allocator);
                    var out_q: LinearReal = .{};
                    errdefer out_q.deinit(self.allocator);
                    try out_q.terms.append(self.allocator, .{ .var_id = qv, .coeff = 1.0 });
                    return .{ .real = out_q };
                }

                // `abs` on Int (`ite(x >= 0, x, -x)`) or Real (`TransUnaryOp.abs` / piecewise linear):
                if (std.mem.eql(u8, op, "abs") and !self.funs.contains("abs")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var av = try self.evalTerm(args[0]);
                    defer av.deinit(self.allocator);
                    if (av == .int) {
                        if (av.int.isConst()) |cv| {
                            var out_c: LinearInt = .{ .constant = if (cv >= 0) cv else (expr.checkedSub(0, cv) orelse return error.Overflow) };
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
                        var out_i: LinearInt = .{};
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
                    return .{ .bool_ = lit };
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
                .bv => |w| .{ .bv = try self.smt.bv.bvFresh(w) },
                .fp => |fmt| .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkVar(fmt) } },
                .rounding_mode => .{ .rounding_mode = try self.fp_engine.mkRmVar() },
                .uninterpreted => |sid| blk: {
                    const t = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.mbqi.registerUfSortTerm(sid, t);
                    break :blk .{ .uf = .{ .sort_id = sid, .term = t } };
                },
                .real => blk: {
                    const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
                    var lr: LinearReal = .{};
                    errdefer lr.deinit(self.allocator);
                    try lr.terms.append(self.allocator, .{ .var_id = rv, .coeff = 1.0 });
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
                .string => .{ .string = try self.smt.newStrVar() },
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
                const gt: euf_mod.TermId = switch (v) {
                    .uf => |u| u.term,
                    .datatype => |d| d.term,
                    .array => |ar| ar.term,
                    .string => |st| st,
                    .int => |*li| try self.intToEufTerm(li),
                    .bv => |bv| try self.smt.internSharedBvTerm(bv),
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
                    const gt: euf_mod.TermId = switch (v) {
                        .uf => |u| u.term,
                        .datatype => |d| d.term,
                        .array => |ar| ar.term,
                        .string => |st| st,
                        .int => |*li| try self.intToEufTerm(li),
                        .bv => |bv| try self.smt.internSharedBvTerm(bv),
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

    fn valToArrayArgTerm(self: *SmtLibRunner, v: *const EvalVal, kind: arrays_mod.ArrayElemKind, param: u32) SmtLibError!euf_mod.TermId {
        return switch (kind) {
            .uf => if (v.* == .uf and v.uf.sort_id == param) v.uf.term else error.TypeMismatch,
            .int => if (v.* == .int) try self.intToEufTerm(&v.int) else error.TypeMismatch,
            .bv => blk: {
                if (v.* != .bv or v.bv.width != @as(u8, @intCast(param))) return error.TypeMismatch;
                break :blk try self.smt.internSharedBvTerm(v.bv);
            },
            .bv_prop => blk: {
                const wb = try self.toWideBv(v);
                if (wb.width != @as(u8, @intCast(param))) return error.TypeMismatch;
                break :blk try self.smt.internSharedBvPropTerm(wb.width, wb.node);
            },
        };
    }

    fn evalArraySelect(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2) return error.ArityMismatch;
        var arr_v = try self.evalTerm(args[0]);
        defer arr_v.deinit(self.allocator);
        if (arr_v != .array) return error.TypeMismatch;
        const sort_id = arr_v.array.sort_id;
        const info = self.smt.arrays.sortInfo(sort_id);

        var idx_v = try self.evalTerm(args[1]);
        defer idx_v.deinit(self.allocator);
        const idx_term = try self.valToArrayArgTerm(&idx_v, info.spec.idx_kind, info.spec.idx_param);
        const sel_term = try self.smt.mkSelect(sort_id, arr_v.array.term, idx_term);

        return switch (info.spec.elem_kind) {
            .uf => .{ .uf = .{ .sort_id = info.spec.elem_param, .term = sel_term } },
            .int => blk: {
                const lv = self.smt.euf_to_lia_var.get(sel_term).?;
                var li: LinearInt = .{ .euf_term = sel_term };
                errdefer li.deinit(self.allocator);
                try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                break :blk .{ .int = li };
            },
            .bv => .{ .bv = self.smt.getSharedBvVal(sel_term).? },
            .bv_prop => blk: {
                const sp = self.smt.getSharedBvPropNode(sel_term).?;
                break :blk .{ .bv_wide = .{ .width = sp.width, .node = sp.node } };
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

        var idx_v = try self.evalTerm(args[1]);
        defer idx_v.deinit(self.allocator);
        const idx_term = try self.valToArrayArgTerm(&idx_v, info.spec.idx_kind, info.spec.idx_param);

        var val_v = try self.evalTerm(args[2]);
        defer val_v.deinit(self.allocator);
        const val_term = try self.valToArrayArgTerm(&val_v, info.spec.elem_kind, info.spec.elem_param);

        const st_term = try self.smt.mkStore(sort_id, arr_v.array.term, idx_term, val_term);
        return .{ .array = .{ .sort_id = sort_id, .term = st_term } };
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
        const s0_id = a0.array.sort_id;
        const s0_info = self.smt.arrays.sortInfo(s0_id);

        var s1_id: arrays_mod.ArraySortId = 0;
        var a1_term: euf_mod.TermId = 0;
        if (args.len == 2) {
            var a1 = try self.evalTerm(args[1]);
            defer a1.deinit(self.allocator);
            if (a1 != .array) return error.TypeMismatch;
            s1_id = a1.array.sort_id;
            a1_term = a1.array.term;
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

        const mp_term = try self.smt.mkMapArray(map_op, @intCast(args.len), a0.array.term, s0_id, a1_term, s1_id, res_sort_id);
        return .{ .array = .{ .sort_id = res_sort_id, .term = mp_term } };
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
            var def_v = try self.evalTerm(args[0]);
            defer def_v.deinit(self.allocator);
            const def_term = try self.valToArrayArgTerm(&def_v, info.spec.elem_kind, info.spec.elem_param);
            const ca_term = try self.smt.mkConstArray(sort_id, def_term);
            return .{ .array = .{ .sort_id = sort_id, .term = ca_term } };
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
            return .{ .bool_ = try self.mkLiaDivisibleLit(&iv, d_val) };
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
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av == .bv) return .{ .bv = try bv_mod.BvBuilder.bvExtract(av.bv, hi, lo) };
            if (av == .bv_wide) {
                if (hi < lo or hi >= av.bv_wide.width) return error.InvalidExtract;
                const nid = self.smt.bv_prop.bvExtract(av.bv_wide.node, hi, lo) catch return error.OutOfMemory;
                return .{ .bv_wide = .{ .width = hi - lo + 1, .node = nid } };
            }
            return error.TypeMismatch;
        }
        if (std.mem.eql(u8, op, "zero_extend")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const extra = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av == .bv and @as(u16, av.bv.width) + @as(u16, extra) <= 64 and !self.opt_bv_word_prop) {
                return .{ .bv = try bv_mod.BvBuilder.bvZeroExt(av.bv, extra) };
            }
            const wn = try self.toWideBv(&av);
            if (@as(u16, wn.width) + @as(u16, extra) > 128) return error.InvalidWidth;
            const nid = self.smt.bv_prop.bvZext(wn.node, extra) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = wn.width + extra, .node = nid } };
        }
        if (std.mem.eql(u8, op, "sign_extend")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const extra = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av == .bv and @as(u16, av.bv.width) + @as(u16, extra) <= 64 and !self.opt_bv_word_prop) {
                return .{ .bv = try bv_mod.BvBuilder.bvSignExt(av.bv, extra) };
            }
            const wn = try self.toWideBv(&av);
            if (@as(u16, wn.width) + @as(u16, extra) > 128) return error.InvalidWidth;
            const nid = self.smt.bv_prop.bvSext(wn.node, extra) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = wn.width + extra, .node = nid } };
        }
        if (std.mem.eql(u8, op, "re.^")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const cnt = std.fmt.parseInt(u32, idx_list[2].atom, 10) catch return error.ParseError;
            if (cnt > 256) return error.UnsupportedTerm;
            const sub_re = try self.evalRegex(args[0]);
            return .{ .reglan = try self.smt.strings.re.rePower(sub_re, cnt) };
        }
        if (std.mem.eql(u8, op, "re.loop")) {
            if (idx_list.len != 4 or args.len != 1 or idx_list[2] != .atom or idx_list[3] != .atom) return error.ParseError;
            const lo = std.fmt.parseInt(u32, idx_list[2].atom, 10) catch return error.ParseError;
            const hi = std.fmt.parseInt(u32, idx_list[3].atom, 10) catch return error.ParseError;
            if (hi > 256) return error.UnsupportedTerm;
            const sub_re = try self.evalRegex(args[0]);
            return .{ .reglan = try self.smt.strings.re.reLoop(sub_re, lo, hi) };
        }
        if (std.mem.eql(u8, op, "is")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const fidx = self.funs.get(idx_list[2].atom) orelse return error.UnknownSymbol;
            const decl = self.fun_list.items[fidx];
            if (decl.dt_role != .ctor) return error.TypeMismatch;
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av != .datatype or av.datatype.sort_id != decl.dt_role.ctor.dt_id) return error.TypeMismatch;
            return .{ .bool_ = try self.smt.mkDtTester(decl.dt_role.ctor.dt_id, decl.dt_role.ctor.ctor_idx, av.datatype.term) };
        }
        if (std.mem.eql(u8, op, "to_fp") or std.mem.eql(u8, op, "to_fp_unsigned") or std.mem.eql(u8, op, "to_fp_sat")) {
            if (idx_list.len != 4 or idx_list[2] != .atom or idx_list[3] != .atom) return error.ParseError;
            const eb = std.fmt.parseInt(u32, idx_list[2].atom, 10) catch return error.ParseError;
            const sb = std.fmt.parseInt(u32, idx_list[3].atom, 10) catch return error.ParseError;
            const fmt = fp_mod.FpFormat.fromEbSb(eb, sb) orelse return error.UnsupportedTerm;
            const is_unsigned = std.mem.eql(u8, op, "to_fp_unsigned");
            const is_satfinite = std.mem.eql(u8, op, "to_fp_sat");

            if (!is_unsigned and !is_satfinite and args.len == 1) {
                // `((_ to_fp eb sb) (_ BitVec m))` IEEE-754 bit-pattern reinterpretation!
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .bv or av.bv.width != fmt.info().width) return error.TypeMismatch;
                if (av.bv.isConst()) |raw| {
                    return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                }
                return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkNode(fmt, .{ .bv_bits = av.bv }) } };
            }

            if (args.len != 2) return error.ArityMismatch;
            const rm_id = try self.evalRoundingMode(args[0]);
            const concrete_rm: ?fp_mod.RoundingMode = switch (self.fp_engine.rm_nodes.items[rm_id]) {
                .concrete => |crm| crm,
                .symbolic_var => null,
            };

            if (!is_unsigned and concrete_rm != null) {
                if (tryParseExactRationalSExpr(args[1])) |rat| {
                    const raw = fp_mod.SoftFloat.fromRealRatioRm(concrete_rm.?, fmt, rat.num, rat.den, rat.neg);
                    return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                }
            }

            var av = try self.evalTerm(args[1]);
            defer av.deinit(self.allocator);
            switch (av) {
                .fp => |src_fp| {
                    if (is_unsigned) return error.TypeMismatch;
                    const src_nd = self.fp_engine.nodes.items[src_fp.node];
                    if (concrete_rm != null and src_nd.op == .const_) {
                        const pol: fp_mod.OverflowPolicy = if (is_satfinite) .satfinite else .ieee_or_nan;
                        const raw = fp_mod.SoftFloat.castRmPolicy(concrete_rm.?, src_fp.fmt, src_nd.op.const_, fmt, pol);
                        return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                    }
                    const nop: fp_mod.FpTheoryEngine.NodeOp = if (is_satfinite)
                        .{ .cast_satfinite = .{ .rm = rm_id, .src = src_fp.node } }
                    else
                        .{ .cast = .{ .rm = rm_id, .src = src_fp.node } };
                    const nid = try self.fp_engine.mkNode(fmt, nop);
                    return .{ .fp = .{ .fmt = fmt, .node = nid } };
                },
                .bv => |bval| {
                    if (concrete_rm != null) {
                        if (bval.isConst()) |c| {
                            const raw = if (is_unsigned)
                                fp_mod.SoftFloat.fromUnsignedIntRm(concrete_rm.?, fmt, c)
                            else blk: {
                                const w = bval.width;
                                const sign_mask = @as(u64, 1) << @intCast(w - 1);
                                const sval: i128 = if ((c & sign_mask) != 0)
                                    @as(i128, c) - (@as(i128, 1) << @intCast(w))
                                else
                                    @as(i128, c);
                                break :blk fp_mod.SoftFloat.fromSignedIntRm(concrete_rm.?, fmt, sval);
                            };
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                        }
                    }
                    const nid = try self.fp_engine.mkNode(fmt, .{ .bv_conv = .{ .rm = rm_id, .src_bv = bval, .is_signed = !is_unsigned } });
                    return .{ .fp = .{ .fmt = fmt, .node = nid } };
                },
                .int => |*li| {
                    if (is_unsigned) return error.TypeMismatch;
                    if (concrete_rm != null) {
                        if (li.isConst()) |ic| {
                            const raw = fp_mod.SoftFloat.fromSignedIntRm(concrete_rm.?, fmt, ic);
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                        }
                    }
                    return error.UnsupportedTerm;
                },
                .real => |*lr| {
                    if (is_unsigned) return error.TypeMismatch;
                    if (concrete_rm != null) {
                        if (lr.isConst()) |rc| {
                            const raw = fp_mod.SoftFloat.castRm(concrete_rm.?, .f64, @bitCast(rc), fmt);
                            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                        }
                    }
                    return error.UnsupportedTerm;
                },
                else => return error.TypeMismatch,
            }
        }
        return error.UnsupportedTerm;
    }

    fn evalString(self: *SmtLibRunner, s: SExpr) SmtLibError!euf_mod.TermId {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .string) return error.TypeMismatch;
        return v.string;
    }

    fn evalRegex(self: *SmtLibRunner, s: SExpr) SmtLibError!str_mod.RegexId {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .reglan) return error.TypeMismatch;
        return v.reglan;
    }

    fn intToLiaVar(self: *SmtLibRunner, s: SExpr) SmtLibError!u32 {
        var li = try self.evalInt(s);
        defer li.deinit(self.allocator);
        if (li.terms.items.len == 1 and li.terms.items[0].coeff == 1 and li.constant == 0) {
            return li.terms.items[0].var_id;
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
        return pv;
    }

    fn liaVarToEvalInt(self: *SmtLibRunner, lv: u32) Allocator.Error!EvalVal {
        var li: LinearInt = .{};
        errdefer li.deinit(self.allocator);
        try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
        return .{ .int = li };
    }

    fn tryEvalStrRegexOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!?EvalVal {
        if (std.mem.eql(u8, op, "str.++")) {
            if (args.len == 0) return .{ .string = try self.smt.mkStrLiteral("") };
            const parts = try self.allocator.alloc(euf_mod.TermId, args.len);
            defer self.allocator.free(parts);
            for (args, 0..) |a, i| parts[i] = try self.evalString(a);
            return .{ .string = try self.smt.mkStrConcat(parts) };
        }
        if (std.mem.eql(u8, op, "str.len")) {
            if (args.len != 1) return error.ArityMismatch;
            const lv = try self.smt.mkStrLen(try self.evalString(args[0]));
            return try self.liaVarToEvalInt(lv);
        }
        if (std.mem.eql(u8, op, "str.substr")) {
            if (args.len != 3) return error.ArityMismatch;
            const src = try self.evalString(args[0]);
            const off_v = try self.intToLiaVar(args[1]);
            const req_v = try self.intToLiaVar(args[2]);
            return .{ .string = try self.smt.mkStrSubstr(src, off_v, req_v) };
        }
        if (std.mem.eql(u8, op, "str.indexof")) {
            if (args.len != 3) return error.ArityMismatch;
            const s = try self.evalString(args[0]);
            const sub = try self.evalString(args[1]);
            const off_v = try self.intToLiaVar(args[2]);
            const rv = try self.smt.mkStrIndexOf(s, sub, off_v);
            return try self.liaVarToEvalInt(rv);
        }
        if (std.mem.eql(u8, op, "str.contains")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrPred(.contains, try self.evalString(args[0]), try self.evalString(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.prefixof")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrPred(.prefixof, try self.evalString(args[0]), try self.evalString(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.suffixof")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrPred(.suffixof, try self.evalString(args[0]), try self.evalString(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.replace")) {
            if (args.len != 3) return error.ArityMismatch;
            return .{ .string = try self.smt.mkStrReplace(
                try self.evalString(args[0]),
                try self.evalString(args[1]),
                try self.evalString(args[2]),
            ) };
        }
        if (std.mem.eql(u8, op, "str.to_int") or std.mem.eql(u8, op, "str.to.int")) {
            if (args.len != 1) return error.ArityMismatch;
            const rv = try self.smt.mkStrToInt(try self.evalString(args[0]));
            return try self.liaVarToEvalInt(rv);
        }
        if (std.mem.eql(u8, op, "str.from_int") or std.mem.eql(u8, op, "str.from.int") or std.mem.eql(u8, op, "int.to.str")) {
            if (args.len != 1) return error.ArityMismatch;
            const nv = try self.intToLiaVar(args[0]);
            return .{ .string = try self.smt.mkStrFromInt(nv) };
        }
        if (std.mem.eql(u8, op, "str.in_re") or std.mem.eql(u8, op, "str.in.re")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrInRe(try self.evalString(args[0]), try self.evalRegex(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.to_re") or std.mem.eql(u8, op, "str.to.re")) {
            if (args.len != 1) return error.ArityMismatch;
            if (args[0] != .str_lit) return error.UnsupportedTerm;
            return .{ .reglan = try self.smt.strings.re.reLiteral(args[0].str_lit) };
        }
        if (std.mem.eql(u8, op, "re.none")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = self.smt.strings.re.reNone() };
        }
        if (std.mem.eql(u8, op, "re.all")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = self.smt.strings.re.reAll() };
        }
        if (std.mem.eql(u8, op, "re.allchar")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = self.smt.strings.re.reAllChar() };
        }
        if (std.mem.eql(u8, op, "re.++")) {
            if (args.len == 0) return .{ .reglan = self.smt.strings.re.reEps() };
            var acc = try self.evalRegex(args[0]);
            for (args[1..]) |a| acc = try self.smt.strings.re.reConcat(acc, try self.evalRegex(a));
            return .{ .reglan = acc };
        }
        if (std.mem.eql(u8, op, "re.union")) {
            if (args.len == 0) return .{ .reglan = self.smt.strings.re.reNone() };
            var acc = try self.evalRegex(args[0]);
            for (args[1..]) |a| acc = try self.smt.strings.re.reUnion(acc, try self.evalRegex(a));
            return .{ .reglan = acc };
        }
        if (std.mem.eql(u8, op, "re.inter")) {
            if (args.len == 0) return .{ .reglan = self.smt.strings.re.reAll() };
            var acc = try self.evalRegex(args[0]);
            for (args[1..]) |a| acc = try self.smt.strings.re.reInter(acc, try self.evalRegex(a));
            return .{ .reglan = acc };
        }
        if (std.mem.eql(u8, op, "re.comp")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reComp(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.diff")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reDiff(try self.evalRegex(args[0]), try self.evalRegex(args[1])) };
        }
        if (std.mem.eql(u8, op, "re.*")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reStar(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.+")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.rePlus(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.opt")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reOpt(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.range")) {
            if (args.len != 2 or args[0] != .str_lit or args[1] != .str_lit) return error.ParseError;
            const lo_s = args[0].str_lit;
            const hi_s = args[1].str_lit;
            if (lo_s.len != 1 or hi_s.len != 1) return error.TypeMismatch;
            return .{ .reglan = try self.smt.strings.re.reRange(lo_s[0], hi_s[0]) };
        }
        return null;
    }

    fn toWideBv(self: *SmtLibRunner, v: *const EvalVal) SmtLibError!struct { width: u8, node: bv_prop_mod.NodeId } {
        switch (v.*) {
            .bv_wide => |bw| return .{ .width = bw.width, .node = bw.node },
            .bv => |b| {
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
        if (b_opt == null) {
            const nid = if (std.mem.eql(u8, op, "bvnot"))
                (self.smt.bv_prop.bvNot(wa.node) catch return error.OutOfMemory)
            else
                (self.smt.bv_prop.bvNeg(wa.node) catch return error.OutOfMemory);
            return .{ .bv_wide = .{ .width = wa.width, .node = nid } };
        }
        const wb = try self.toWideBv(b_opt.?);
        if (std.mem.eql(u8, op, "concat")) {
            if (@as(u16, wa.width) + @as(u16, wb.width) > 128) return error.InvalidWidth;
            const nid = self.smt.bv_prop.bvConcat(wa.node, wb.node) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = wa.width + wb.width, .node = nid } };
        }
        if (wa.width != wb.width) return error.WidthMismatch;
        if (std.mem.eql(u8, op, "bvadd")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvAdd(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvsub")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSub(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvmul")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvMul(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvudiv")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvUdiv(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvurem")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvUrem(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvsdiv")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSdiv(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvsrem")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSrem(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvsmod")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvSmod(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvand")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvAnd(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvor")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvOr(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvxor")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvXor(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvshl")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvShl(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvlshr")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvLshr(wa.node, wb.node) catch return error.OutOfMemory } };
        if (std.mem.eql(u8, op, "bvashr")) return .{ .bv_wide = .{ .width = wa.width, .node = self.smt.bv_prop.bvAshr(wa.node, wb.node) catch return error.OutOfMemory } };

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
        return .{ .bool_ = try self.smt.mkBvPropPred(pred) };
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
                    return .{ .int = .{ .constant = @intCast(raw) } };
                }
                const lv = try self.smt.mkBvProp2Nat(bw.node);
                return try self.liaVarToEvalInt(lv);
            },
            .bv => |bval| {
                if (bval.isConst()) |cval| {
                    return .{ .int = .{ .constant = @intCast(cval) } };
                }
                var out: LinearInt = .{};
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
                return .{ .bv = try bv_mod.BvBuilder.bvConst(w, @truncate(raw)) };
            }
            const nid = self.smt.bv_prop.bvConst(raw, w) catch return error.OutOfMemory;
            return .{ .bv_wide = .{ .width = w, .node = nid } };
        }

        if (w > 64 or self.opt_bv_word_prop) {
            if (w > 126) return error.InvalidWidth;
            const lv = try self.linearIntToLiaVar(&li);
            const nid = try self.smt.mkInt2BvProp(w, lv);
            return .{ .bv_wide = .{ .width = w, .node = nid } };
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
        return .{ .bv = res_bv };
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
            var a0 = try self.evalTerm(args[0]);
            defer a0.deinit(self.allocator);
            if (a0 == .bv_wide) return try self.tryEvalWideBvOp(op, &a0, null);
            if (a0 != .bv) return error.TypeMismatch;
            if (std.mem.eql(u8, op, "bvnot")) return .{ .bv = self.smt.bv.bvNot(a0.bv) };
            return .{ .bv = try self.smt.bv.bvNeg(a0.bv) };
        }

        if (args.len != 2) return error.ArityMismatch;
        var a0 = try self.evalTerm(args[0]);
        defer a0.deinit(self.allocator);
        var a1 = try self.evalTerm(args[1]);
        defer a1.deinit(self.allocator);
        if (a0 == .bv_wide or a1 == .bv_wide or
            (std.mem.eql(u8, op, "concat") and a0 == .bv and a1 == .bv and @as(u16, a0.bv.width) + @as(u16, a1.bv.width) > 64))
        {
            return try self.tryEvalWideBvOp(op, &a0, &a1);
        }
        if (a0 != .bv or a1 != .bv) return error.TypeMismatch;
        const x = a0.bv;
        const y = a1.bv;
        if (std.mem.eql(u8, op, "concat")) return .{ .bv = try bv_mod.BvBuilder.bvConcat(x, y) };
        if (std.mem.eql(u8, op, "bvadd")) return .{ .bv = try self.smt.bv.bvAdd(x, y) };
        if (std.mem.eql(u8, op, "bvsub")) return .{ .bv = try self.smt.bv.bvSub(x, y) };
        if (std.mem.eql(u8, op, "bvmul")) return .{ .bv = try self.smt.bv.bvMul(x, y) };
        if (std.mem.eql(u8, op, "bvudiv")) return .{ .bv = try self.smt.bv.bvUdiv(x, y) };
        if (std.mem.eql(u8, op, "bvurem")) return .{ .bv = try self.smt.bv.bvUrem(x, y) };
        if (std.mem.eql(u8, op, "bvsdiv")) return .{ .bv = try self.smt.bv.bvSdiv(x, y) };
        if (std.mem.eql(u8, op, "bvsrem")) return .{ .bv = try self.smt.bv.bvSrem(x, y) };
        if (std.mem.eql(u8, op, "bvsmod")) return .{ .bv = try self.smt.bv.bvSmod(x, y) };
        if (std.mem.eql(u8, op, "bvand")) return .{ .bv = try self.smt.bv.bvAnd(x, y) };
        if (std.mem.eql(u8, op, "bvor")) return .{ .bv = try self.smt.bv.bvOr(x, y) };
        if (std.mem.eql(u8, op, "bvxor")) return .{ .bv = try self.smt.bv.bvXor(x, y) };
        if (std.mem.eql(u8, op, "bvshl")) return .{ .bv = try self.smt.bv.bvShl(x, y) };
        if (std.mem.eql(u8, op, "bvlshr")) return .{ .bv = try self.smt.bv.bvLshr(x, y) };
        if (std.mem.eql(u8, op, "bvashr")) return .{ .bv = try self.smt.bv.bvAshr(x, y) };
        if (std.mem.eql(u8, op, "bvult")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUlt(x, y)) };
        if (std.mem.eql(u8, op, "bvule")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUle(x, y)) };
        if (std.mem.eql(u8, op, "bvugt")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUgt(x, y)) };
        if (std.mem.eql(u8, op, "bvuge")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUge(x, y)) };
        if (std.mem.eql(u8, op, "bvslt")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSlt(x, y)) };
        if (std.mem.eql(u8, op, "bvsle")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSle(x, y)) };
        if (std.mem.eql(u8, op, "bvsgt")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSgt(x, y)) };
        if (std.mem.eql(u8, op, "bvsge")) return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSle(y, x)) };
        return null;
    }

    fn evalUfApp(self: *SmtLibRunner, fidx: usize, args: []const SExpr) SmtLibError!EvalVal {
        const decl = self.fun_list.items[fidx];
        if (args.len != decl.arg_sorts.len) return error.ArityMismatch;

        switch (decl.dt_role) {
            .tester => |t| {
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .datatype or av.datatype.sort_id != t.dt_id) return error.TypeMismatch;
                return .{ .bool_ = try self.smt.mkDtTester(t.dt_id, t.ctor_idx, av.datatype.term) };
            },
            .selector => |s| {
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .datatype or av.datatype.sort_id != s.dt_id) return error.TypeMismatch;
                const sel_t = try self.smt.mkDtSelect(s.dt_id, s.ctor_idx, s.field_idx, av.datatype.term);
                return self.dtFieldTermToVal(sel_t, decl.ret_sort);
            },
            .ctor => |c| {
                const euf_args = try self.allocator.alloc(euf_mod.TermId, args.len);
                defer self.allocator.free(euf_args);
                for (args, decl.arg_sorts, 0..) |arg, expected_sort, idx| {
                    var v = try self.evalTerm(arg);
                    defer v.deinit(self.allocator);
                    if (!v.sortOf().eql(expected_sort)) return error.TypeMismatch;
                    euf_args[idx] = try self.valToDtFieldTerm(&v);
                }
                const ctor_t = try self.smt.mkDtConstruct(c.dt_id, c.ctor_idx, euf_args);
                return .{ .datatype = .{ .sort_id = c.dt_id, .term = ctor_t } };
            },
            .none => {},
        }

        const euf_args = try self.allocator.alloc(euf_mod.TermId, args.len);
        defer self.allocator.free(euf_args);

        for (args, decl.arg_sorts, 0..) |arg, expected_sort, idx| {
            var v = try self.evalTerm(arg);
            defer v.deinit(self.allocator);
            if (!v.sortOf().eql(expected_sort)) return error.TypeMismatch;
            euf_args[idx] = try self.valToDtFieldTerm(&v);
        }

        const app_term = try self.smt.mkEufApp(decl.func_id, euf_args);
        return self.dtFieldTermToVal(app_term, decl.ret_sort);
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
        return switch (a.*) {
            .bool_ => |la| try self.smt.mkIff(la, b.bool_),
            .uf => |ua| try self.smt.mkEufEq(ua.term, b.uf.term),
            .array => |aa| try self.smt.mkEufEq(aa.term, b.array.term),
            .datatype => |da| try self.smt.mkEufEq(da.term, b.datatype.term),
            .string => |sa| try self.smt.mkEufEq(sa, b.string),
            .reglan => error.UnsupportedTerm,
            .fp => |fa| try self.mkFpAtomLit(.smt_eq, fa.node, b.fp.node),
            .rounding_mode => |rma| try self.evalRmEq(rma, b.rounding_mode),
            .real => |*ra| try self.evalRealEq(ra, &b.real),
            .bv => |ba| if (b.* == .bv_wide) blk: {
                const wa = try self.toWideBv(a);
                if (wa.width != b.bv_wide.width) return error.WidthMismatch;
                break :blk try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(wa.node, b.bv_wide.node) catch return error.OutOfMemory);
            } else try self.smt.blastBvPred(try self.smt.bv.bvEq(ba, b.bv)),
            .bv_wide => |bwa| blk: {
                const wb = try self.toWideBv(b);
                if (bwa.width != wb.width) return error.WidthMismatch;
                break :blk try self.smt.mkBvPropPred(self.smt.bv_prop.bvEq(bwa.node, wb.node) catch return error.OutOfMemory);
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
        return v.bv;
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
        if (!self.opt_produce_proofs and !self.smt.enable_proof_log and self.nra_solver.vars.items.len == 0) return;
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
                if (va == .int and vb == .int) {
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
        if (args.len != 4 or args[0] != .atom or args[1] != .list) return error.ParseError;
        const fname = args[0].atom;
        const binders = args[1].list;
        const ret_s = try self.parseSort(args[2]);

        const name_copy = try self.allocator.dupe(u8, fname);
        errdefer self.allocator.free(name_copy);
        const pnames = try self.allocator.alloc([]u8, binders.len);
        var pbuilt: usize = 0;
        errdefer {
            for (pnames[0..pbuilt]) |pn| self.allocator.free(pn);
            self.allocator.free(pnames);
        }
        const psorts = try self.allocator.alloc(Sort, binders.len);
        errdefer self.allocator.free(psorts);

        for (binders, 0..) |b, i| {
            if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
            pnames[i] = try self.allocator.dupe(u8, b.list[0].atom);
            pbuilt = i + 1;
            psorts[i] = try self.parseSort(b.list[1]);
        }
        var body_owned = try OwnedSExpr.fromBorrowed(self.allocator, args[3]);
        errdefer body_owned.deinit(self.allocator);

        const idx = self.defined_fun_list.items.len;
        try self.defined_fun_list.append(self.allocator, .{
            .name = name_copy,
            .params = pnames,
            .param_sorts = psorts,
            .ret_sort = ret_s,
            .body = body_owned,
        });
        errdefer _ = self.defined_fun_list.pop();
        try self.defined_funs.put(self.allocator, name_copy, idx);
    }

    fn evalDefinedFun(self: *SmtLibRunner, df_idx: usize, args: []const SExpr) SmtLibError!EvalVal {
        const df = self.defined_fun_list.items[df_idx];
        if (args.len != df.params.len) return error.ArityMismatch;
        const mark = self.let_env.items.len;
        defer {
            while (self.let_env.items.len > mark) {
                var popped = self.let_env.pop().?;
                popped.val.deinit(self.allocator);
            }
        }
        var evaled: std.ArrayList(struct { name: []const u8, val: EvalVal }) = .empty;
        defer {
            for (evaled.items) |*e| e.val.deinit(self.allocator);
            evaled.deinit(self.allocator);
        }
        for (args, 0..) |arg_s, i| {
            var v = try self.evalTerm(arg_s);
            errdefer v.deinit(self.allocator);
            if (df.param_sorts[i] == .real and v == .int) {
                const rv = try self.intToReal(&v.int);
                v.deinit(self.allocator);
                v = .{ .real = rv };
            }
            if (!v.sortOf().eql(df.param_sorts[i])) return error.TypeMismatch;
            try evaled.append(self.allocator, .{ .name = df.params[i], .val = v });
        }
        while (evaled.items.len > 0) {
            var b = evaled.orderedRemove(0);
            errdefer b.val.deinit(self.allocator);
            try self.let_env.append(self.allocator, .{ .name = b.name, .val = b.val });
        }
        var borrowed = try df.body.toBorrowed(self.allocator);
        defer borrowed.deinit(self.allocator);
        var out = try self.evalTerm(borrowed);
        errdefer out.deinit(self.allocator);
        if (df.ret_sort == .real and out == .int) {
            const rv = try self.intToReal(&out.int);
            out.deinit(self.allocator);
            out = .{ .real = rv };
        }
        return out;
    }

    /// `(define-fun-rec fname ((x1 S1) ...) Ret body)` -> declares UF `fname` + universal MBQI/E-matching axiom!
    fn handleDefineFunRec(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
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
                return switch (v) {
                    .bool_ => |l| self.smt.mbqi.addTerm(.{ .ground_bool = l }),
                    .bv => |b| self.smt.mbqi.addTerm(.{ .ground_bv = b }),
                    .uf => |u| self.smt.mbqi.addTerm(.{ .ground_uf = .{ .sort_id = u.sort_id, .term = u.term } }),
                    .int => |*li| blk: {
                        if (li.isConst()) |c| break :blk try self.smt.mbqi.addTerm(.{ .int_const = c });
                        if (li.terms.items.len == 1 and li.terms.items[0].coeff == 1 and li.constant == 0) {
                            break :blk try self.smt.mbqi.addTerm(.{ .ground_int = li.terms.items[0].var_id });
                        }
                        const pv = try self.intToLiaVar(s);
                        break :blk try self.smt.mbqi.addTerm(.{ .ground_int = pv });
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
                        .arr_term = arr_v.array.term,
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

    fn intToReal(self: *SmtLibRunner, li: *const LinearInt) SmtLibError!LinearReal {
        _ = self;
        if (li.isConst()) |c| {
            return .{ .constant = @floatFromInt(c) };
        }
        return error.TypeMismatch;
    }

    fn evalAsReal(self: *SmtLibRunner, s: SExpr) SmtLibError!LinearReal {
        var v = try self.evalTerm(s);
        if (v == .real) return v.real;
        defer v.deinit(self.allocator);
        if (v == .int) return self.intToReal(&v.int);
        return error.TypeMismatch;
    }

    fn realToVar(self: *SmtLibRunner, lr: *const LinearReal) SmtLibError!u32 {
        if (lr.terms.items.len == 1 and @abs(lr.terms.items[0].coeff - 1.0) < 1e-15 and @abs(lr.constant) < 1e-15) {
            return lr.terms.items[0].var_id;
        }
        const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
        var eq_t: std.ArrayList(nia_mod.NraSolver.Term) = .empty;
        defer eq_t.deinit(self.allocator);
        try eq_t.append(self.allocator, .{ .var_id = rv, .coeff = 1.0 });
        for (lr.terms.items) |t| try eq_t.append(self.allocator, .{ .var_id = t.var_id, .coeff = -t.coeff });
        try self.nra_solver.addEq(eq_t.items, lr.constant);
        return rv;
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
                var acc: LinearReal = .{};
                errdefer acc.deinit(self.allocator);
                for (vals) |*v| {
                    var rv = if (v.* == .real) try v.real.clone(self.allocator) else if (v.* == .int) try self.intToReal(&v.int) else return error.TypeMismatch;
                    defer rv.deinit(self.allocator);
                    try acc.addScaled(self.allocator, &rv, 1.0);
                }
                return .{ .real = acc };
            }
            if (std.mem.eql(u8, op, "-")) {
                if (vals.len == 1) {
                    var a = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
                    defer a.deinit(self.allocator);
                    var out: LinearReal = .{};
                    errdefer out.deinit(self.allocator);
                    try out.addScaled(self.allocator, &a, -1.0);
                    return .{ .real = out };
                }
                var acc = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
                errdefer acc.deinit(self.allocator);
                for (vals[1..]) |*v| {
                    var rv = if (v.* == .real) try v.real.clone(self.allocator) else if (v.* == .int) try self.intToReal(&v.int) else return error.TypeMismatch;
                    defer rv.deinit(self.allocator);
                    try acc.addScaled(self.allocator, &rv, -1.0);
                }
                return .{ .real = acc };
            }
            // `*` over Real (arbitrary degree via bilinear/square variables!)
            if (vals.len < 2) return error.ArityMismatch;
            var acc = if (vals[0] == .real) try vals[0].real.clone(self.allocator) else if (vals[0] == .int) try self.intToReal(&vals[0].int) else return error.TypeMismatch;
            errdefer acc.deinit(self.allocator);
            for (vals[1..]) |*v| {
                var nxt = if (v.* == .real) try v.real.clone(self.allocator) else if (v.* == .int) try self.intToReal(&v.int) else return error.TypeMismatch;
                defer nxt.deinit(self.allocator);
                if (acc.isConst()) |ca| {
                    var res: LinearReal = .{};
                    errdefer res.deinit(self.allocator);
                    try res.addScaled(self.allocator, &nxt, ca);
                    acc.deinit(self.allocator);
                    acc = res;
                } else if (nxt.isConst()) |cb| {
                    var res: LinearReal = .{};
                    errdefer res.deinit(self.allocator);
                    try res.addScaled(self.allocator, &acc, cb);
                    acc.deinit(self.allocator);
                    acc = res;
                } else {
                    const va = try self.realToVar(&acc);
                    const vb = try self.realToVar(&nxt);
                    const pv = try self.internNraProd(va, vb);
                    acc.deinit(self.allocator);
                    acc = .{};
                    try acc.terms.append(self.allocator, .{ .var_id = pv, .coeff = 1.0 });
                }
            }
            return .{ .real = acc };
        }

        // Pure Integer LIA path:
        for (vals) |v| if (v != .int) return error.TypeMismatch;
        if (std.mem.eql(u8, op, "+")) {
            var acc = try vals[0].int.clone(self.allocator);
            errdefer acc.deinit(self.allocator);
            for (vals[1..]) |*v| try acc.addScaled(self.allocator, &v.int, 1);
            return .{ .int = acc };
        }
        if (std.mem.eql(u8, op, "-")) {
            if (vals.len == 1) {
                var zero: LinearInt = .{};
                errdefer zero.deinit(self.allocator);
                try zero.addScaled(self.allocator, &vals[0].int, -1);
                return .{ .int = zero };
            }
            var acc = try vals[0].int.clone(self.allocator);
            errdefer acc.deinit(self.allocator);
            for (vals[1..]) |*v| try acc.addScaled(self.allocator, &v.int, -1);
            return .{ .int = acc };
        }
        if (vals.len < 2) return error.ArityMismatch;
        var acc = try vals[0].int.clone(self.allocator);
        errdefer acc.deinit(self.allocator);
        for (vals[1..]) |*v| {
            if (acc.isConst()) |c| {
                var res: LinearInt = .{};
                errdefer res.deinit(self.allocator);
                try res.addScaled(self.allocator, &v.int, c);
                acc.deinit(self.allocator);
                acc = res;
            } else if (v.int.isConst()) |c| {
                var res: LinearInt = .{};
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

    fn mkNraAtom(self: *SmtLibRunner, terms: []const nia_mod.NraSolver.Term, rhs: f64, strict_pos: bool, strict_neg: bool) SmtLibError!sat.Lit {
        const lit = try self.smt.newBoolVar();
        const copy = try self.allocator.dupe(nia_mod.NraSolver.Term, terms);
        errdefer self.allocator.free(copy);
        try self.nra_atoms.append(self.allocator, .{
            .pos_lit = lit,
            .terms = copy,
            .rhs = rhs,
            .strict_pos = strict_pos,
            .strict_neg = strict_neg,
        });
        return lit;
    }

    fn mkNraEqLit(self: *SmtLibRunner, lr: *const LinearReal, rv: u32) SmtLibError!sat.Lit {
        var vr: LinearReal = .{};
        defer vr.deinit(self.allocator);
        try vr.terms.append(self.allocator, .{ .var_id = rv, .coeff = 1.0 });
        return self.evalRealEq(lr, &vr);
    }

    fn evalRealEq(self: *SmtLibRunner, a: *const LinearReal, b: *const LinearReal) SmtLibError!sat.Lit {
        const le = try self.evalRealCmp("<=", a, b);
        const ge = try self.evalRealCmp(">=", a, b);
        return self.smt.mkAnd(le, ge);
    }

    fn evalRealCmp(self: *SmtLibRunner, op: []const u8, a: *const LinearReal, b: *const LinearReal) SmtLibError!sat.Lit {
        var diff = try a.clone(self.allocator);
        defer diff.deinit(self.allocator);
        try diff.addScaled(self.allocator, b, -1.0); // a - b
        if (std.mem.eql(u8, op, "<=")) {
            return self.mkNraAtom(diff.terms.items, -diff.constant, false, true);
        }
        if (std.mem.eql(u8, op, "<")) {
            return self.mkNraAtom(diff.terms.items, -diff.constant, true, false);
        }
        if (std.mem.eql(u8, op, ">=")) {
            var neg_d: LinearReal = .{};
            defer neg_d.deinit(self.allocator);
            try neg_d.addScaled(self.allocator, &diff, -1.0);
            return self.mkNraAtom(neg_d.terms.items, -neg_d.constant, false, true);
        }
        var neg_d: LinearReal = .{};
        defer neg_d.deinit(self.allocator);
        try neg_d.addScaled(self.allocator, &diff, -1.0);
        return self.mkNraAtom(neg_d.terms.items, -neg_d.constant, true, false);
    }

    // --- `check-sat`, `check-sat-assuming`, Portfolio, QF_NRA, & UNSAT Core ---

    fn handleCheckSatAssuming(self: *SmtLibRunner, items: []const SExpr) SmtLibError!smt_mod.SolveResult {
        var assumps: std.ArrayList(sat.Lit) = .empty;
        defer assumps.deinit(self.allocator);
        try assumps.ensureTotalCapacity(self.allocator, items.len);

        for (items) |it| {
            const lit = try self.evalBool(it);
            self.smt.sat.freezeVar(sat.varOf(lit));
            assumps.appendAssumeCapacity(lit);
        }

        const res = try self.runCheckSatOrOptimize(assumps.items);
        if (res != .unsat or items.len == 0) {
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
        if (self.nra_solver.vars.items.len > 0 or self.smt.bv_prop_atoms.items.len > 0) return false;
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
    pub fn buildProof(self: *const SmtLibRunner, allocator: Allocator) Allocator.Error!proof_io.OwnedProofBundle {
        if (self.last_portfolio_proof) |*pb| {
            const bin = try proof_io.serializeBinary(allocator, pb.asProblem(), pb.cert);
            defer allocator.free(bin);
            return proof_io.deserializeBinary(allocator, bin) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.InvalidFormat, error.UnexpectedEof => unreachable,
            };
        }
        var direct = try self.smt.buildProof(allocator);
        var owns_direct = true;
        errdefer if (owns_direct) direct.deinit();
        if (try direct.verifyChecked()) {
            owns_direct = false;
            return direct;
        }
        if (self.in_core_replay or self.replay_log.items.len == 0) {
            owns_direct = false;
            return direct;
        }
        owns_direct = false;
        direct.deinit();
        return self.replayCoreProof(allocator);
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
        if (self.nra_solver.vars.items.len > 0) {
            return self.solveNraLoop(assumps);
        }
        return self.smt.checkSatWithAssumptions(assumps);
    }

    fn runCheckSatOrOptimize(self: *SmtLibRunner, extra_assumptions: []const sat.Lit) SmtLibError!smt_mod.SolveResult {
        if (self.last_portfolio_proof) |*pb| {
            pb.deinit();
            self.last_portfolio_proof = null;
        }
        self.last_obj_outcomes.clearRetainingCapacity();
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

        // Gather tracked `:named` core assumptions + `extra_assumptions`:
        var all_assumps: std.ArrayList(sat.Lit) = .empty;
        defer all_assumps.deinit(self.allocator);
        for (self.named_assertions.items) |na| {
            if (na.tracked_in_core) try all_assumps.append(self.allocator, na.lit);
        }
        try all_assumps.appendSlice(self.allocator, extra_assumptions);

        if (self.soft_clauses.items.len == 0 and self.objectives.items.len == 0) {
            if (self.canUsePurePortfolio(all_assumps.items) and
                self.fp_engine.atoms.items.len == 0 and self.fp_engine.var_nodes.items.len == 0 and
                self.nra_solver.vars.items.len == 0)
            {
                return self.runPortfolioCheckSat();
            }
            const res = try self.runCheckSatRaw(all_assumps.items);
            if (res == .unsat) {
                try self.populateMinimizedNamedUnsatCore(extra_assumptions);
            }
            return res;
        }

        if (self.soft_clauses.items.len > 0) {
            var maxsmt = omt_mod.MaxSmtOptimizer.init(self.allocator, &self.smt);
            defer maxsmt.deinit();
            for (self.soft_clauses.items) |sc| try maxsmt.addSoft(sc.lit, sc.weight);
            var mres = try maxsmt.solve();
            defer mres.deinit(self.allocator);
            switch (mres) {
                .unsat => return .unsat,
                .unknown => return .unknown,
                .optimal => |opt| self.last_maxsmt_cost = opt.cost,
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
        if (outs.len == 0) return self.smt.checkSatWithAssumptions(all_assumps.items);
        return switch (outs[0]) {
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
                const lv = self.smt.sat.litVal(na.pos_lit);
                if (lv == .true_) {
                    try active_indices.append(self.allocator, idx);
                    try active_signs.append(self.allocator, true);
                } else if (lv == .false_) {
                    try active_indices.append(self.allocator, idx);
                    try active_signs.append(self.allocator, false);
                }
            }

            const nres: nia_mod.NraSolver.Result = blk: {
                if (self.trans_defs.items.len > 0) {
                    break :blk try self.solveNraViaTrans(active_indices.items, active_signs.items);
                }
                if (try self.trySolveNraViaNlsat(active_indices.items, active_signs.items)) |cad_res| {
                    break :blk cad_res;
                }
                var sub = try self.buildNraSubSolver(active_indices.items, active_signs.items, strict_delta);
                defer sub.deinit();
                break :blk try sub.solve();
            };

            switch (nres) {
                .sat => |pt| {
                    if (self.last_nra_model) |old_pt| self.allocator.free(old_pt);
                    self.last_nra_model = pt;
                    return .sat;
                },
                .unknown => return .unknown,
                .unsat => {
                    if (active_indices.items.len == 0) return .unsat;
                    // Block this inconsistent real theory assignment at level 0!
                    self.smt.sat.backtrack(0);
                    self.smt.backtrack(0);
                    const saved_scopes = self.smt.sat.scope_lits.items.len;
                    self.smt.sat.scope_lits.items.len = 0;
                    defer self.smt.sat.scope_lits.items.len = saved_scopes;

                    var block_cl: std.ArrayList(sat.Lit) = .empty;
                    defer block_cl.deinit(self.allocator);
                    for (active_indices.items, active_signs.items) |aidx, is_pos| {
                        const plit = self.nra_atoms.items[aidx].pos_lit;
                        try block_cl.append(self.allocator, if (is_pos) sat.neg(plit) else plit);
                    }
                    try self.smt.assertClause(block_cl.items);
                },
            }
        }
        return .unknown;
    }

    fn ensureNlsatCache(self: *SmtLibRunner) Allocator.Error!?*NlsatCache {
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
            }
            built_vp = v + 1;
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
    fn trySolveNraViaNlsat(
        self: *SmtLibRunner,
        idxs: []const usize,
        signs: []const bool,
    ) Allocator.Error!?nia_mod.NraSolver.Result {
        const nc = (try self.ensureNlsatCache()) orelse return null;
        const n = nc.synced_vars;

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
            errdefer acc.deinit(self.allocator);
            for (na.terms) |t| {
                var sc = try nc.var_polys[t.var_id].scale(self.allocator, t.coeff);
                defer sc.deinit(self.allocator);
                const next = try nlsat_mod.MultiPoly.add(self.allocator, acc, sc);
                acc.deinit(self.allocator);
                acc = next;
            }

            if (is_pos) {
                if (na.strict_pos) {
                    defer acc.deinit(self.allocator);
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
                            defer acc.deinit(self.allocator);
                            try nc.cad.assertPoly(removed, .eq);
                            upgraded = true;
                            break;
                        }
                    }
                    if (!upgraded) {
                        try pending_le.append(self.allocator, acc);
                    }
                }
            } else {
                defer acc.deinit(self.allocator);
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

    fn writeGetValue(self: *SmtLibRunner, exprs: []const SExpr, writer: anytype) SmtLibError!void {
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

    fn evalAndWriteModelValue(self: *SmtLibRunner, ex: SExpr, writer: anytype) SmtLibError!void {
        // Check if `ex` is a UF call `(f c1 ...)` that has a completed MBQI `FuncInterp`:
        if (ex == .list and ex.list.len >= 2 and ex.list[0] == .atom) {
            if (self.funs.get(ex.list[0].atom)) |fidx| {
                const decl = self.fun_list.items[fidx];
                if (self.smt.mbqi.getFuncInterp(decl.func_id)) |fi| {
                    if (ex.list.len - 1 == fi.arg_sorts.len) {
                        var query_vals = try self.allocator.alloc(mbqi_mod.MbqiVal, fi.arg_sorts.len);
                        defer self.allocator.free(query_vals);
                        var ok = true;
                        for (ex.list[1..], 0..) |arg_s, k| {
                            query_vals[k] = self.evalGroundModelAtom(arg_s, fi.arg_sorts[k]) catch |err| switch (err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => blk: {
                                    ok = false;
                                    break :blk .{ .int = 0 };
                                },
                            };
                        }
                        if (ok) {
                            var out_v: mbqi_mod.MbqiVal = if (fi.else_slope != 0 and query_vals.len == 1)
                                .{ .int = fi.else_slope * query_vals[0].int + fi.else_val.int }
                            else
                                fi.else_val;
                            for (fi.entries) |ent| {
                                var m = true;
                                for (ent.args, query_vals) |a, b| if (!mbqi_mod.MbqiVal.eql(a, b)) {
                                    m = false;
                                    break;
                                };
                                if (m) {
                                    out_v = ent.res;
                                    break;
                                }
                            }
                            try self.writeMbqiVal(writer, out_v, decl.ret_sort);
                            return;
                        }
                    }
                }
            }
        }

        var v = try self.evalTerm(ex);
        defer v.deinit(self.allocator);
        switch (v) {
            .bool_ => |l| try writer.writeAll(if (self.smt.getBoolValue(l)) "true" else "false"),
            .int => |*li| {
                var sum: i128 = li.constant;
                for (li.terms.items) |t| sum += t.coeff * self.smt.getIntValue(t.var_id);
                if (sum < 0) {
                    try writer.print("(- {d})", .{expr.absU128(sum)});
                } else {
                    try writer.print("{d}", .{sum});
                }
            },
            .real => |*lr| {
                var sum: f64 = lr.constant;
                if (self.last_nra_model) |nm| {
                    for (lr.terms.items) |t| sum += t.coeff * self.evalNraModelVar(nm, t.var_id);
                }
                try writeFormattedReal(writer, sum);
            },
            .bv => |b| {
                const val = self.smt.getBvValue(b);
                try writer.print("(_ bv{d} {d})", .{ val, b.width });
            },
            .bv_wide => |bw| {
                const val = try self.smt.evalBvPropModel(bw.node);
                try writer.print("(_ bv{d} {d})", .{ val, bw.width });
            },
            .fp => |fv| {
                const raw = self.getFpNodeModelBits(fv.node);
                try writeFpBitLiteral(writer, fv.fmt, raw);
            },
            .rounding_mode => |rm_id| {
                const rm = self.getRmModelVal(rm_id);
                try writer.writeAll(rm.smtName());
            },
            .uf => |u| {
                const rep = self.smt.getEufRep(u.term);
                try writer.print("{s}!val!{d}", .{ self.sort_names.items[u.sort_id], rep });
            },
            .datatype => |d| {
                const rep = self.smt.getEufRep(d.term);
                try writer.print("{s}!val!{d}", .{ self.dt_names.items[d.sort_id], rep });
            },
            .array => |a| {
                const rep = self.smt.getEufRep(a.term);
                try writer.print("arr!val!{d}", .{rep});
            },
            .string => |st| {
                const s_val = self.smt.getStringValue(st);
                try writer.writeAll("\"");
                for (s_val) |ch| {
                    if (ch == '"') try writer.writeAll("\"\"") else try writer.print("{c}", .{ch});
                }
                try writer.writeAll("\"");
            },
            .reglan => try writer.writeAll("re.none"),
        }
    }

    fn evalGroundModelAtom(self: *SmtLibRunner, s: SExpr, ms: mbqi_mod.MbqiSort) SmtLibError!mbqi_mod.MbqiVal {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        return switch (ms) {
            .bool_ => .{ .bool_ = self.smt.getBoolValue(v.bool_) },
            .int => blk: {
                var sum: i128 = v.int.constant;
                for (v.int.terms.items) |t| sum += t.coeff * self.smt.getIntValue(t.var_id);
                break :blk .{ .int = sum };
            },
            .bv => |w| .{ .bv = .{ .width = w, .val = self.smt.getBvValue(v.bv) } },
            .uninterpreted => |sid| blk: {
                const rep = self.smt.getEufRep(v.uf.term);
                if (self.smt.mbqi.getSortUniverse(sid)) |univ| {
                    for (univ, 0..) |urep, idx| if (urep == rep) break :blk .{ .uf_code = .{ .sort_id = sid, .code = @intCast(idx) } };
                }
                break :blk .{ .uf_code = .{ .sort_id = sid, .code = 0 } };
            },
        };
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
        try writer.writeAll(")\n");
    }

    fn writeFormattedReal(writer: anytype, val: f64) Allocator.Error!void {
        const clean = if (@abs(val) < 1e-12) 0.0 else val;
        if (clean < 0.0) {
            try writer.print("(- {d:.8})", .{-clean});
        } else {
            try writer.print("{d:.8}", .{clean});
        }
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

    fn writeModel(self: *const SmtLibRunner, writer: anytype) Allocator.Error!void {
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
                    const val = self.smt.getIntValue(decl.const_int_var.?);
                    if (val < 0) {
                        try writer.print("  (define-fun {s} () Int (- {d}))\n", .{ decl.name, expr.absU128(val) });
                    } else {
                        try writer.print("  (define-fun {s} () Int {d})\n", .{ decl.name, val });
                    }
                },
                .real => {
                    const rv = decl.const_real_var.?;
                    const val: f64 = if (self.last_nra_model) |nm| (if (rv < nm.len) nm[rv] else 0.0) else 0.0;
                    try writer.print("  (define-fun {s} () Real ", .{decl.name});
                    try writeFormattedReal(writer, val);
                    try writer.writeAll(")\n");
                },
                .bv => |w| {
                    if (decl.const_bv) |cbv| {
                        const val = self.smt.getBvValue(cbv);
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
                    const raw = self.getFpNodeModelBits(decl.const_fp_node.?);
                    try writer.print("  (define-fun {s} () (_ FloatingPoint {d} {d}) ", .{ decl.name, fi.exp_bits, fi.sig_bits });
                    try writeFpBitLiteral(writer, fmt, raw);
                    try writer.writeAll(")\n");
                },
                .rounding_mode => {
                    const rm = self.getRmModelVal(decl.const_rm_id.?);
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
                    const s_val = self.smt.getStringValue(decl.const_euf_term.?);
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

    const ExactRationalLit = struct {
        num: u128,
        den: u128,
        neg: bool,
    };

    fn parseDecToRatio(s: []const u8) ?struct { num: u128, den: u128 } {
        if (s.len == 0) return null;
        var num: u128 = 0;
        var den: u128 = 1;
        var seen_dot = false;
        var any_digit = false;
        for (s) |c| {
            if (c == '.') {
                if (seen_dot) return null;
                seen_dot = true;
                continue;
            }
            if (c < '0' or c > '9') return null;
            any_digit = true;
            num = std.math.mul(u128, num, 10) catch return null;
            num = std.math.add(u128, num, c - '0') catch return null;
            if (seen_dot) {
                den = std.math.mul(u128, den, 10) catch return null;
            }
        }
        if (!any_digit) return null;
        return .{ .num = num, .den = den };
    }

    fn tryParseExactRationalSExpr(s: SExpr) ?ExactRationalLit {
        switch (s) {
            .str_lit => return null,
            .atom => |a| {
                const r = parseDecToRatio(a) orelse return null;
                return .{ .num = r.num, .den = r.den, .neg = false };
            },
            .list => |items| {
                if (items.len == 2 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "-")) {
                    const sub = tryParseExactRationalSExpr(items[1]) orelse return null;
                    return .{ .num = sub.num, .den = sub.den, .neg = !sub.neg };
                }
                if (items.len == 3 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "/")) {
                    const rn = tryParseExactRationalSExpr(items[1]) orelse return null;
                    const rd = tryParseExactRationalSExpr(items[2]) orelse return null;
                    if (rd.num == 0) return null;
                    const num = std.math.mul(u128, rn.num, rd.den) catch return null;
                    const den = std.math.mul(u128, rn.den, rd.num) catch return null;
                    return .{ .num = num, .den = den, .neg = rn.neg != rd.neg };
                }
                return null;
            },
        }
    }

    fn evalRoundingMode(self: *SmtLibRunner, s: SExpr) SmtLibError!fp_mod.FpRmId {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .rounding_mode) return error.TypeMismatch;
        return v.rounding_mode;
    }

    fn evalFpVal(self: *SmtLibRunner, s: SExpr) SmtLibError!struct { fmt: fp_mod.FpFormat, node: fp_mod.FpNodeId } {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .fp) return error.TypeMismatch;
        return .{ .fmt = v.fp.fmt, .node = v.fp.node };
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
            if (vs != .bv or ve != .bv or vm != .bv or vs.bv.width != 1) return error.TypeMismatch;
            const eb: u32 = ve.bv.width;
            const sb: u32 = @as(u32, vm.bv.width) + 1;
            const fmt = fp_mod.FpFormat.fromEbSb(eb, sb) orelse return error.UnsupportedTerm;
            if (vs.bv.isConst()) |cs| {
                if (ve.bv.isConst()) |ce| {
                    if (vm.bv.isConst()) |cm| {
                        const raw = fp_mod.SoftFloat.packRaw(fmt, @intCast(cs & 1), ce, cm);
                        return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkConst(fmt, raw) } };
                    }
                }
            }
            const se = try bv_mod.BvBuilder.bvConcat(vs.bv, ve.bv);
            const full_bv = try bv_mod.BvBuilder.bvConcat(se, vm.bv);
            return .{ .fp = .{ .fmt = fmt, .node = try self.fp_engine.mkNode(fmt, .{ .bv_bits = full_bv }) } };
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
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw) } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.neg"))
                .{ .neg = fa.node }
            else
                .{ .abs = fa.node };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop) } };
        }

        if (std.mem.eql(u8, op, "fp.sqrt") or std.mem.eql(u8, op, "fp.roundToIntegral")) {
            if (args.len != 2) return error.ArityMismatch;
            const rm_id = try self.evalRoundingMode(args[0]);
            const fa = try self.evalFpVal(args[1]);
            const na = self.fp_engine.nodes.items[fa.node];
            const rmn = self.fp_engine.rm_nodes.items[rm_id];
            if (rmn == .concrete and na.op == .const_) {
                const raw = if (std.mem.eql(u8, op, "fp.sqrt"))
                    fp_mod.SoftFloat.sqrtRm(rmn.concrete, fa.fmt, na.op.const_)
                else
                    fp_mod.SoftFloat.roundToIntegralRm(rmn.concrete, fa.fmt, na.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw) } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.sqrt"))
                .{ .sqrt = .{ .rm = rm_id, .a = fa.node } }
            else
                .{ .round_to_integral = .{ .rm = rm_id, .a = fa.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop) } };
        }

        if (std.mem.eql(u8, op, "fp.min") or std.mem.eql(u8, op, "fp.max")) {
            if (args.len != 2) return error.ArityMismatch;
            const fa = try self.evalFpVal(args[0]);
            const fb = try self.evalFpVal(args[1]);
            if (fa.fmt != fb.fmt) return error.TypeMismatch;
            const na = self.fp_engine.nodes.items[fa.node];
            const nb = self.fp_engine.nodes.items[fb.node];
            if (na.op == .const_ and nb.op == .const_) {
                const raw = if (std.mem.eql(u8, op, "fp.min"))
                    fp_mod.SoftFloat.minNum(fa.fmt, na.op.const_, nb.op.const_)
                else
                    fp_mod.SoftFloat.maxNum(fa.fmt, na.op.const_, nb.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw) } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.min"))
                .{ .min_num = .{ .a = fa.node, .b = fb.node } }
            else
                .{ .max_num = .{ .a = fa.node, .b = fb.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop) } };
        }

        if (std.mem.eql(u8, op, "fp.add") or std.mem.eql(u8, op, "fp.sub") or
            std.mem.eql(u8, op, "fp.mul") or std.mem.eql(u8, op, "fp.div"))
        {
            if (args.len != 3) return error.ArityMismatch;
            const rm_id = try self.evalRoundingMode(args[0]);
            const fa = try self.evalFpVal(args[1]);
            const fb = try self.evalFpVal(args[2]);
            if (fa.fmt != fb.fmt) return error.TypeMismatch;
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
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw) } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = if (std.mem.eql(u8, op, "fp.add"))
                .{ .add = .{ .rm = rm_id, .a = fa.node, .b = fb.node } }
            else if (std.mem.eql(u8, op, "fp.sub"))
                .{ .sub = .{ .rm = rm_id, .a = fa.node, .b = fb.node } }
            else if (std.mem.eql(u8, op, "fp.mul"))
                .{ .mul = .{ .rm = rm_id, .a = fa.node, .b = fb.node } }
            else
                .{ .div = .{ .rm = rm_id, .a = fa.node, .b = fb.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop) } };
        }

        if (std.mem.eql(u8, op, "fp.fma")) {
            if (args.len != 4) return error.ArityMismatch;
            const rm_id = try self.evalRoundingMode(args[0]);
            const fa = try self.evalFpVal(args[1]);
            const fb = try self.evalFpVal(args[2]);
            const fc = try self.evalFpVal(args[3]);
            if (fa.fmt != fb.fmt or fa.fmt != fc.fmt) return error.TypeMismatch;
            const na = self.fp_engine.nodes.items[fa.node];
            const nb = self.fp_engine.nodes.items[fb.node];
            const nc = self.fp_engine.nodes.items[fc.node];
            const rmn = self.fp_engine.rm_nodes.items[rm_id];
            if (rmn == .concrete and na.op == .const_ and nb.op == .const_ and nc.op == .const_) {
                const raw = fp_mod.SoftFloat.fmaRm(rmn.concrete, fa.fmt, na.op.const_, nb.op.const_, nc.op.const_);
                return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkConst(fa.fmt, raw) } };
            }
            const nop: fp_mod.FpTheoryEngine.NodeOp = .{ .fma = .{ .rm = rm_id, .a = fa.node, .b = fb.node, .c = fc.node } };
            return .{ .fp = .{ .fmt = fa.fmt, .node = try self.fp_engine.mkNode(fa.fmt, nop) } };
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
            return .{ .bool_ = try self.mkFpAtomLit(kind, fa.node, 0) };
        }

        if (std.mem.eql(u8, op, "fp.eq") or std.mem.eql(u8, op, "fp.lt") or
            std.mem.eql(u8, op, "fp.leq") or std.mem.eql(u8, op, "fp.gt") or
            std.mem.eql(u8, op, "fp.geq"))
        {
            if (args.len < 2) return error.ArityMismatch;
            var prev = try self.evalFpVal(args[0]);
            var acc: ?sat.Lit = null;
            for (args[1..]) |arg| {
                const cur = try self.evalFpVal(arg);
                if (prev.fmt != cur.fmt) return error.TypeMismatch;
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
            return .{ .bool_ = acc.? };
        }

        if (std.mem.eql(u8, op, "fp.to_ieee_bv")) {
            if (args.len != 1) return error.ArityMismatch;
            const fa = try self.evalFpVal(args[0]);
            self.has_shared_euf_fp = true;
            var fp_b = self.smt.fpBuilder();
            const lowered = try self.fp_engine.ensureNodeLowered(&fp_b, fa.node);
            return .{ .bv = lowered.bits };
        }

        return error.UnsupportedTerm;
    }

    fn solveFpLoop(self: *SmtLibRunner, assumptions: []const sat.Lit) SmtLibError!smt_mod.SolveResult {
        const want_proof = self.opt_produce_proofs or self.smt.enable_proof_log;
        var iter: u32 = 0;
        while (iter < 512) : (iter += 1) {
            const bres = try self.smt.checkSatWithAssumptions(assumptions);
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
                self.nra_solver.vars.items.len == 0 and self.smt.bv_prop_atoms.items.len == 0 and
                self.soft_clauses.items.len == 0 and self.objectives.items.len == 0)
            {
                const node_vals = try self.allocator.alloc(u64, n_nodes);
                errdefer self.allocator.free(node_vals);
                const rm_vals = try self.allocator.alloc(fp_mod.RoundingMode, self.fp_engine.rm_var_count);
                errdefer self.allocator.free(rm_vals);

                if (try self.fp_engine.tryFindSoftFloatWitness(active_idxs.items, active_signs.items, abs_doms, node_vals, rm_vals)) {
                    self.fp_engine.stats.softfloat_witness_sat += 1;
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
                        if (!p.is_signed) break :blk fp_mod.SoftFloat.fromUnsignedIntRm(rm, nd.fmt, c);
                        const w = p.src_bv.width;
                        const sm = @as(u64, 1) << @intCast(w - 1);
                        const sv: i128 = if ((c & sm) != 0) @as(i128, c) - (@as(i128, 1) << @intCast(w)) else @as(i128, c);
                        break :blk fp_mod.SoftFloat.fromSignedIntRm(rm, nd.fmt, sv);
                    },
                };
            }
        }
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
                if (!p.is_signed) break :blk fp_mod.SoftFloat.fromUnsignedIntRm(rm, nd.fmt, c);
                const w = p.src_bv.width;
                const sm = @as(u64, 1) << @intCast(w - 1);
                const sv: i128 = if ((c & sm) != 0) @as(i128, c) - (@as(i128, 1) << @intCast(w)) else @as(i128, c);
                break :blk fp_mod.SoftFloat.fromSignedIntRm(rm, nd.fmt, sv);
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

        self.smt.backtrackToRoot();
        const fp_nodes_mark = self.fp_engine.nodes.items.len;
        const rm_nodes_mark = self.fp_engine.rm_nodes.items.len;
        const fp_atoms_mark = self.fp_engine.atoms.items.len;
        var vl = try self.evalTerm(sexpr_l);
        defer vl.deinit(self.allocator);
        var vr = try self.evalTerm(sexpr_r);
        defer vr.deinit(self.allocator);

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

        var chc_res = chc_mod.ChcSolver.solveSmtLib(self.allocator, full_buf.items, 32) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.ParseError,
        };
        defer chc_res.deinit();

        const is_query_cmd = (query_cmd != null);
        switch (chc_res) {
            .safe => |*inv| {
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
        return 0.0;
    }

    fn mkTransUnaryReal(self: *SmtLibRunner, op: trans_mod.UnaryOp, arg: *const LinearReal) SmtLibError!LinearReal {
        // Ensure every referenced variable in `arg` has `< rv` topological index (already true since `rv` is appended last).
        const rv = try self.nra_solver.addVar(-1.0e5, 1.0e5);
        const terms_copy: []nia_mod.NraSolver.Term = if (arg.terms.items.len > 0)
            try self.allocator.dupe(nia_mod.NraSolver.Term, arg.terms.items)
        else
            &.{};
        errdefer if (terms_copy.len > 0) self.allocator.free(terms_copy);
        try self.trans_defs.append(self.allocator, .{
            .out_var = rv,
            .op = op,
            .arg_terms = terms_copy,
            .arg_const = arg.constant,
        });
        var out: LinearReal = .{};
        errdefer out.deinit(self.allocator);
        try out.terms.append(self.allocator, .{ .var_id = rv, .coeff = 1.0 });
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
            if (dd.eq_iq_idx + 1 < consumed_iq.len) {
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
                @abs(iq1.rhs + iq2.rhs) <= 1e-12 and @abs(iq1.terms[0].coeff - 1.0) <= 1e-12)
            {
                const def_v = iq1.terms[0].var_id;
                if (def_v < n and trans_idx[def_v] == null and div_idx[def_v] == null and
                    prod_map[def_v] == null and aff_iq_idx[def_v] == null)
                {
                    var valid_dag = true;
                    for (iq1.terms, iq2.terms) |t1, t2| {
                        if (t1.var_id != t2.var_id or @abs(t1.coeff + t2.coeff) > 1e-12) {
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

        const var_nodes = try self.allocator.alloc(trans_mod.TransNodeId, n);
        defer self.allocator.free(var_nodes);
        const primary_var_map = try self.allocator.alloc(?u32, n);
        defer self.allocator.free(primary_var_map);
        @memset(primary_var_map, null);

        var name_buf: [32]u8 = undefined;
        for (0..n) |v| {
            if (trans_idx[v]) |ti| {
                const td = self.trans_defs.items[ti];
                const arg_n = try buildTransLinearNode(&ts, var_nodes[0..v], td.arg_terms, td.arg_const);
                var_nodes[v] = try ts.mkUnary(td.op, arg_n);
            } else if (div_idx[v]) |di| {
                const dd = self.div_defs.items[di];
                const num_n = try buildTransLinearNode(&ts, var_nodes[0..v], dd.num_terms, dd.num_const);
                const den_n = try buildTransLinearNode(&ts, var_nodes[0..v], dd.den_terms, dd.den_const);
                var_nodes[v] = try ts.mkBinary(.div, num_n, den_n);
            } else if (skip_prod[v]) {
                var_nodes[v] = try ts.mkConst(0.0);
            } else if (prod_map[v]) |pi| {
                const pr = self.nra_solver.prods.items[pi];
                if (pr.lhs < v and pr.rhs < v) {
                    var_nodes[v] = try ts.mkBinary(.mul, var_nodes[pr.lhs], var_nodes[pr.rhs]);
                } else {
                    const vname = std.fmt.bufPrint(&name_buf, "_v{d}", .{v}) catch "_v";
                    const tv = try ts.addVar(vname, trans_mod.RealInterval.entire);
                    primary_var_map[v] = tv;
                    var_nodes[v] = try ts.mkVar(tv);
                }
            } else if (aff_iq_idx[v]) |ai| {
                const iq = self.nra_solver.ineqs.items[ai];
                var neg_terms = try self.allocator.alloc(nia_mod.NraSolver.Term, iq.terms.len - 1);
                defer self.allocator.free(neg_terms);
                for (iq.terms[1..], 0..) |t, k| neg_terms[k] = .{ .var_id = t.var_id, .coeff = -t.coeff };
                var_nodes[v] = try buildTransLinearNode(&ts, var_nodes[0..v], neg_terms, iq.rhs);
            } else {
                const vname = std.fmt.bufPrint(&name_buf, "_v{d}", .{v}) catch "_v";
                const tv = try ts.addVar(vname, trans_mod.RealInterval.entire);
                primary_var_map[v] = tv;
                var_nodes[v] = try ts.mkVar(tv);
            }
        }

        // Remaining unconsumed permanent `nra_solver.ineqs` (`sum <= rhs`):
        for (self.nra_solver.ineqs.items, 0..) |iq, idx| {
            if (consumed_iq[idx]) continue;
            const lhs_n = try buildTransLinearNode(&ts, var_nodes, iq.terms, 0.0);
            const rhs_n = try ts.mkConst(iq.rhs);
            try addTransRelCmp(&ts, lhs_n, .le, rhs_n);
        }

        // Active Boolean-controlled `nra_atoms`:
        for (active_indices, active_signs) |aidx, is_pos| {
            const na = self.nra_atoms.items[aidx];
            const lhs_n = try buildTransLinearNode(&ts, var_nodes, na.terms, 0.0);
            const rhs_n = try ts.mkConst(na.rhs);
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

    const TransAstEnv = struct {
        names: std.StringHashMapUnmanaged(trans_mod.TransNodeId) = .empty,
        let_stack: std.ArrayList(struct { name: []const u8, node: trans_mod.TransNodeId }) = .empty,

        fn deinit(self: *TransAstEnv, allocator: Allocator) void {
            self.names.deinit(allocator);
            self.let_stack.deinit(allocator);
        }
    };

    fn lowerSExprToTransNode(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        sx: SExpr,
    ) SmtLibError!trans_mod.TransNodeId {
        switch (sx) {
            .str_lit => return error.TypeMismatch,
            .atom => |at| {
                var li = env.let_stack.items.len;
                while (li > 0) {
                    li -= 1;
                    if (std.mem.eql(u8, env.let_stack.items[li].name, at)) {
                        return env.let_stack.items[li].node;
                    }
                }
                if (parseDecimalInterval(at)) |iv| {
                    return ts.mkConstInterval(iv);
                }
                if (env.names.get(at)) |vn| return vn;
                return error.UnknownSymbol;
            },
            .list => |items| {
                if (items.len == 0 or items[0] != .atom) return error.ParseError;
                const op = items[0].atom;
                const args = items[1..];
                if (std.mem.eql(u8, op, "let")) {
                    if (args.len != 2 or args[0] != .list) return error.ParseError;
                    const mark = env.let_stack.items.len;
                    defer env.let_stack.shrinkRetainingCapacity(mark);
                    for (args[0].list) |b| {
                        if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
                        const bn = try lowerSExprToTransNode(ts, env, allocator, b.list[1]);
                        try env.let_stack.append(allocator, .{ .name = b.list[0].atom, .node = bn });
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
                return error.UnsupportedTerm;
            },
        }
    }

    const TransRelKind = enum { le, lt, ge, gt, eq, ne };

    fn addTransRelKind(
        ts: *trans_mod.TransSolver,
        lhs: trans_mod.TransNodeId,
        rk: TransRelKind,
        rhs: trans_mod.TransNodeId,
    ) Allocator.Error!void {
        switch (rk) {
            .le => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .le),
            .lt => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .lt),
            .ge => try ts.addUnitAtom(try ts.mkBinary(.sub, rhs, lhs), .le),
            .gt => try ts.addUnitAtom(try ts.mkBinary(.sub, rhs, lhs), .lt),
            .eq => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .eq),
            .ne => try ts.addUnitAtom(try ts.mkBinary(.sub, lhs, rhs), .ne),
        }
    }

    fn lowerAssertSExprToTrans(
        ts: *trans_mod.TransSolver,
        env: *TransAstEnv,
        allocator: Allocator,
        sx: SExpr,
    ) SmtLibError!bool {
        if (sx != .list or sx.list.len == 0 or sx.list[0] != .atom) return false;
        const op = sx.list[0].atom;
        const args = sx.list[1..];
        if (std.mem.eql(u8, op, "and")) {
            for (args) |a| {
                if (!(try lowerAssertSExprToTrans(ts, env, allocator, a))) return false;
            }
            return true;
        }
        if (std.mem.eql(u8, op, "not") and args.len == 1 and args[0] == .list and args[0].list.len == 3 and args[0].list[0] == .atom) {
            const inner_op = args[0].list[0].atom;
            const flip: ?TransRelKind = if (std.mem.eql(u8, inner_op, "<="))
                .gt
            else if (std.mem.eql(u8, inner_op, "<"))
                .ge
            else if (std.mem.eql(u8, inner_op, ">="))
                .lt
            else if (std.mem.eql(u8, inner_op, ">"))
                .le
            else if (std.mem.eql(u8, inner_op, "="))
                .ne
            else
                null;
            if (flip) |fk| {
                const lhs = try lowerSExprToTransNode(ts, env, allocator, args[0].list[1]);
                const rhs = try lowerSExprToTransNode(ts, env, allocator, args[0].list[2]);
                try addTransRelKind(ts, lhs, fk, rhs);
                return true;
            }
            return false;
        }
        const ck: ?TransRelKind = if (std.mem.eql(u8, op, "<="))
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
        if (ck) |kind| {
            if (args.len != 2) return error.ArityMismatch;
            const lhs = try lowerSExprToTransNode(ts, env, allocator, args[0]);
            const rhs = try lowerSExprToTransNode(ts, env, allocator, args[1]);
            try addTransRelKind(ts, lhs, kind, rhs);
            return true;
        }
        return false;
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
        if (std.math.isNan(lo_bound) or std.math.isNan(hi_bound) or lo_bound > hi_bound) {
            return error.InvalidConstraint;
        }
        var ts = trans_mod.TransSolver.init(self.allocator);
        defer ts.deinit();

        var env: TransAstEnv = .{};
        defer env.deinit(self.allocator);

        for (self.fun_list.items) |decl| {
            if (decl.arg_sorts.len == 0 and (decl.ret_sort == .real or decl.ret_sort == .int)) {
                const tv = try ts.addVar(decl.name, trans_mod.RealInterval.entire);
                const vn = try ts.mkVar(tv);
                try env.names.put(self.allocator, decl.name, vn);
            }
        }

        // Lower all active assertions in `self.replay_log`:
        for (self.replay_log.items) |entry| {
            if (!entry.is_assert) continue;
            var ap = Parser{ .src = entry.text };
            const asx_opt = try ap.parseNext(self.allocator);
            if (asx_opt) |asx_val| {
                var asx = asx_val;
                defer asx.deinit(self.allocator);
                _ = lowerAssertSExprToTrans(&ts, &env, self.allocator, asx) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return error.UnsupportedTerm,
                };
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

        const target_node = try lowerSExprToTransNode(&ts, &env, self.allocator, esx);
        const bres = ts.encloseBound(target_node, lo_bound, hi_bound, 256) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.InvalidConstraint,
        };
        if (out_lo) |pl| pl.* = bres.enclosure.lo;
        if (out_hi) |ph| ph.* = bres.enclosure.hi;
        return bres;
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
                if (va == .int and vb == .int) {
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
            self.nra_solver.vars.items.len == 0 and self.objectives.items.len == 0 and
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
};
