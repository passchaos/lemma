const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const lia_mod = @import("lia.zig");
const bv_mod = @import("bv.zig");
const proof = @import("proof.zig");
const expr = @import("expr.zig");
const proof_io = @import("proof_io.zig");
const quant_mod = @import("quant.zig");
const arrays_mod = @import("arrays.zig");
const dt_mod = @import("datatypes.zig");
pub const QuantEngine = quant_mod.QuantEngine;
pub const ArraySolver = arrays_mod.ArraySolver;
pub const ArraySortId = arrays_mod.ArraySortId;
pub const ArraySortSpec = arrays_mod.ArraySortSpec;
pub const DatatypeSolver = dt_mod.DatatypeSolver;
pub const DatatypeId = dt_mod.DatatypeId;

pub const SatSolver = sat.SatSolver;
pub const EufSolver = euf_mod.EufSolver;
pub const BvBuilder = bv_mod.BvBuilder;
pub const BvVal = bv_mod.BvVal;
pub const TermId = euf_mod.TermId;
pub const SolveResult = sat.SolveResult;

pub const Error = Allocator.Error || sat.Error || lia_mod.Error || bv_mod.BvError;

/// Linear inequality atom `sum(terms) <= rhs` attached to a SAT boolean variable.
/// - `posLit(sat_var)` TRUE  => `sum(terms) <= rhs`
/// - `negLit(sat_var)` TRUE  => `sum(terms) >= rhs + 1` (i.e. `-sum(terms) <= -(rhs + 1)`)
const LiaAtom = struct {
    sat_var: sat.Var,
    terms: []lia_mod.Term,
    rhs: i128,
};

const LiaTrailEntry = struct {
    level: u32,
    lit: sat.Lit,
    atom_idx: u32,
    negated: bool,
};

const EufAtom = struct {
    sat_var: sat.Var,
    lhs: TermId,
    rhs: TermId,
};

/// Shared integer term participating in Nelson-Oppen combination between EUF and LIA.
const SharedIntTerm = struct {
    euf_term: TermId,
    lia_var: u32,
};

/// Shared bit-vector term participating in EUF <-> QF_BV equality sharing (`QF_ABV`).
const SharedBvTerm = struct {
    euf_term: TermId,
    bv_val: BvVal,
};

/// Combined CDCL(T) + Nelson-Oppen SMT Solver supporting:
/// - Pure propositional SAT (`src/sat.zig`)
/// - `QF_UF`: Incremental EUF congruence closure + O(log N) LCA explanations (`src/euf.zig`)
/// - `QF_LIA`: Incremental LIA with backtracking assertion trail & Farkas minimal conflict clauses (`src/lia.zig`)
/// - `QF_UFLIA`: Nelson-Oppen model-based equality sharing & splitting-on-demand between EUF & LIA
/// - `QF_BV`: Algebraic bit-vector simplification + structural AIG + Tseitin bit-blasting (`src/bv.zig`)
pub const SmtSolver = struct {
    allocator: Allocator,
    sat: SatSolver,
    euf: EufSolver,
    bv: BvBuilder,
    quant: QuantEngine,
    arrays: ArraySolver,
    datatypes: DatatypeSolver,

    // Mapping from SAT variable -> theory atom index (`maxInt(u32)` if pure boolean).
    var_to_euf_atom: std.ArrayList(u32) = .empty,
    var_to_lia_atom: std.ArrayList(u32) = .empty,
    euf_atoms: std.ArrayList(EufAtom) = .empty,
    lia_atoms: std.ArrayList(LiaAtom) = .empty,

    // Incremental backtracking LIA assertion trail
    lia_trail: std.ArrayList(LiaTrailEntry) = .empty,
    lia_var_count: u32 = 0,

    // Nelson-Oppen shared Int <-> EUF terms + cached interface equality atoms
    shared_int_terms: std.ArrayList(SharedIntTerm) = .empty,
    euf_to_lia_var: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    interface_eq_map: std.AutoHashMapUnmanaged(u64, sat.Lit) = .empty,
    interface_linked: std.AutoHashMapUnmanaged(u64, void) = .empty,
    // Shared BV <-> EUF terms (`QF_ABV`)
    shared_bv_terms: std.ArrayList(SharedBvTerm) = .empty,
    euf_to_bv_idx: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    bv_eq_linked: std.AutoHashMapUnmanaged(u64, void) = .empty,

    // Last SAT model from LIA (owned and freed on next solve / deinit)
    last_lia_model: ?lia_mod.Model = null,

    // Shared Bool <-> EUF constants for datatype Bool fields
    dt_bool_true_term: ?TermId = null,
    dt_bool_false_term: ?TermId = null,

    // Unified CDCL(T) SMT proof logging (`enable_proof_log == true`)
    enable_proof_log: bool = false,
    smt_steps: std.ArrayList(proof.SmtStep) = .empty,

    // Reusable theory conflict & scratch buffers
    theory_conflict_buf: std.ArrayList(sat.Lit) = .empty,
    next_func_id: u32 = 1,
    quant_rounds: u32 = 0,

    pub fn init(allocator: Allocator) Allocator.Error!SmtSolver {
        return .{
            .allocator = allocator,
            .sat = SatSolver.init(allocator),
            .euf = EufSolver.init(allocator),
            .bv = try BvBuilder.init(allocator),
            .quant = QuantEngine.init(allocator),
            .arrays = ArraySolver.init(allocator),
            .datatypes = DatatypeSolver.init(allocator),
        };
    }

    pub fn initWithProofLog(allocator: Allocator) Allocator.Error!SmtSolver {
        var s = try SmtSolver.init(allocator);
        s.enable_proof_log = true;
        s.sat.enable_proof_log = true;
        return s;
    }

    pub fn deinit(self: *SmtSolver) void {
        if (self.last_lia_model) |*m| m.deinit();
        for (self.lia_atoms.items) |a| self.allocator.free(a.terms);
        self.lia_atoms.deinit(self.allocator);
        self.euf_atoms.deinit(self.allocator);
        self.var_to_euf_atom.deinit(self.allocator);
        self.var_to_lia_atom.deinit(self.allocator);
        self.lia_trail.deinit(self.allocator);
        self.shared_int_terms.deinit(self.allocator);
        self.euf_to_lia_var.deinit(self.allocator);
        self.interface_eq_map.deinit(self.allocator);
        self.interface_linked.deinit(self.allocator);
        self.shared_bv_terms.deinit(self.allocator);
        self.euf_to_bv_idx.deinit(self.allocator);
        self.bv_eq_linked.deinit(self.allocator);
        for (self.smt_steps.items) |*st| st.deinit(self.allocator);
        self.smt_steps.deinit(self.allocator);
        self.theory_conflict_buf.deinit(self.allocator);
        self.datatypes.deinit();
        self.arrays.deinit();
        self.quant.deinit();
        self.bv.deinit();
        self.euf.deinit();
        self.sat.deinit();
    }

    pub fn push(self: *SmtSolver) Allocator.Error!void {
        try self.sat.push();
    }

    pub fn pop(self: *SmtSolver) sat.Error!void {
        try self.sat.pop();
    }

    fn syncVarTables(self: *SmtSolver) Allocator.Error!void {
        const needed = self.sat.varCount();
        if (self.var_to_euf_atom.items.len < needed) {
            const old = self.var_to_euf_atom.items.len;
            try self.var_to_euf_atom.resize(self.allocator, needed);
            @memset(self.var_to_euf_atom.items[old..needed], std.math.maxInt(u32));
        }
        if (self.var_to_lia_atom.items.len < needed) {
            const old = self.var_to_lia_atom.items.len;
            try self.var_to_lia_atom.resize(self.allocator, needed);
            @memset(self.var_to_lia_atom.items[old..needed], std.math.maxInt(u32));
        }
    }

    // --- Boolean / Propositional API ---

    pub fn newBoolVar(self: *SmtSolver) Allocator.Error!sat.Lit {
        const v = try self.sat.newVar();
        try self.syncVarTables();
        return sat.posLit(v);
    }

    pub fn assertLit(self: *SmtSolver, l: sat.Lit) sat.Error!void {
        try self.sat.addUnit(l);
        try self.syncVarTables();
    }

    pub fn assertClause(self: *SmtSolver, lits: []const sat.Lit) sat.Error!void {
        try self.sat.addClause(lits);
        try self.syncVarTables();
    }

    /// Tseitin AND gate: returns literal `y` constrained to `y <=> (a & b)`.
    pub fn mkAnd(self: *SmtSolver, a: sat.Lit, b: sat.Lit) sat.Error!sat.Lit {
        if (a == b) return a;
        const y = try self.newBoolVar();
        try self.sat.addBinary(sat.neg(y), a);
        try self.sat.addBinary(sat.neg(y), b);
        try self.sat.addTernary(y, sat.neg(a), sat.neg(b));
        return y;
    }

    /// Tseitin OR gate: returns literal `y` constrained to `y <=> (a | b)`.
    pub fn mkOr(self: *SmtSolver, a: sat.Lit, b: sat.Lit) sat.Error!sat.Lit {
        return sat.neg(try self.mkAnd(sat.neg(a), sat.neg(b)));
    }

    /// Tseitin IFF gate: `y <=> (a <=> b)`.
    pub fn mkIff(self: *SmtSolver, a: sat.Lit, b: sat.Lit) sat.Error!sat.Lit {
        if (a == b) {
            const t = try self.newBoolVar();
            try self.sat.addUnit(t);
            return t;
        }
        const y = try self.newBoolVar();
        try self.sat.addTernary(sat.neg(y), sat.neg(a), b);
        try self.sat.addTernary(sat.neg(y), a, sat.neg(b));
        try self.sat.addTernary(y, a, b);
        try self.sat.addTernary(y, sat.neg(a), sat.neg(b));
        return y;
    }

    /// Tseitin XOR gate: `y <=> (a ^ b)`.
    pub fn mkXor(self: *SmtSolver, a: sat.Lit, b: sat.Lit) sat.Error!sat.Lit {
        return sat.neg(try self.mkIff(a, b));
    }

    /// Tseitin ITE gate: `y <=> (c ? t : e)`.
    pub fn mkBoolIte(self: *SmtSolver, c: sat.Lit, t: sat.Lit, e: sat.Lit) sat.Error!sat.Lit {
        const ct = try self.mkAnd(c, t);
        const ce = try self.mkAnd(sat.neg(c), e);
        return self.mkOr(ct, ce);
    }

    // --- EUF API ---

    pub fn newFuncSymbol(self: *SmtSolver) u32 {
        const id = self.next_func_id;
        self.next_func_id += 1;
        return id;
    }

    pub fn mkEufConst(self: *SmtSolver, sym_id: u32) Allocator.Error!TermId {
        return self.euf.mkConst(sym_id);
    }

    pub fn mkEufApp(self: *SmtSolver, func_id: u32, args: []const TermId) Allocator.Error!TermId {
        return self.euf.mkApp(func_id, args);
    }

    /// Creates a boolean literal representing EUF equality `lhs == rhs`.
    pub fn mkEufEq(self: *SmtSolver, lhs: TermId, rhs: TermId) sat.Error!sat.Lit {
        const key = pairKey(lhs, rhs);
        if (self.interface_eq_map.get(key)) |existing| return existing;

        const v = try self.sat.newVar();
        try self.syncVarTables();
        const pos = sat.posLit(v);

        if (lhs == rhs) {
            try self.sat.addUnit(pos);
            try self.interface_eq_map.put(self.allocator, key, pos);
            return pos;
        }

        const atom_idx: u32 = @intCast(self.euf_atoms.items.len);
        try self.euf_atoms.append(self.allocator, .{ .sat_var = v, .lhs = lhs, .rhs = rhs });
        self.var_to_euf_atom.items[v] = atom_idx;
        try self.euf.trackEqAtom(pos, lhs, rhs);
        try self.interface_eq_map.put(self.allocator, key, pos);
        return pos;
    }

    // --- LIA & Nelson-Oppen Shared Int API ---

    pub fn newIntVar(self: *SmtSolver) Allocator.Error!u32 {
        const id = self.lia_var_count;
        self.lia_var_count += 1;
        return id;
    }

    /// Registers an EUF term as a shared integer term (for `QF_UFLIA` Nelson-Oppen equality sharing).
    pub fn registerSharedIntTerm(self: *SmtSolver, euf_term: TermId, lia_var: u32) Allocator.Error!void {
        if (self.euf_to_lia_var.contains(euf_term)) return;
        try self.euf_to_lia_var.put(self.allocator, euf_term, lia_var);
        errdefer _ = self.euf_to_lia_var.remove(euf_term);
        try self.shared_int_terms.append(self.allocator, .{ .euf_term = euf_term, .lia_var = lia_var });
    }

    /// Creates a boolean literal representing `sum(terms) <= rhs`.
    pub fn mkLiaLe(self: *SmtSolver, terms: []const lia_mod.Term, rhs: i128) sat.Error!sat.Lit {
        const v = try self.sat.newVar();
        try self.syncVarTables();
        const copy = try self.allocator.dupe(lia_mod.Term, terms);
        errdefer self.allocator.free(copy);
        const atom_idx: u32 = @intCast(self.lia_atoms.items.len);
        try self.lia_atoms.append(self.allocator, .{ .sat_var = v, .terms = copy, .rhs = rhs });
        self.var_to_lia_atom.items[v] = atom_idx;
        return sat.posLit(v);
    }

    pub fn mkLiaLt(self: *SmtSolver, terms: []const lia_mod.Term, rhs: i128) sat.Error!sat.Lit {
        return self.mkLiaLe(terms, rhs - 1);
    }

    pub fn mkLiaGe(self: *SmtSolver, terms: []const lia_mod.Term, rhs: i128) sat.Error!sat.Lit {
        // `sum >= rhs` <=> `!(sum <= rhs - 1)`
        return sat.neg(try self.mkLiaLe(terms, rhs - 1));
    }

    pub fn mkLiaGt(self: *SmtSolver, terms: []const lia_mod.Term, rhs: i128) sat.Error!sat.Lit {
        // `sum > rhs` <=> `!(sum <= rhs)`
        return sat.neg(try self.mkLiaLe(terms, rhs));
    }

    /// Creates a boolean literal representing `sum(terms) == rhs` (`sum <= rhs && sum >= rhs`).
    pub fn mkLiaEq(self: *SmtSolver, terms: []const lia_mod.Term, rhs: i128) sat.Error!sat.Lit {
        const le_lit = try self.mkLiaLe(terms, rhs);
        const ge_lit = try self.mkLiaGe(terms, rhs);
        return self.mkAnd(le_lit, ge_lit);
    }

    // --- Theory of Arrays (`QF_AX` / `QF_AUFLIA` / `QF_ABV`) API ---

    pub fn internArraySort(self: *SmtSolver, spec: ArraySortSpec) Allocator.Error!ArraySortId {
        return self.arrays.internSort(spec, &self.next_func_id);
    }

    pub fn registerArrayTerm(self: *SmtSolver, term: TermId, sort_id: ArraySortId) Allocator.Error!void {
        try self.arrays.registerArrayTerm(term, sort_id);
    }

    pub fn registerSharedBvTerm(self: *SmtSolver, euf_term: TermId, bv_val: BvVal) Allocator.Error!void {
        if (self.euf_to_bv_idx.contains(euf_term)) return;
        const idx: u32 = @intCast(self.shared_bv_terms.items.len);
        try self.euf_to_bv_idx.put(self.allocator, euf_term, idx);
        errdefer _ = self.euf_to_bv_idx.remove(euf_term);
        try self.shared_bv_terms.append(self.allocator, .{ .euf_term = euf_term, .bv_val = bv_val });
    }

    pub fn getSharedBvVal(self: *const SmtSolver, euf_term: TermId) ?BvVal {
        const idx = self.euf_to_bv_idx.get(euf_term) orelse return null;
        return self.shared_bv_terms.items[idx].bv_val;
    }

    pub fn mkStore(self: *SmtSolver, sort_id: ArraySortId, base: TermId, idx: TermId, val: TermId) Allocator.Error!TermId {
        const info = self.arrays.sortInfo(sort_id);
        const term = try self.mkEufApp(info.store_func_id, &.{ base, idx, val });
        try self.arrays.recordStore(.{
            .term = term,
            .base = base,
            .idx = idx,
            .val = val,
            .sort_id = sort_id,
        });
        return term;
    }

    pub fn mkSelect(self: *SmtSolver, sort_id: ArraySortId, arr: TermId, idx: TermId) Error!TermId {
        const info = self.arrays.sortInfo(sort_id);
        const term = try self.mkEufApp(info.select_func_id, &.{ arr, idx });
        try self.arrays.recordSelect(.{
            .term = term,
            .arr = arr,
            .idx = idx,
            .sort_id = sort_id,
        });
        // Ensure element term participates in LIA or BV equality sharing when applicable.
        switch (info.spec.elem_kind) {
            .uf => {},
            .int => {
                if (!self.euf_to_lia_var.contains(term)) {
                    const lv = try self.newIntVar();
                    try self.registerSharedIntTerm(term, lv);
                }
            },
            .bv => {
                if (!self.euf_to_bv_idx.contains(term)) {
                    const bv_v = try self.bv.bvFresh(@intCast(info.spec.elem_param));
                    try self.registerSharedBvTerm(term, bv_v);
                }
            },
        }
        return term;
    }

    // --- Algebraic Datatypes (`QF_DT`) API ---

    pub fn reserveDatatype(self: *SmtSolver) Allocator.Error!DatatypeId {
        const tag_fid = self.newFuncSymbol();
        return self.datatypes.reserveDatatype(tag_fid);
    }

    /// Finalizes a datatype's constructors, creating permanent pairwise-distinct tag constants
    /// and canonical nullary constructor terms.
    pub fn finalizeDatatype(self: *SmtSolver, dt_id: DatatypeId, specs: []const dt_mod.CtorSpec) Error!void {
        const tag_terms = try self.allocator.alloc(TermId, specs.len);
        defer self.allocator.free(tag_terms);
        const null_terms = try self.allocator.alloc(?TermId, specs.len);
        defer self.allocator.free(null_terms);

        for (0..specs.len) |i| {
            tag_terms[i] = try self.mkEufConst(self.newFuncSymbol());
            null_terms[i] = if (specs[i].fields.len == 0) try self.mkEufConst(specs[i].func_id) else null;
        }

        // Permanent pairwise disequalities `tau_i != tau_j` at level 0.
        for (0..specs.len) |i| {
            for (i + 1..specs.len) |j| {
                const eq_ij = try self.mkEufEq(tag_terms[i], tag_terms[j]);
                try self.assertLit(sat.neg(eq_ij));
            }
        }

        try self.datatypes.populateDatatype(dt_id, specs, tag_terms, null_terms);

        // Register nullary constructor constants and bind `tag_D(c_k) == tau_k`.
        const dt_info = self.datatypes.datatypeInfo(dt_id);
        for (dt_info.ctors, 0..) |cinfo, idx| {
            if (cinfo.nullary_term) |nt| {
                _ = try self.datatypes.recordCtorApp(nt, dt_id, @intCast(idx), &.{}, 0);
                const tag_app = try self.mkEufApp(dt_info.tag_func_id, &.{nt});
                const eq_tag = try self.mkEufEq(tag_app, cinfo.tag_term);
                try self.assertLit(eq_tag);
            }
        }
    }

    pub fn registerDatatypeTerm(self: *SmtSolver, term: TermId, dt_id: DatatypeId) Allocator.Error!void {
        try self.datatypes.registerDtTerm(term, dt_id, 0);
    }

    /// Constructs `t = C_k(args...)`, eagerly asserting `tag_D(t) == tau_k` and `sel_{k,r}(t) == args[r]`
    /// at level 0 so EUF congruence closure handles constructor disjointness & injectivity in O(1)!
    pub fn mkDtConstruct(self: *SmtSolver, dt_id: DatatypeId, ctor_idx: u32, args: []const TermId) Error!TermId {
        return self.mkDtConstructAtDepth(dt_id, ctor_idx, args, 0);
    }

    fn mkDtConstructAtDepth(self: *SmtSolver, dt_id: DatatypeId, ctor_idx: u32, args: []const TermId, depth: u8) Error!TermId {
        const dt_info = self.datatypes.datatypeInfo(dt_id);
        const cinfo = dt_info.ctors[ctor_idx];
        if (cinfo.nullary_term) |nt| return nt;

        const term = try self.mkEufApp(cinfo.func_id, args);
        const is_new = try self.datatypes.recordCtorApp(term, dt_id, ctor_idx, args, depth);
        if (is_new) {
            self.sat.backtrack(0);
            self.backtrack(0);
            const saved_scopes = self.sat.scope_lits.items.len;
            self.sat.scope_lits.items.len = 0;
            defer self.sat.scope_lits.items.len = saved_scopes;

            const tag_app = try self.mkEufApp(dt_info.tag_func_id, &.{term});
            try self.assertLit(try self.mkEufEq(tag_app, cinfo.tag_term));

            for (cinfo.fields, args) |fspec, arg_t| {
                const sel_t = try self.mkEufApp(fspec.selector_func_id, &.{term});
                try self.ensureFieldTermBridged(sel_t, fspec);
                try self.assertLit(try self.mkEufEq(sel_t, arg_t));
            }
        }
        return term;
    }

    pub fn mkDtSelect(self: *SmtSolver, dt_id: DatatypeId, ctor_idx: u32, field_idx: u32, arg: TermId) Error!TermId {
        const dt_info = self.datatypes.datatypeInfo(dt_id);
        const fspec = dt_info.ctors[ctor_idx].fields[field_idx];
        const sel_t = try self.mkEufApp(fspec.selector_func_id, &.{arg});
        try self.datatypes.recordSelApp(sel_t, arg, dt_id, ctor_idx, field_idx);
        try self.ensureFieldTermBridged(sel_t, fspec);
        return sel_t;
    }

    pub fn mkDtTester(self: *SmtSolver, dt_id: DatatypeId, ctor_idx: u32, arg: TermId) Error!sat.Lit {
        const arg_depth = self.datatypes.term_depth.get(arg) orelse 0;
        try self.datatypes.registerDtTerm(arg, dt_id, arg_depth);
        const dt_info = self.datatypes.datatypeInfo(dt_id);
        const cinfo = dt_info.ctors[ctor_idx];
        if (cinfo.nullary_term) |nt| {
            return self.mkEufEq(arg, nt);
        }
        const tag_app = try self.mkEufApp(dt_info.tag_func_id, &.{arg});
        return self.mkEufEq(tag_app, cinfo.tag_term);
    }

    pub fn ensureDtBoolConsts(self: *SmtSolver) Error!struct { t: TermId, f: TermId } {
        if (self.dt_bool_true_term) |t| return .{ .t = t, .f = self.dt_bool_false_term.? };
        self.sat.backtrack(0);
        self.backtrack(0);
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const t = try self.mkEufConst(self.newFuncSymbol());
        const f = try self.mkEufConst(self.newFuncSymbol());
        try self.assertLit(sat.neg(try self.mkEufEq(t, f)));
        self.dt_bool_true_term = t;
        self.dt_bool_false_term = f;
        return .{ .t = t, .f = f };
    }

    fn ensureFieldTermBridged(self: *SmtSolver, term: TermId, fspec: dt_mod.FieldSpec) Error!void {
        switch (fspec.kind) {
            .uf => {},
            .int => {
                if (!self.euf_to_lia_var.contains(term)) {
                    const lv = try self.newIntVar();
                    try self.registerSharedIntTerm(term, lv);
                }
            },
            .bv => {
                if (!self.euf_to_bv_idx.contains(term)) {
                    const bv_v = try self.bv.bvFresh(@intCast(fspec.param));
                    try self.registerSharedBvTerm(term, bv_v);
                }
            },
            .bool_ => {
                const bc = try self.ensureDtBoolConsts();
                self.sat.backtrack(0);
                self.backtrack(0);
                const saved_scopes = self.sat.scope_lits.items.len;
                self.sat.scope_lits.items.len = 0;
                defer self.sat.scope_lits.items.len = saved_scopes;
                const eq_t = try self.mkEufEq(term, bc.t);
                const eq_f = try self.mkEufEq(term, bc.f);
                try self.sat.addBinary(eq_t, eq_f);
                try self.syncVarTables();
            },
            .array => try self.registerArrayTerm(term, fspec.param),
            .datatype => {},
        }
    }

    // --- Bit-Vector (`QF_BV`) Bridge ---

    pub fn blastBvPred(self: *SmtSolver, pred: bv_mod.AigLit) sat.Error!sat.Lit {
        const l = try self.bv.aig.blastToSat(&self.sat, pred);
        try self.syncVarTables();
        return l;
    }

    pub fn assertBvPred(self: *SmtSolver, pred: bv_mod.AigLit) sat.Error!void {
        try self.bv.aig.assertTrue(&self.sat, pred);
        try self.syncVarTables();
    }

    // --- Main CDCL(T) Solve & Model Inspection ---

    pub fn checkSat(self: *SmtSolver) Error!SolveResult {
        return self.checkSatWithAssumptions(&.{});
    }

    pub fn checkSatWithAssumptions(self: *SmtSolver, assumptions: []const sat.Lit) Error!SolveResult {
        try self.syncVarTables();
        self.quant_rounds = 0;
        if (self.last_lia_model) |*m| {
            m.deinit();
            self.last_lia_model = null;
        }
        if (self.enable_proof_log) {
            // Flush any root-level RUP steps recorded during `assertClause`/`assertLit`.
            for (self.sat.rup_steps.items) |st| switch (st) {
                .add => |l| try self.smt_steps.append(self.allocator, .{ .rup_add = l }),
                .delete => |l| try self.smt_steps.append(self.allocator, .{ .rup_del = l }),
            };
            self.sat.rup_steps.clearRetainingCapacity();
            self.sat.lock_orig_clauses = true;
            self.sat.proof_step_sink = &self.smt_steps;
        }
        defer if (self.enable_proof_log) {
            self.sat.proof_step_sink = null;
            self.sat.lock_orig_clauses = false;
        };
        const res = self.sat.solveWithTheory(assumptions, self) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.InvalidVar => return error.InvalidVar,
            error.Overflow => return error.Overflow,
            error.InvalidConstraint => return error.InvalidConstraint,
            error.ResourceLimit => return error.ResourceLimit,
            error.UnsupportedExpr => return error.UnsupportedExpr,
            else => return error.ResourceLimit,
        };
        return res;
    }

    pub fn getBoolValue(self: *const SmtSolver, lit: sat.Lit) bool {
        return self.sat.litVal(lit) == .true_;
    }

    pub fn getIntValue(self: *const SmtSolver, lia_var: u32) i128 {
        if (self.last_lia_model) |*m| return m.get(lia_var);
        return 0;
    }

    pub fn getBvValue(self: *const SmtSolver, v: BvVal) u64 {
        return self.bv.evalModel(&self.sat, v);
    }

    pub fn getEufRep(self: *const SmtSolver, t: TermId) TermId {
        return self.euf.find(t);
    }

    /// Exports a self-contained unified CDCL(T) SMT proof bundle (`Problem` + `ProofCertificate.smt`)
    /// independently verifiable by `ProofChecker.verify` and serializable via `proof_io`!
    pub fn buildProof(self: *const SmtSolver, allocator: Allocator) Allocator.Error!proof_io.OwnedProofBundle {
        var bundle: proof_io.OwnedProofBundle = .{
            .allocator = allocator,
            .cert = .{ .smt = .{ .steps = &.{} } },
        };
        errdefer bundle.deinit();

        // 1. Original CNF clauses
        if (self.sat.orig_clauses_log.items.len > 0) {
            const cls = try allocator.alloc([]u32, self.sat.orig_clauses_log.items.len);
            var built: usize = 0;
            errdefer {
                for (cls[0..built]) |c| allocator.free(c);
                allocator.free(cls);
            }
            for (self.sat.orig_clauses_log.items, 0..) |c, i| {
                cls[i] = try allocator.dupe(u32, c);
                built = i + 1;
            }
            bundle.clauses = cls;
        }

        // 2. EUF AppNodes
        if (self.euf.nodes.items.len > 0) {
            const apps = try allocator.alloc(proof.AppNode, self.euf.nodes.items.len);
            var built: usize = 0;
            errdefer {
                for (apps[0..built]) |an| allocator.free(an.args);
                allocator.free(apps);
            }
            for (self.euf.nodes.items, 0..) |n, i| {
                apps[i] = .{
                    .func_id = n.func_id,
                    .args = try allocator.dupe(u32, self.euf.arg_pool.items[n.args_offset..][0..n.args_len]),
                };
                built = i + 1;
            }
            bundle.app_nodes = apps;
        }

        // 3. SMT Atom Dictionary (`smt_euf_atoms`, `smt_lia_atoms`, `smt_shared_ints`)
        if (self.euf_atoms.items.len > 0) {
            const eas = try allocator.alloc(proof.SmtEufAtom, self.euf_atoms.items.len);
            for (self.euf_atoms.items, 0..) |ea, i| {
                eas[i] = .{ .sat_var = ea.sat_var, .lhs = ea.lhs, .rhs = ea.rhs };
            }
            bundle.smt_euf_atoms = eas;
        }
        if (self.lia_atoms.items.len > 0) {
            const las = try allocator.alloc(proof.SmtLiaAtom, self.lia_atoms.items.len);
            var built: usize = 0;
            errdefer {
                for (las[0..built]) |la| allocator.free(la.terms);
                allocator.free(las);
            }
            for (self.lia_atoms.items, 0..) |la, i| {
                const tcopy = try allocator.alloc(proof.Term, la.terms.len);
                for (la.terms, 0..) |t, k| tcopy[k] = .{ .var_id = t.var_id, .coeff = t.coeff };
                las[i] = .{ .sat_var = la.sat_var, .terms = tcopy, .rhs = la.rhs };
                built = i + 1;
            }
            bundle.smt_lia_atoms = las;
        }
        if (self.shared_int_terms.items.len > 0) {
            const sis = try allocator.alloc(proof.SmtSharedInt, self.shared_int_terms.items.len);
            for (self.shared_int_terms.items, 0..) |si, i| {
                sis[i] = .{ .euf_term = si.euf_term, .lia_var = si.lia_var };
            }
            bundle.smt_shared_ints = sis;
        }

        // 4. Deep-clone recorded `smt_steps` (plus any pre-solve `sat.rup_steps` if `checkSat` short-circuited!)
        const total_steps = self.sat.rup_steps.items.len + self.smt_steps.items.len;
        const steps = try allocator.alloc(proof.SmtStep, total_steps);
        var s_built: usize = 0;
        errdefer {
            for (steps[0..s_built]) |*st| st.deinit(allocator);
            allocator.free(steps);
        }
        for (self.sat.rup_steps.items) |rst| {
            steps[s_built] = switch (rst) {
                .add => |l| .{ .rup_add = try allocator.dupe(u32, l) },
                .delete => |l| .{ .rup_del = try allocator.dupe(u32, l) },
            };
            s_built += 1;
        }
        for (self.smt_steps.items) |st| {
            steps[s_built] = switch (st) {
                .rup_add => |l| .{ .rup_add = try allocator.dupe(u32, l) },
                .rup_del => |l| .{ .rup_del = try allocator.dupe(u32, l) },
                .euf_lemma => |el| blk: {
                    const cl = try allocator.dupe(u32, el.clause);
                    errdefer allocator.free(cl);
                    const csteps = try allocator.alloc(proof.CongruenceStep, el.cert.steps.len);
                    var cb: usize = 0;
                    errdefer {
                        for (csteps[0..cb]) |cs| if (cs == .cong) allocator.free(cs.cong.arg_steps);
                        allocator.free(csteps);
                    }
                    for (el.cert.steps, 0..) |cs, ci| {
                        csteps[ci] = switch (cs) {
                            .cong => |cg| .{ .cong = .{ .lhs_node = cg.lhs_node, .rhs_node = cg.rhs_node, .arg_steps = try allocator.dupe(u32, cg.arg_steps) } },
                            else => cs,
                        };
                        cb = ci + 1;
                    }
                    break :blk .{ .euf_lemma = .{ .clause = cl, .cert = .{ .steps = csteps } } };
                },
                .lia_lemma => |ll| blk: {
                    const cl = try allocator.dupe(u32, ll.clause);
                    errdefer allocator.free(cl);
                    const pb = try proof_io.clonePresburgerNode(allocator, &ll.cert);
                    break :blk .{ .lia_lemma = .{ .clause = cl, .cert = pb } };
                },
                .no_bridge => |nb| .{ .no_bridge = nb },
            };
            s_built += 1;
        }
        bundle.cert = .{ .smt = .{ .steps = steps } };
        return bundle;
    }

    // --- CDCL(T) Theory Callbacks invoked by `SatSolver.solveWithTheory` ---

    pub fn propagate(self: *SmtSolver, sat_solver: *SatSolver, trail_start: usize) Error!sat.TheoryAction {
        const cur_level = sat_solver.currentLevel();
        var idx = trail_start;
        while (idx < sat_solver.trail.items.len) : (idx += 1) {
            const lit = sat_solver.trail.items[idx];
            const v = sat.varOf(lit);
            if (v >= self.var_to_euf_atom.items.len) continue;

            // 1. EUF equality/disequality assertion.
            const euf_idx = self.var_to_euf_atom.items[v];
            if (euf_idx != std.math.maxInt(u32)) {
                const atom = self.euf_atoms.items[euf_idx];
                const conflict_opt = if (!sat.isNeg(lit))
                    try self.euf.assertEq(atom.lhs, atom.rhs, lit, cur_level)
                else
                    try self.euf.assertNeq(atom.lhs, atom.rhs, lit, cur_level);
                if (conflict_opt) |clits| {
                    if (self.enable_proof_log) try self.recordEufLemma(clits);
                    return .{ .conflict = clits };
                }
            }

            // 2. LIA inequality assertion onto backtracking trail.
            const lia_idx = self.var_to_lia_atom.items[v];
            if (lia_idx != std.math.maxInt(u32)) {
                try self.lia_trail.append(self.allocator, .{
                    .level = cur_level,
                    .lit = lit,
                    .atom_idx = lia_idx,
                    .negated = sat.isNeg(lit),
                });
            }
        }

        // 3. Eager EUF theory propagation on tracked equality atoms.
        for (self.euf.eq_atoms.items) |ea| {
            if (sat_solver.litVal(ea.pos_lit) == .unassigned and self.euf.areEqual(ea.lhs, ea.rhs)) {
                if (self.enable_proof_log and cur_level == 0) {
                    var rbuf: std.ArrayList(sat.Lit) = .empty;
                    defer rbuf.deinit(self.allocator);
                    try self.explain(sat_solver, ea.pos_lit, &rbuf);
                    try sat_solver.logRupAdd(&.{ea.pos_lit});
                }
                _ = try sat_solver.enqueueTheoryLit(ea.pos_lit);
            }
        }

        return .ok;
    }

    pub fn explain(self: *SmtSolver, _: *SatSolver, propagated_lit: sat.Lit, out: *std.ArrayList(sat.Lit)) Error!void {
        const v = sat.varOf(propagated_lit);
        const euf_idx = self.var_to_euf_atom.items[v];
        std.debug.assert(euf_idx != std.math.maxInt(u32));
        const atom = self.euf_atoms.items[euf_idx];

        // Reason clause is `[propagated_lit, ~r_1, ..., ~r_k]`.
        try out.append(self.allocator, propagated_lit);
        var reasons: std.ArrayList(sat.Lit) = .empty;
        defer reasons.deinit(self.allocator);
        try self.euf.explainEqual(atom.lhs, atom.rhs, &reasons);
        for (reasons.items) |r| {
            try out.append(self.allocator, sat.neg(r));
        }
        if (self.enable_proof_log) try self.recordEufLemma(out.items);
    }

    pub fn backtrack(self: *SmtSolver, target_level: u32) void {
        self.euf.backtrack(target_level);
        while (self.lia_trail.items.len > 0 and self.lia_trail.items[self.lia_trail.items.len - 1].level > target_level) {
            _ = self.lia_trail.pop();
        }
    }

    /// Full theory consistency check + Quantifier E-matching + Nelson-Oppen combination.
    pub fn finalCheck(self: *SmtSolver, sat_solver: *SatSolver) Error!sat.TheoryAction {
        // 0. Bounded E-matching quantifier instantiation round over active EUF congruence classes.
        if (self.quant.hasAxioms() and self.quant_rounds < self.quant.max_rounds) {
            var matches: std.ArrayList(quant_mod.MatchBinding) = .empty;
            defer {
                for (matches.items) |m| self.allocator.free(m.subst);
                matches.deinit(self.allocator);
            }
            try self.quant.findNewMatches(sat_solver, &self.euf, &matches);
            if (matches.items.len > 0) {
                self.quant_rounds += 1;
                sat_solver.backtrack(0);
                self.backtrack(0);
                const saved_scopes = sat_solver.scope_lits.items.len;
                sat_solver.scope_lits.items.len = 0;
                defer sat_solver.scope_lits.items.len = saved_scopes;

                for (matches.items) |mb| {
                    const ax = self.quant.axioms.items[mb.axiom_idx];
                    const inst_lit = try self.instantiatePatFormula(ax.body, mb.subst);
                    try sat_solver.addBinary(sat.neg(ax.guard_lit), inst_lit);
                }
                try self.syncVarTables();
                return .recheck;
            }
        }

        // 0a. Algebraic Datatypes (`QF_DT`): exact occurs-check acyclicity + lazy exhaustiveness & eta-expansion!
        if (self.datatypes.hasDatatypes()) {
            var cycle: std.ArrayList(dt_mod.CycleEdge) = .empty;
            defer cycle.deinit(self.allocator);
            if (try self.datatypes.detectCycle(&self.euf, &cycle)) {
                self.theory_conflict_buf.clearRetainingCapacity();
                var seen_lits: std.AutoHashMapUnmanaged(sat.Lit, void) = .empty;
                defer seen_lits.deinit(self.allocator);
                var reasons: std.ArrayList(sat.Lit) = .empty;
                defer reasons.deinit(self.allocator);

                const clen = cycle.items.len;
                for (0..clen) |m| {
                    const u_child = cycle.items[m].child_term;
                    const next_ctor = cycle.items[(m + 1) % clen].ctor_term;
                    reasons.clearRetainingCapacity();
                    try self.euf.explainEqual(u_child, next_ctor, &reasons);
                    for (reasons.items) |r| {
                        const nl = sat.neg(r);
                        const gop = try seen_lits.getOrPut(self.allocator, nl);
                        if (!gop.found_existing) try self.theory_conflict_buf.append(self.allocator, nl);
                    }
                }
                return .{ .conflict = self.theory_conflict_buf.items };
            }

            var dt_actions: std.ArrayList(dt_mod.PendingDtAction) = .empty;
            defer dt_actions.deinit(self.allocator);
            try self.datatypes.collectPendingActions(&self.euf, &dt_actions);
            if (dt_actions.items.len > 0) {
                sat_solver.backtrack(0);
                self.backtrack(0);
                const saved_scopes = sat_solver.scope_lits.items.len;
                sat_solver.scope_lits.items.len = 0;
                defer sat_solver.scope_lits.items.len = saved_scopes;

                var lits_buf: std.ArrayList(sat.Lit) = .empty;
                defer lits_buf.deinit(self.allocator);
                var sel_args: std.ArrayList(TermId) = .empty;
                defer sel_args.deinit(self.allocator);

                for (dt_actions.items) |act| {
                    switch (act) {
                        .exhaustiveness => |ex| {
                            const dt_info = self.datatypes.datatypeInfo(ex.dt_id);
                            lits_buf.clearRetainingCapacity();
                            for (0..dt_info.ctors.len) |ci| {
                                try lits_buf.append(self.allocator, try self.mkDtTester(ex.dt_id, @intCast(ci), ex.term));
                            }
                            try sat_solver.addClause(lits_buf.items);
                        },
                        .eta_expand => |eta| {
                            const dt_info = self.datatypes.datatypeInfo(eta.dt_id);
                            const cinfo = dt_info.ctors[eta.ctor_idx];
                            sel_args.clearRetainingCapacity();
                            for (0..cinfo.fields.len) |fi| {
                                const st = try self.mkDtSelect(eta.dt_id, eta.ctor_idx, @intCast(fi), eta.term);
                                try sel_args.append(self.allocator, st);
                            }
                            const ctor_t = try self.mkDtConstructAtDepth(eta.dt_id, eta.ctor_idx, sel_args.items, eta.next_depth);
                            const is_c = try self.mkDtTester(eta.dt_id, eta.ctor_idx, eta.term);
                            const eq_t = try self.mkEufEq(eta.term, ctor_t);
                            try sat_solver.addBinary(sat.neg(is_c), eq_t);
                        },
                    }
                }
                try self.syncVarTables();
                return .recheck;
            }
        }

        // 0b. First-Class Lazy Theory of Arrays (Read-Over-Write + Extensionality).
        if (self.arrays.hasArrays()) {
            var actions: std.ArrayList(arrays_mod.PendingArrayAction) = .empty;
            defer actions.deinit(self.allocator);
            try self.arrays.collectPendingActions(&self.euf, &actions);
            if (actions.items.len > 0) {
                sat_solver.backtrack(0);
                self.backtrack(0);
                const saved_scopes = sat_solver.scope_lits.items.len;
                sat_solver.scope_lits.items.len = 0;
                defer sat_solver.scope_lits.items.len = saved_scopes;

                for (actions.items) |act| {
                    switch (act) {
                        .row => |r| {
                            const st = r.store_rec;
                            const sel = r.select_rec;
                            const eq_arr: ?sat.Lit = if (sel.arr == st.term) null else try self.mkEufEq(sel.arr, st.term);
                            const eq_val = try self.mkEufEq(sel.term, st.val);
                            if (st.idx == sel.idx) {
                                // RoW1 (syntactically identical index): (sel.arr == st.term) => (sel.term == st.val)
                                if (eq_arr) |ea| {
                                    try sat_solver.addBinary(sat.neg(ea), eq_val);
                                } else {
                                    try sat_solver.addUnit(eq_val);
                                }
                            } else {
                                const eq_idx = try self.mkEufEq(st.idx, sel.idx);
                                // RoW1: (sel.arr == st.term) & (st.idx == sel.idx) => (sel.term == st.val)
                                if (eq_arr) |ea| {
                                    try sat_solver.addTernary(sat.neg(ea), sat.neg(eq_idx), eq_val);
                                } else {
                                    try sat_solver.addBinary(sat.neg(eq_idx), eq_val);
                                }
                                // RoW2: (sel.arr == st.term) & (st.idx != sel.idx) => (sel.term == select(st.base, sel.idx))
                                const base_sel = try self.mkSelect(r.sort_id, st.base, sel.idx);
                                const eq_base = try self.mkEufEq(sel.term, base_sel);
                                if (eq_arr) |ea| {
                                    try sat_solver.addTernary(sat.neg(ea), eq_idx, eq_base);
                                } else {
                                    try sat_solver.addBinary(eq_idx, eq_base);
                                }
                            }
                        },
                        .extensionality => |ext| {
                            const info = self.arrays.sortInfo(ext.sort_id);
                            const k_euf = try self.mkEufConst(self.newFuncSymbol());
                            switch (info.spec.idx_kind) {
                                .uf => {},
                                .int => {
                                    const kv = try self.newIntVar();
                                    try self.registerSharedIntTerm(k_euf, kv);
                                },
                                .bv => {
                                    const kb = try self.bv.bvFresh(@intCast(info.spec.idx_param));
                                    try self.registerSharedBvTerm(k_euf, kb);
                                },
                            }
                            const sa = try self.mkSelect(ext.sort_id, ext.lhs, k_euf);
                            const sb = try self.mkSelect(ext.sort_id, ext.rhs, k_euf);
                            const eq_ab = try self.mkEufEq(ext.lhs, ext.rhs);
                            const eq_s = try self.mkEufEq(sa, sb);
                            // (a != b) => (select(a, k) != select(b, k))
                            try sat_solver.addBinary(eq_ab, sat.neg(eq_s));
                        },
                    }
                }
                try self.syncVarTables();
                return .recheck;
            }
        }

        // 0c. Lazy EUF <-> QF_BV equality sharing (`QF_ABV`).
        if (self.shared_bv_terms.items.len >= 2) {
            var emitted_bv_bridge = false;
            for (0..self.shared_bv_terms.items.len) |i| {
                const ti = self.shared_bv_terms.items[i];
                for (i + 1..self.shared_bv_terms.items.len) |j| {
                    const tj = self.shared_bv_terms.items[j];
                    if (ti.bv_val.width != tj.bv_val.width) continue;
                    const euf_eq = self.euf.areEqual(ti.euf_term, tj.euf_term);
                    const bv_eq = self.bv.evalModel(sat_solver, ti.bv_val) == self.bv.evalModel(sat_solver, tj.bv_val);
                    if (euf_eq != bv_eq) {
                        const key = pairKey(ti.euf_term, tj.euf_term);
                        if (!self.bv_eq_linked.contains(key)) {
                            if (!emitted_bv_bridge) {
                                sat_solver.backtrack(0);
                                self.backtrack(0);
                                emitted_bv_bridge = true;
                            }
                            const saved_scopes = sat_solver.scope_lits.items.len;
                            sat_solver.scope_lits.items.len = 0;
                            defer sat_solver.scope_lits.items.len = saved_scopes;
                            const eq_euf = try self.mkEufEq(ti.euf_term, tj.euf_term);
                            const eq_bv_aig = try self.bv.bvEq(ti.bv_val, tj.bv_val);
                            const eq_bv = try self.bv.aig.blastToSat(sat_solver, eq_bv_aig);
                            try sat_solver.addBinary(sat.neg(eq_euf), eq_bv);
                            try sat_solver.addBinary(eq_euf, sat.neg(eq_bv));
                            try self.bv_eq_linked.put(self.allocator, key, {});
                        }
                    }
                }
            }
            if (emitted_bv_bridge) {
                try self.syncVarTables();
                return .recheck;
            }
        }

        if (self.lia_trail.items.len == 0 and self.shared_int_terms.items.len == 0) {
            return .ok;
        }

        // Build LIA system: active LIA assertions + all EUF-entailed equalities between shared Int terms.
        const SharedEqInfo = struct { a: TermId, b: TermId, base_cidx: u32 };
        var shared_eqs: std.ArrayList(SharedEqInfo) = .empty;
        defer shared_eqs.deinit(self.allocator);

        var solver = lia_mod.LiaSolver.init(self.allocator);
        defer solver.deinit();

        const n_lia_trail: u32 = @intCast(self.lia_trail.items.len);
        for (self.lia_trail.items) |entry| {
            const atom = self.lia_atoms.items[entry.atom_idx];
            if (!entry.negated) {
                try solver.addLe(atom.terms, atom.rhs);
            } else {
                const plus_one = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                try solver.addGe(atom.terms, plus_one);
            }
        }

        // Nelson-Oppen Direction 1 (EUF -> LIA): propagate EUF equalities on shared Int terms into LIA.
        for (0..self.shared_int_terms.items.len) |i| {
            const ti = self.shared_int_terms.items[i];
            for (i + 1..self.shared_int_terms.items.len) |j| {
                const tj = self.shared_int_terms.items[j];
                if (ti.lia_var == tj.lia_var) continue;
                if (self.euf.areEqual(ti.euf_term, tj.euf_term)) {
                    const base_cidx: u32 = @intCast(solver.ineqs.items.len);
                    try solver.addEq(&.{
                        .{ .var_id = ti.lia_var, .coeff = 1 },
                        .{ .var_id = tj.lia_var, .coeff = -1 },
                    }, 0);
                    try shared_eqs.append(self.allocator, .{ .a = ti.euf_term, .b = tj.euf_term, .base_cidx = base_cidx });
                }
            }
        }

        var res = try solver.solve();
        switch (res) {
            .unsat => |*cert| {
                defer cert.deinit(self.allocator);
                try self.extractMinimalLiaConflict(cert, n_lia_trail, shared_eqs.items);
                if (self.enable_proof_log) {
                    try self.recordLiaConflictWithProof(sat_solver, cert, n_lia_trail, shared_eqs.items);
                }
                return .{ .conflict = self.theory_conflict_buf.items };
            },
            .sat => |model| {
                if (self.last_lia_model) |*old| old.deinit();
                self.last_lia_model = model;
            },
        }

        // Nelson-Oppen Direction 2 (LIA -> EUF): model-based equality sharing + splitting-on-demand.
        if (self.shared_int_terms.items.len >= 2) {
            const cur_model = &self.last_lia_model.?;
            for (0..self.shared_int_terms.items.len) |i| {
                const ti = self.shared_int_terms.items[i];
                for (i + 1..self.shared_int_terms.items.len) |j| {
                    const tj = self.shared_int_terms.items[j];
                    if (self.euf.areEqual(ti.euf_term, tj.euf_term)) continue;
                    if (cur_model.get(ti.lia_var) != cur_model.get(tj.lia_var)) continue;

                    // LIA model accidentally equated `ti` and `tj` while EUF keeps them distinct!
                    // Check if `ti != tj` is actually satisfiable in LIA; if so, prefer the disequal model,
                    // otherwise LIA entails `ti == tj` (or needs interface split).
                    const diff_terms = [_]lia_mod.Term{
                        .{ .var_id = ti.lia_var, .coeff = 1 },
                        .{ .var_id = tj.lia_var, .coeff = -1 },
                    };

                    // Test `ti < tj` (i.e. `ti - tj <= -1`) and `ti > tj` (`tj - ti <= -1`).
                    var lt_res = try solver.checkImpliesLe(&.{
                        .{ .var_id = tj.lia_var, .coeff = 1 },
                        .{ .var_id = ti.lia_var, .coeff = -1 },
                    }, 0); // Wait: checkImpliesLe checks UNSAT of `sum >= rhs + 1`, i.e., `tj - ti >= 1` <=> `ti < tj`!
                    if (lt_res == .sat) {
                        // `ti < tj` IS satisfiable! Adopt this disequal model unless another pair collides.
                        // Even stronger & always complete: introduce interface equality split atom!
                        lt_res.deinit(self.allocator);
                        return try self.emitInterfaceSplit(sat_solver, ti, tj);
                    }
                    defer lt_res.deinit(self.allocator);

                    var gt_res = try solver.checkImpliesLe(&diff_terms, 0); // tests `ti - tj >= 1` <=> `ti > tj`
                    if (gt_res == .sat) {
                        gt_res.deinit(self.allocator);
                        return try self.emitInterfaceSplit(sat_solver, ti, tj);
                    }
                    defer gt_res.deinit(self.allocator);

                    // BOTH `ti < tj` and `ti > tj` are UNSAT => LIA strictly entails `ti == tj`!
                    // Check if asserting `ti == tj` into EUF causes an immediate conflict:
                    const cur_lvl = sat_solver.currentLevel();
                    const euf_conflict = try self.euf.assertEq(ti.euf_term, tj.euf_term, sat.invalid_clause, cur_lvl + 1);
                    defer self.euf.backtrack(cur_lvl);

                    if (!self.enable_proof_log and euf_conflict != null) {
                        const raw_euf_cl = euf_conflict.?;
                        // Combine LIA proof reasons for `ti == tj` + EUF reasons (excluding sentinel `invalid_clause`)!
                        self.theory_conflict_buf.clearRetainingCapacity();
                        var seen_lits: std.AutoHashMapUnmanaged(sat.Lit, void) = .empty;
                        defer seen_lits.deinit(self.allocator);

                        for (raw_euf_cl) |l| {
                            if (sat.varOf(l) == sat.varOf(sat.invalid_clause)) continue;
                            const gop = try seen_lits.getOrPut(self.allocator, l);
                            if (!gop.found_existing) try self.theory_conflict_buf.append(self.allocator, l);
                        }
                        try self.appendLiaCertReasons(&lt_res.unsat, n_lia_trail, shared_eqs.items, &seen_lits);
                        try self.appendLiaCertReasons(&gt_res.unsat, n_lia_trail, shared_eqs.items, &seen_lits);
                        return .{ .conflict = self.theory_conflict_buf.items };
                    }
                    // No conflict yet; emit interface split so EUF & LIA synchronize cleanly on `ti == tj`.
                    return try self.emitInterfaceSplit(sat_solver, ti, tj);
                }
            }
        }

        return .ok;
    }

    fn emitInterfaceSplit(self: *SmtSolver, sat_solver: *SatSolver, ti: SharedIntTerm, tj: SharedIntTerm) Error!sat.TheoryAction {
        const key = pairKey(ti.euf_term, tj.euf_term);
        if (self.interface_linked.contains(key)) return .ok;
        try self.interface_linked.put(self.allocator, key, {});

        // Introduce global tautological interface link: `e_ij <=> (ti <= tj and tj <= ti)`.
        sat_solver.backtrack(0);
        self.backtrack(0);
        const saved_scopes = sat_solver.scope_lits.items.len;
        sat_solver.scope_lits.items.len = 0;
        defer sat_solver.scope_lits.items.len = saved_scopes;

        const e_lit = try self.mkEufEq(ti.euf_term, tj.euf_term);
        const le_lit = try self.mkLiaLe(&.{
            .{ .var_id = ti.lia_var, .coeff = 1 },
            .{ .var_id = tj.lia_var, .coeff = -1 },
        }, 0);
        const ge_lit = try self.mkLiaLe(&.{
            .{ .var_id = tj.lia_var, .coeff = 1 },
            .{ .var_id = ti.lia_var, .coeff = -1 },
        }, 0);

        if (self.enable_proof_log) {
            const atom = self.euf_atoms.items[self.var_to_euf_atom.items[sat.varOf(e_lit)]];
            const va = self.euf_to_lia_var.get(atom.lhs).?;
            const le_actual = if (va == ti.lia_var) le_lit else ge_lit;
            const ge_actual = if (va == ti.lia_var) ge_lit else le_lit;
            try self.smt_steps.append(self.allocator, .{ .no_bridge = .{
                .eq_var = sat.varOf(e_lit),
                .le_var = sat.varOf(le_actual),
                .ge_var = sat.varOf(ge_actual),
            } });
        }

        try sat_solver.addBinary(sat.neg(e_lit), le_lit);
        try sat_solver.addBinary(sat.neg(e_lit), ge_lit);
        try sat_solver.addTernary(e_lit, sat.neg(le_lit), sat.neg(ge_lit));
        try self.syncVarTables();
        return .recheck;
    }

    fn instantiatePatTerm(self: *SmtSolver, pid: quant_mod.PatTermId, subst: []const TermId) Allocator.Error!TermId {
        return switch (self.quant.pat_terms.items[pid]) {
            .bvar => |idx| subst[idx],
            .ground => |t| t,
            .app => |pa| blk: {
                const pat_args = self.quant.pat_args.items[pa.args_offset..][0..pa.args_len];
                const ground_args = try self.allocator.alloc(TermId, pat_args.len);
                defer self.allocator.free(ground_args);
                for (pat_args, 0..) |arg_p, i| ground_args[i] = try self.instantiatePatTerm(arg_p, subst);
                break :blk try self.euf.mkApp(pa.func_id, ground_args);
            },
        };
    }

    fn instantiatePatFormula(self: *SmtSolver, fid: quant_mod.PatFormulaId, subst: []const TermId) sat.Error!sat.Lit {
        return switch (self.quant.pat_formulas.items[fid]) {
            .bool_const => |b| blk: {
                const t = try self.newBoolVar();
                try self.sat.addUnit(t);
                break :blk if (b) t else sat.neg(t);
            },
            .eq => |e| try self.mkEufEq(try self.instantiatePatTerm(e.lhs, subst), try self.instantiatePatTerm(e.rhs, subst)),
            .neq => |e| sat.neg(try self.mkEufEq(try self.instantiatePatTerm(e.lhs, subst), try self.instantiatePatTerm(e.rhs, subst))),
            .not_ => |inner| sat.neg(try self.instantiatePatFormula(inner, subst)),
            .and_ => |b| try self.mkAnd(try self.instantiatePatFormula(b.lhs, subst), try self.instantiatePatFormula(b.rhs, subst)),
            .or_ => |b| try self.mkOr(try self.instantiatePatFormula(b.lhs, subst), try self.instantiatePatFormula(b.rhs, subst)),
            .implies => |b| try self.mkOr(sat.neg(try self.instantiatePatFormula(b.lhs, subst)), try self.instantiatePatFormula(b.rhs, subst)),
        };
    }

    fn ensureProofEufEqAtom(self: *SmtSolver, sat_solver: *SatSolver, lhs: TermId, rhs: TermId) sat.Error!sat.Lit {
        const key = pairKey(lhs, rhs);
        if (self.interface_eq_map.get(key)) |existing| return existing;
        const v = try sat_solver.newVar();
        try self.syncVarTables();
        const pos = sat.posLit(v);
        const atom_idx: u32 = @intCast(self.euf_atoms.items.len);
        try self.euf_atoms.append(self.allocator, .{ .sat_var = v, .lhs = lhs, .rhs = rhs });
        self.var_to_euf_atom.items[v] = atom_idx;
        try self.euf.trackEqAtom(pos, lhs, rhs);
        try self.interface_eq_map.put(self.allocator, key, pos);
        return pos;
    }

    fn recordEufLemma(self: *SmtSolver, clits: []const sat.Lit) Allocator.Error!void {
        var eq_idx_map: std.AutoHashMapUnmanaged(sat.Lit, u32) = .empty;
        defer eq_idx_map.deinit(self.allocator);

        var next_eq_idx: u32 = 0;
        var diseq_atom: ?EufAtom = null;
        for (clits) |lit| {
            const nl = sat.neg(lit);
            const euf_idx = self.var_to_euf_atom.items[sat.varOf(nl)];
            const atom = self.euf_atoms.items[euf_idx];
            if (!sat.isNeg(nl)) {
                try eq_idx_map.put(self.allocator, nl, next_eq_idx);
                next_eq_idx += 1;
            } else {
                diseq_atom = atom;
            }
        }
        const da = diseq_atom orelse return;
        var ccert = try self.euf.buildCongruenceCert(self.allocator, da.lhs, da.rhs, &eq_idx_map);
        errdefer ccert.deinit(self.allocator);
        const cl_copy = try self.allocator.dupe(u32, clits);
        errdefer self.allocator.free(cl_copy);
        try self.smt_steps.append(self.allocator, .{ .euf_lemma = .{
            .clause = cl_copy,
            .cert = ccert.congruence,
        } });
    }

    fn recordLiaConflictWithProof(
        self: *SmtSolver,
        sat_solver: *SatSolver,
        cert: *const proof.ProofCertificate,
        n_lia_trail: u32,
        shared_eqs: anytype,
    ) Error!void {
        var used_cidx: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer used_cidx.deinit(self.allocator);
        const total_base = n_lia_trail + @as(u32, @intCast(shared_eqs.len)) * 2;
        switch (cert.*) {
            .farkas => |f| for (f.multipliers) |fw| {
                if (fw.constraint_idx < total_base) try used_cidx.put(self.allocator, fw.constraint_idx, {});
            },
            .presburger => |*p| try collectPresburgerIndices(self.allocator, p, total_base, &used_cidx),
            else => {},
        }

        // Collect ordered minimal `lia_trail` rows and shared EUF equalities.
        var mini_solver = lia_mod.LiaSolver.init(self.allocator);
        defer mini_solver.deinit();
        var lia_clause: std.ArrayList(u32) = .empty;
        defer lia_clause.deinit(self.allocator);

        for (0..n_lia_trail) |t_idx| {
            if (!used_cidx.contains(@intCast(t_idx))) continue;
            const entry = self.lia_trail.items[t_idx];
            const atom = self.lia_atoms.items[entry.atom_idx];
            if (!entry.negated) {
                try mini_solver.addLe(atom.terms, atom.rhs);
            } else {
                const plus_one = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                try mini_solver.addGe(atom.terms, plus_one);
            }
            try lia_clause.append(self.allocator, sat.neg(entry.lit));
        }

        var any_shared = false;
        for (shared_eqs, 0..) |seq, m| {
            const b0: u32 = n_lia_trail + @as(u32, @intCast(m)) * 2;
            if (!used_cidx.contains(b0) and !used_cidx.contains(b0 + 1)) continue;
            any_shared = true;

            const e_lit = try self.ensureProofEufEqAtom(sat_solver, seq.a, seq.b);
            // Emit `euf_lemma` proving `[e_lit, ~r_1, ..., ~r_p]`.
            var euf_cl: std.ArrayList(sat.Lit) = .empty;
            defer euf_cl.deinit(self.allocator);
            try euf_cl.append(self.allocator, e_lit);
            var euf_reasons: std.ArrayList(sat.Lit) = .empty;
            defer euf_reasons.deinit(self.allocator);
            const atom = self.euf_atoms.items[self.var_to_euf_atom.items[sat.varOf(e_lit)]];
            try self.euf.explainEqual(atom.lhs, atom.rhs, &euf_reasons);
            for (euf_reasons.items) |r| try euf_cl.append(self.allocator, sat.neg(r));
            try self.recordEufLemma(euf_cl.items);

            // Match `ProofChecker.verifySmt` exact row order for `posLit(e_var)`: `(va - vb <= 0)`, `(vb - va <= 0)`.
            const va = self.euf_to_lia_var.get(atom.lhs).?;
            const vb = self.euf_to_lia_var.get(atom.rhs).?;
            try mini_solver.addLe(&.{ .{ .var_id = va, .coeff = 1 }, .{ .var_id = vb, .coeff = -1 } }, 0);
            try mini_solver.addLe(&.{ .{ .var_id = vb, .coeff = 1 }, .{ .var_id = va, .coeff = -1 } }, 0);
            try lia_clause.append(self.allocator, sat.neg(e_lit));
        }

        var mini_res = try mini_solver.solve();
        defer mini_res.deinit(self.allocator);
        if (mini_res != .unsat) return;

        const pb_node: proof.PresburgerNode = switch (mini_res.unsat) {
            .farkas => |f| .{ .farkas = try self.allocator.dupe(proof.FarkasWeight, f.multipliers) },
            .presburger => |*p| try proof_io.clonePresburgerNode(self.allocator, p),
            else => return,
        };
        errdefer pb_node.deinit(self.allocator);
        const cl_copy = try self.allocator.dupe(u32, lia_clause.items);
        errdefer self.allocator.free(cl_copy);
        try self.smt_steps.append(self.allocator, .{ .lia_lemma = .{
            .clause = cl_copy,
            .cert = pb_node,
        } });

        // When shared EUF equalities were resolved out into `theory_conflict_buf`,
        // `theory_conflict_buf` is 1-step RUP from the emitted `euf_lemma`(s) + `lia_lemma`!
        if (any_shared) {
            try sat_solver.logRupAdd(self.theory_conflict_buf.items);
        }
    }

    fn extractMinimalLiaConflict(
        self: *SmtSolver,
        cert: *const proof.ProofCertificate,
        n_lia_trail: u32,
        shared_eqs: anytype,
    ) Allocator.Error!void {
        self.theory_conflict_buf.clearRetainingCapacity();
        var seen_lits: std.AutoHashMapUnmanaged(sat.Lit, void) = .empty;
        defer seen_lits.deinit(self.allocator);
        try self.appendLiaCertReasons(cert, n_lia_trail, shared_eqs, &seen_lits);
        // Defensive fallback: if certificate referenced zero base indices (should not happen), include all trail lits.
        if (self.theory_conflict_buf.items.len == 0) {
            for (self.lia_trail.items) |entry| {
                try self.theory_conflict_buf.append(self.allocator, sat.neg(entry.lit));
            }
        }
    }

    fn appendLiaCertReasons(
        self: *SmtSolver,
        cert: *const proof.ProofCertificate,
        n_lia_trail: u32,
        shared_eqs: anytype,
        seen_lits: *std.AutoHashMapUnmanaged(sat.Lit, void),
    ) Allocator.Error!void {
        var used_cidx: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer used_cidx.deinit(self.allocator);

        const total_base = n_lia_trail + @as(u32, @intCast(shared_eqs.len)) * 2;
        switch (cert.*) {
            .farkas => |f| {
                for (f.multipliers) |fw| {
                    if (fw.constraint_idx < total_base) try used_cidx.put(self.allocator, fw.constraint_idx, {});
                }
            },
            .presburger => |*p| try collectPresburgerIndices(self.allocator, p, total_base, &used_cidx),
            else => {},
        }

        var it = used_cidx.keyIterator();
        while (it.next()) |kptr| {
            const cidx = kptr.*;
            if (cidx < n_lia_trail) {
                const nl = sat.neg(self.lia_trail.items[cidx].lit);
                const gop = try seen_lits.getOrPut(self.allocator, nl);
                if (!gop.found_existing) try self.theory_conflict_buf.append(self.allocator, nl);
            } else {
                // Constraint came from EUF shared equality `shared_eqs[(cidx - n_lia_trail) / 2]`.
                const seq = shared_eqs[(cidx - n_lia_trail) / 2];
                var euf_reasons: std.ArrayList(sat.Lit) = .empty;
                defer euf_reasons.deinit(self.allocator);
                try self.euf.explainEqual(seq.a, seq.b, &euf_reasons);
                for (euf_reasons.items) |r| {
                    const nl = sat.neg(r);
                    const gop = try seen_lits.getOrPut(self.allocator, nl);
                    if (!gop.found_existing) try self.theory_conflict_buf.append(self.allocator, nl);
                }
            }
        }
    }
};

fn collectPresburgerIndices(
    allocator: Allocator,
    node: *const proof.PresburgerNode,
    total_base: u32,
    out: *std.AutoHashMapUnmanaged(u32, void),
) Allocator.Error!void {
    switch (node.*) {
        .farkas => |weights| {
            for (weights) |fw| {
                if (fw.constraint_idx < total_base) try out.put(allocator, fw.constraint_idx, {});
            }
        },
        .div_direct => {},
        .steps => |s| try collectStepsIndices(allocator, s.derived, total_base, out),
        .with_cuts => |wc| {
            try collectStepsIndices(allocator, wc.derived, total_base, out);
            try collectPresburgerIndices(allocator, wc.child, total_base, out);
        },
        .branch_split => |b| {
            try collectPresburgerIndices(allocator, b.left, total_base, out);
            try collectPresburgerIndices(allocator, b.right, total_base, out);
        },
    }
}

fn collectStepsIndices(
    allocator: Allocator,
    steps: []const proof.CuttingPlaneStep,
    total_base: u32,
    out: *std.AutoHashMapUnmanaged(u32, void),
) Allocator.Error!void {
    for (steps) |st| switch (st) {
        .farkas_combine => |weights| {
            for (weights) |fw| {
                if (fw.constraint_idx < total_base) try out.put(allocator, fw.constraint_idx, {});
            }
        },
        .cg_round => |cg| {
            if (cg.source_idx < total_base) try out.put(allocator, cg.source_idx, {});
        },
    };
}

fn pairKey(a: TermId, b: TermId) u64 {
    const lo = @min(a, b);
    const hi = @max(a, b);
    return (@as(u64, lo) << 32) | @as(u64, hi);
}
