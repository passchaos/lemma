const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const lia_mod = @import("lia.zig");
const simplex_mod = @import("simplex.zig");
const rat_simplex = @import("rational_simplex.zig");
const bv_mod = @import("bv.zig");
const fp_mod = @import("fp.zig");
const proof = @import("proof.zig");
const expr = @import("expr.zig");
const proof_io = @import("proof_io.zig");
const quant_mod = @import("quant.zig");
const mbqi_mod = @import("mbqi.zig");
const arrays_mod = @import("arrays.zig");
const abv_memory = @import("abv_memory.zig");
const dt_mod = @import("datatypes.zig");
const str_mod = @import("strings.zig");
const bv_prop_mod = @import("bv_prop.zig");
const bv_simp_mod = @import("bv_simplify.zig");
const word_bv_opt = @import("word_bv_opt.zig");
pub const QuantEngine = quant_mod.QuantEngine;
pub const MbqiEngine = mbqi_mod.MbqiEngine;
pub const ArraySolver = arrays_mod.ArraySolver;
pub const ArraySortId = arrays_mod.ArraySortId;
pub const ArraySortSpec = arrays_mod.ArraySortSpec;
pub const MapArrayOp = arrays_mod.MapArrayOp;
pub const DatatypeSolver = dt_mod.DatatypeSolver;
pub const DatatypeId = dt_mod.DatatypeId;
pub const StringSolver = str_mod.StringSolver;
pub const RegexId = str_mod.RegexId;
pub const BvPropSolver = bv_prop_mod.BvPropSolver;
pub const BvPropNodeId = bv_prop_mod.NodeId;
pub const BvAbsVal = bv_prop_mod.BvAbsVal;

pub const SatSolver = sat.SatSolver;
pub const EufSolver = euf_mod.EufSolver;
pub const BvBuilder = bv_mod.BvBuilder;
pub const BvVal = bv_mod.BvVal;
pub const FpBuilder = fp_mod.FpBuilder;
pub const FpVal = fp_mod.FpVal;
pub const FpFormat = fp_mod.FpFormat;
pub const RoundingMode = fp_mod.RoundingMode;
pub const TermId = euf_mod.TermId;
pub const SolveResult = sat.SolveResult;

pub const Error = Allocator.Error || sat.Error || lia_mod.Error || bv_mod.BvError;

/// Linear inequality atom `sum(terms) <= rhs` attached to a SAT boolean variable.
/// - `posLit(sat_var)` TRUE  => `sum(terms) <= rhs`
/// - `negLit(sat_var)` TRUE  => `sum(terms) >= rhs + 1` (i.e. `-sum(terms) <= -(rhs + 1)`)
pub const LiaAtom = struct {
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

/// Word-level `1..128`-bit `BvPropSolver` predicate linked to a CDCL SAT literal.
pub const BvPropAtom = struct {
    pos_lit: sat.Lit,
    prop_node: BvPropNodeId,
    neg_prop_node: BvPropNodeId,
    rooted: bool = false,
};

/// Shared `1..128`-bit `BvPropSolver` term participating in EUF <-> `QF_ABV` equality sharing.
pub const SharedBvPropTerm = struct {
    euf_term: TermId,
    width: u8,
    node: BvPropNodeId,
};

/// Word-level `QF_BV` <-> `QF_LIA` cross-theory bridge item (`lia_var == bv2nat(bv_node)`).
pub const BvPropLiaBridge = struct {
    bv_node: BvPropNodeId,
    width: u8,
    lia_var: u32,
    src_lia_var: ?u32 = null,
};

/// Combined CDCL(T) + Nelson-Oppen SMT Solver supporting:
/// - Pure propositional SAT (`src/sat.zig`)
/// - `QF_UF`: Incremental EUF congruence closure + O(log N) LCA explanations (`src/euf.zig`)
/// - `QF_LIA`: Incremental LIA with backtracking assertion trail & Farkas minimal conflict clauses (`src/lia.zig`)
/// - `QF_UFLIA`: Nelson-Oppen model-based equality sharing & splitting-on-demand between EUF & LIA
/// - `QF_BV` & `QF_ABV`: Both AIG bit-blasting (`<= 64`-bit `src/bv.zig`) and incremental `1..128`-bit word-level reduced-product `BvPropSolver` (`src/bv_prop.zig`)
pub const SmtSolver = struct {
    allocator: Allocator,
    sat: SatSolver,
    euf: EufSolver,
    bv: BvBuilder,
    bv_prop: BvPropSolver,
    quant: QuantEngine,
    mbqi: MbqiEngine,
    arrays: ArraySolver,
    datatypes: DatatypeSolver,
    strings: StringSolver,
    empty_str_term: ?TermId = null,

    // Mapping from SAT variable -> theory atom index (`maxInt(u32)` if pure boolean).
    var_to_euf_atom: std.ArrayList(u32) = .empty,
    var_to_lia_atom: std.ArrayList(u32) = .empty,
    euf_atoms: std.ArrayList(EufAtom) = .empty,
    lia_atoms: std.ArrayList(LiaAtom) = .empty,

    // Incremental backtracking LIA assertion trail + persistent warm `SparseTableau` (`v1.4.0`)
    lia_trail: std.ArrayList(LiaTrailEntry) = .empty,
    lia_var_count: u32 = 0,
    enable_inc_simplex: bool = true,
    enable_exact_gmi_bnb: bool = true,
    enable_abv_memory: bool = true,
    inc_lia_tab: ?simplex_mod.SparseTableau = null,
    inc_tab_level0_count: usize = 0,
    inc_exact_lia: ?rat_simplex.RationalSimplex = null,
    inc_exact_lia_l0_lits: std.ArrayList(sat.Lit) = .empty,
    lia_atom_slacks: std.ArrayList(?u32) = .empty,
    last_unsat_assumptions: std.ArrayList(sat.Lit) = .empty,

    // Nelson-Oppen shared Int <-> EUF terms + cached interface equality atoms
    shared_int_terms: std.ArrayList(SharedIntTerm) = .empty,
    euf_to_lia_var: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    interface_eq_map: std.AutoHashMapUnmanaged(u64, sat.Lit) = .empty,
    interface_linked: std.AutoHashMapUnmanaged(u64, void) = .empty,
    // Shared BV <-> EUF terms (`QF_ABV` / `QF_AUFBV`)
    shared_bv_terms: std.ArrayList(SharedBvTerm) = .empty,
    euf_to_bv_idx: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    bv_eq_linked: std.AutoHashMapUnmanaged(u64, void) = .empty,
    bv_simp_ref: ?*bv_simp_mod.BvSimplifier = null,
    euf_to_bv_simp: std.AutoHashMapUnmanaged(TermId, bv_simp_mod.BvExprId) = .empty,

    // Incremental `1..128`-bit word-level `BvPropSolver` atoms, `QF_ABV` shared terms & `bv2nat`/`int2bv` LIA bridge
    bv_prop_atoms: std.ArrayList(BvPropAtom) = .empty,
    shared_bv_prop_terms: std.ArrayList(SharedBvPropTerm) = .empty,
    euf_to_bv_prop_idx: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    bv_prop_eq_linked: std.AutoHashMapUnmanaged(u64, void) = .empty,
    bv_lia_bridges: std.ArrayList(BvPropLiaBridge) = .empty,
    bv2nat_cache: std.AutoHashMapUnmanaged(BvPropNodeId, u32) = .empty,
    int2bv_cache: std.AutoHashMapUnmanaged(u64, BvPropNodeId) = .empty,
    last_bv_prop_model: ?[]u128 = null,
    last_bv_prop_conflict_nodes: std.ArrayList(BvPropNodeId) = .empty,
    bv_prop_incomplete: bool = false,

    // Last SAT model from LIA (owned and freed on next solve / deinit)
    last_lia_model: ?lia_mod.Model = null,
    // Read-only winning model retained after rolling back an optimization scope.
    // Never copy these assignments into the live SAT trail.
    last_opt_sat_model: ?[]u8 = null,
    last_opt_euf_model: ?[]TermId = null,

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
    mbqi_incomplete: bool = false,
    int_const_euf: std.AutoHashMapUnmanaged(i128, TermId) = .empty,
    euf_to_int_const: std.AutoHashMapUnmanaged(TermId, i128) = .empty,
    ite_int_defs: std.AutoHashMapUnmanaged(u32, IteIntDef) = .empty,

    pub fn init(allocator: Allocator) Allocator.Error!SmtSolver {
        var bv_inst = try BvBuilder.init(allocator);
        errdefer bv_inst.deinit();
        const str_inst = try StringSolver.init(allocator);
        return .{
            .allocator = allocator,
            .sat = SatSolver.init(allocator),
            .euf = EufSolver.init(allocator),
            .bv = bv_inst,
            .bv_prop = BvPropSolver.init(allocator),
            .quant = QuantEngine.init(allocator),
            .mbqi = MbqiEngine.init(allocator),
            .arrays = ArraySolver.init(allocator),
            .datatypes = DatatypeSolver.init(allocator),
            .strings = str_inst,
        };
    }

    pub fn initWithProofLog(allocator: Allocator) Allocator.Error!SmtSolver {
        var s = try SmtSolver.init(allocator);
        s.enableProofLog();
        return s;
    }

    pub fn enableProofLog(self: *SmtSolver) void {
        self.enable_proof_log = true;
        self.sat.enable_proof_log = true;
    }

    pub fn deinit(self: *SmtSolver) void {
        self.clearOptimizationModel();
        if (self.last_lia_model) |*m| m.deinit();
        if (self.last_bv_prop_model) |wm| {
            if (wm.len > 0) self.allocator.free(wm);
        }
        for (self.lia_atoms.items) |a| self.allocator.free(a.terms);
        self.lia_atoms.deinit(self.allocator);
        self.euf_atoms.deinit(self.allocator);
        self.var_to_euf_atom.deinit(self.allocator);
        self.var_to_lia_atom.deinit(self.allocator);
        self.lia_trail.deinit(self.allocator);
        if (self.inc_lia_tab) |*tab| tab.deinit();
        if (self.inc_exact_lia) |*rs| rs.deinit();
        self.inc_exact_lia_l0_lits.deinit(self.allocator);
        self.lia_atom_slacks.deinit(self.allocator);
        self.last_unsat_assumptions.deinit(self.allocator);
        self.shared_int_terms.deinit(self.allocator);
        self.euf_to_lia_var.deinit(self.allocator);
        self.interface_eq_map.deinit(self.allocator);
        self.interface_linked.deinit(self.allocator);
        self.shared_bv_terms.deinit(self.allocator);
        self.euf_to_bv_idx.deinit(self.allocator);
        self.bv_eq_linked.deinit(self.allocator);
        self.euf_to_bv_simp.deinit(self.allocator);
        self.bv_prop_atoms.deinit(self.allocator);
        self.shared_bv_prop_terms.deinit(self.allocator);
        self.euf_to_bv_prop_idx.deinit(self.allocator);
        self.bv_prop_eq_linked.deinit(self.allocator);
        self.bv_lia_bridges.deinit(self.allocator);
        self.bv2nat_cache.deinit(self.allocator);
        self.int2bv_cache.deinit(self.allocator);
        self.last_bv_prop_conflict_nodes.deinit(self.allocator);
        for (self.smt_steps.items) |*st| st.deinit(self.allocator);
        self.smt_steps.deinit(self.allocator);
        self.theory_conflict_buf.deinit(self.allocator);
        self.strings.deinit();
        self.datatypes.deinit();
        self.arrays.deinit();
        self.int_const_euf.deinit(self.allocator);
        self.euf_to_int_const.deinit(self.allocator);
        self.ite_int_defs.deinit(self.allocator);
        self.mbqi.deinit();
        self.quant.deinit();
        self.bv_prop.deinit();
        self.bv.deinit();
        self.euf.deinit();
        self.sat.deinit();
    }

    /// Resets both `self.sat` and all attached theory trails (`euf`, `lia_trail`) to decision level 0
    /// before adding permanent/scoped clauses after a prior `checkSat` model!
    pub fn backtrackToRoot(self: *SmtSolver) void {
        self.clearOptimizationModel();
        if (self.sat.currentLevel() > 0) {
            self.sat.backtrack(0);
        }
        self.backtrack(0);
    }

    pub fn push(self: *SmtSolver) Allocator.Error!void {
        self.backtrackToRoot();
        try self.bv_prop.push();
        errdefer self.bv_prop.pop();
        try self.sat.push();
    }

    pub fn pop(self: *SmtSolver) sat.Error!void {
        self.backtrackToRoot();
        if (self.last_bv_prop_model) |old_wm| {
            if (old_wm.len > 0) self.allocator.free(old_wm);
            self.last_bv_prop_model = null;
        }
        self.bv_prop_incomplete = false;
        defer self.bv_prop.pop();
        try self.sat.pop();
    }

    /// Invalidates only a retained optimization witness, not the live SAT trail.
    /// Public mutations and the next solve call this before using solver state.
    pub fn clearOptimizationModel(self: *SmtSolver) void {
        if (self.last_opt_sat_model) |values| {
            self.allocator.free(values);
            self.last_opt_sat_model = null;
            if (self.last_lia_model) |*m| {
                m.deinit();
                self.last_lia_model = null;
            }
            if (self.last_bv_prop_model) |wm| {
                self.allocator.free(wm);
                self.last_bv_prop_model = null;
            }
        }
        if (self.last_opt_euf_model) |reps| {
            self.allocator.free(reps);
            self.last_opt_euf_model = null;
        }
    }

    /// Rolls back temporary assertions while retaining the winning SAT/LIA/BV
    /// witness for model inspection. Nested optimizers can preserve an already
    /// retained witness. Preparation is OOM-safe and never alters the SAT trail.
    pub fn popPreservingModel(self: *SmtSolver) Error!void {
        const values = try self.allocator.dupe(u8, self.last_opt_sat_model orelse self.sat.assigns.items);
        errdefer self.allocator.free(values);
        const reps = try self.allocator.alloc(TermId, self.euf.termCount());
        errdefer self.allocator.free(reps);
        for (reps, 0..) |*rep, i| rep.* = self.getEufRep(@intCast(i));

        // Transfer the owned theory models across pop (which invalidates/frees
        // old retained models). No clone is needed for their independent data.
        var lia_model = self.last_lia_model;
        self.last_lia_model = null;
        errdefer if (lia_model) |*m| m.deinit();
        const word_model = self.last_bv_prop_model;
        self.last_bv_prop_model = null;
        errdefer if (word_model) |wm| self.allocator.free(wm);
        try self.pop();
        self.last_lia_model = lia_model;
        self.last_bv_prop_model = word_model;
        self.last_opt_sat_model = values;
        self.last_opt_euf_model = reps;
    }

    pub fn syncVarTables(self: *SmtSolver) Allocator.Error!void {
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
        for (self.quant.axioms.items) |ax| self.sat.freezeVar(sat.varOf(ax.guard_lit));
        for (self.mbqi.axioms.items) |ax| self.sat.freezeVar(sat.varOf(ax.guard_lit));
        for (self.bv_prop_atoms.items) |wa| self.sat.freezeVar(sat.varOf(wa.pos_lit));
    }

    // --- Boolean / Propositional API ---

    pub fn newBoolVar(self: *SmtSolver) Allocator.Error!sat.Lit {
        const v = try self.sat.newVar();
        try self.syncVarTables();
        return sat.posLit(v);
    }

    pub fn assertLit(self: *SmtSolver, l: sat.Lit) sat.Error!void {
        self.backtrackToRoot();
        try self.sat.addUnit(l);
        try self.syncVarTables();
    }

    pub fn assertClause(self: *SmtSolver, lits: []const sat.Lit) sat.Error!void {
        self.backtrackToRoot();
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
    pub fn ensureIntConstEufTerm(self: *SmtSolver, val: i128) Error!TermId {
        if (self.int_const_euf.get(val)) |existing| return existing;
        self.sat.backtrack(0);
        self.backtrack(0);
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const lv = try self.newIntVar();
        const eq_lit = try self.mkLiaEq(&.{.{ .var_id = lv, .coeff = 1 }}, val);
        try self.assertLit(eq_lit);
        const et = try self.mkEufConst(self.newFuncSymbol());
        try self.registerSharedIntTerm(et, lv);
        try self.int_const_euf.put(self.allocator, val, et);
        errdefer _ = self.int_const_euf.remove(val);
        try self.euf_to_int_const.put(self.allocator, et, val);
        try self.syncVarTables();
        return et;
    }

    pub fn getRepIntValue(self: *const SmtSolver, rep: TermId) i128 {
        for (self.shared_int_terms.items) |si| {
            if (self.euf.find(si.euf_term) == rep) {
                return self.getIntValue(si.lia_var);
            }
        }
        return 0;
    }

    pub fn getRepBvValue(self: *const SmtSolver, sat_solver: *const SatSolver, rep: TermId) u64 {
        for (self.shared_bv_terms.items) |sb| {
            if (self.euf.find(sb.euf_term) == rep) {
                return self.bv.evalModel(sat_solver, sb.bv_val);
            }
        }
        for (self.shared_bv_prop_terms.items) |sbp| {
            if (self.euf.find(sbp.euf_term) == rep) {
                return @truncate(self.bv_prop.evalNodeZeroAlloc(self.last_bv_prop_model orelse &.{}, sbp.node));
            }
        }
        return 0;
    }

    pub fn registerSharedIntTerm(self: *SmtSolver, euf_term: TermId, lia_var: u32) Allocator.Error!void {
        if (self.euf_to_lia_var.contains(euf_term)) return;
        try self.euf_to_lia_var.put(self.allocator, euf_term, lia_var);
        errdefer _ = self.euf_to_lia_var.remove(euf_term);
        try self.shared_int_terms.append(self.allocator, .{ .euf_term = euf_term, .lia_var = lia_var });
    }

    /// Creates a boolean literal representing `sum(terms) <= rhs`.
    pub fn mkLiaLe(self: *SmtSolver, terms: []const lia_mod.Term, rhs: i128) sat.Error!sat.Lit {
        for (self.lia_atoms.items) |at| {
            if (at.rhs == rhs and at.terms.len == terms.len) {
                var same = true;
                for (at.terms, terms) |ta, tb| {
                    if (ta.var_id != tb.var_id or ta.coeff != tb.coeff) {
                        same = false;
                        break;
                    }
                }
                if (same) return sat.posLit(at.sat_var);
            }
        }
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

    pub const IteIntDef = struct {
        cond: sat.Lit,
        val_true: i128,
        val_false: i128,
    };

    pub fn registerIteIntDef(self: *SmtSolver, var_id: u32, cond: sat.Lit, val_true: i128, val_false: i128) Allocator.Error!void {
        if (self.sat.scope_lits.items.len > 0) return;
        try self.ite_int_defs.put(self.allocator, var_id, .{
            .cond = cond,
            .val_true = val_true,
            .val_false = val_false,
        });
    }

    pub fn registerSharedBvTerm(self: *SmtSolver, euf_term: TermId, bv_val: BvVal) Allocator.Error!void {
        if (self.euf_to_bv_idx.contains(euf_term)) return;
        const idx: u32 = @intCast(self.shared_bv_terms.items.len);
        try self.euf_to_bv_idx.put(self.allocator, euf_term, idx);
        errdefer _ = self.euf_to_bv_idx.remove(euf_term);
        try self.shared_bv_terms.append(self.allocator, .{ .euf_term = euf_term, .bv_val = bv_val });
    }

    /// Interns a `BvVal` into a canonical shared EUF `TermId` so structurally identical
    /// bit-vector expressions (`p + 4`, `#x00`) share the exact same `TermId` in `QF_ABV`!
    pub fn internSharedBvTerm(self: *SmtSolver, bv_val: BvVal) Allocator.Error!TermId {
        for (self.shared_bv_terms.items) |sb| {
            if (BvVal.eqlBits(sb.bv_val, bv_val)) return sb.euf_term;
        }
        const et = try self.mkEufConst(self.newFuncSymbol());
        try self.registerSharedBvTerm(et, bv_val);
        return et;
    }

    pub fn getSharedBvVal(self: *const SmtSolver, euf_term: TermId) ?BvVal {
        const idx = self.euf_to_bv_idx.get(euf_term) orelse return null;
        return self.shared_bv_terms.items[idx].bv_val;
    }

    pub fn findSharedBvTermByVal(self: *const SmtSolver, bv_val: BvVal) ?TermId {
        for (self.shared_bv_terms.items) |sb| {
            if (BvVal.eqlBits(sb.bv_val, bv_val)) return sb.euf_term;
        }
        return null;
    }

    pub fn linkSharedBvEq(self: *SmtSolver, ta: TermId, tb: TermId, eq_bv: sat.Lit) sat.Error!void {
        if (ta == tb) return;
        const key = pairKey(ta, tb);
        if (self.bv_eq_linked.contains(key)) return;
        self.backtrackToRoot();
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;
        const eq_euf = try self.mkEufEq(ta, tb);
        try self.sat.addBinary(sat.neg(eq_euf), eq_bv);
        try self.sat.addBinary(eq_euf, sat.neg(eq_bv));
        try self.bv_eq_linked.put(self.allocator, key, {});
        try self.syncVarTables();
    }

    pub fn linkSharedBvPropEq(self: *SmtSolver, ta: TermId, tb: TermId, eq_bv_lit: sat.Lit) sat.Error!void {
        if (ta == tb) return;
        const key = pairKey(ta, tb);
        if (self.bv_prop_eq_linked.contains(key)) return;
        self.backtrackToRoot();
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;
        const eq_euf = try self.mkEufEq(ta, tb);
        try self.sat.addBinary(sat.neg(eq_euf), eq_bv_lit);
        try self.sat.addBinary(eq_euf, sat.neg(eq_bv_lit));
        try self.bv_prop_eq_linked.put(self.allocator, key, {});
        try self.syncVarTables();
    }

    fn mapBvPropErr(err: bv_prop_mod.BvPropError) Error {
        return switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => error.InvalidConstraint,
        };
    }

    pub fn registerSharedBvPropTerm(self: *SmtSolver, euf_term: TermId, width: u8, node: BvPropNodeId) Allocator.Error!void {
        if (self.euf_to_bv_prop_idx.contains(euf_term)) return;
        const idx: u32 = @intCast(self.shared_bv_prop_terms.items.len);
        try self.euf_to_bv_prop_idx.put(self.allocator, euf_term, idx);
        errdefer _ = self.euf_to_bv_prop_idx.remove(euf_term);
        try self.shared_bv_prop_terms.append(self.allocator, .{ .euf_term = euf_term, .width = width, .node = node });
    }

    pub fn internSharedBvPropTerm(self: *SmtSolver, width: u8, node: BvPropNodeId) Allocator.Error!TermId {
        for (self.shared_bv_prop_terms.items) |sb| {
            if (sb.width == width and sb.node == node) return sb.euf_term;
        }
        const et = try self.mkEufConst(self.newFuncSymbol());
        try self.registerSharedBvPropTerm(et, width, node);
        return et;
    }

    pub fn getSharedBvPropNode(self: *const SmtSolver, euf_term: TermId) ?SharedBvPropTerm {
        const idx = self.euf_to_bv_prop_idx.get(euf_term) orelse return null;
        return self.shared_bv_prop_terms.items[idx];
    }

    pub fn findSharedBvPropTermByNode(self: *const SmtSolver, width: u8, node: BvPropNodeId) ?TermId {
        for (self.shared_bv_prop_terms.items) |sb| {
            if (sb.width == width and sb.node == node) return sb.euf_term;
        }
        return null;
    }

    /// Returns `true` if EUF directly asserts `a != b` OR congruence closure entails `a != b`
    /// via an active disequality `f(..., a, ...) != f(..., b, ...)` where all other arguments match!
    pub fn eufEntailsDiseq(self: *const SmtSolver, a: TermId, b: TermId) bool {
        if (self.euf.hasActiveDiseqBetween(a, b)) return true;
        if (self.euf.diseqs.items.len == 0) return false;
        const ra = self.euf.find(a);
        const rb = self.euf.find(b);
        if (ra == rb) return false;
        const uses_a = self.euf.use_lists.items[ra].items;
        const uses_b = self.euf.use_lists.items[rb].items;
        if (uses_a.len == 0 or uses_b.len == 0) return false;
        for (uses_a) |ua| {
            const na = self.euf.nodes.items[ua];
            const args_a = self.euf.arg_pool.items[na.args_offset .. na.args_offset + na.args_len];
            for (uses_b) |ub| {
                const nb = self.euf.nodes.items[ub];
                if (na.func_id != nb.func_id or na.args_len != nb.args_len) continue;
                if (!self.euf.hasActiveDiseqBetween(ua, ub)) continue;
                const args_b = self.euf.arg_pool.items[nb.args_offset .. nb.args_offset + nb.args_len];
                var all_compat = true;
                for (args_a, args_b) |aa, ab| {
                    const raa = self.euf.find(aa);
                    const rab = self.euf.find(ab);
                    if (raa != rab and !((raa == ra and rab == rb) or (raa == rb and rab == ra))) {
                        all_compat = false;
                        break;
                    }
                }
                if (all_compat) return true;
            }
        }
        return false;
    }

    /// Maps a 1-bit `BvPropSolver` predicate node to a deduplicated CDCL SAT literal.
    pub fn mkBvPropPred(self: *SmtSolver, pred_node: BvPropNodeId) Error!sat.Lit {
        if (self.bv_prop.widthOf(pred_node) != 1) return error.InvalidConstraint;
        if (self.bv_prop.nodes.items[pred_node].op == .const_) {
            const imm = self.bv_prop.nodes.items[pred_node].imm & 1;
            const b = try self.newBoolVar();
            try self.assertLit(if (imm == 1) b else sat.neg(b));
            return b;
        }
        for (self.bv_prop_atoms.items) |existing| {
            if (existing.prop_node == pred_node) return existing.pos_lit;
            if (existing.neg_prop_node == pred_node) return sat.neg(existing.pos_lit);
        }
        const neg_node = self.bv_prop.bvNot(pred_node) catch |err| return mapBvPropErr(err);
        const lit = try self.newBoolVar();
        try self.bv_prop_atoms.append(self.allocator, .{
            .pos_lit = lit,
            .prop_node = pred_node,
            .neg_prop_node = neg_node,
        });
        return lit;
    }

    /// Directly asserts a 1-bit `BvPropSolver` predicate in the current incremental `push`/`pop` scope.
    pub fn assertBvPropTrue(self: *SmtSolver, pred_node: BvPropNodeId) Error!void {
        const lit = try self.mkBvPropPred(pred_node);
        try self.assertLit(lit);
    }

    pub fn assertBvPropFalse(self: *SmtSolver, pred_node: BvPropNodeId) Error!void {
        const lit = try self.mkBvPropPred(pred_node);
        try self.assertLit(sat.neg(lit));
    }

    /// Evaluates a `BvPropSolver` node in the latest `SAT` model.
    pub fn evalBvPropModel(self: *const SmtSolver, node_id: BvPropNodeId) Allocator.Error!u128 {
        if (self.last_bv_prop_model) |wm| {
            return self.bv_prop.evalNodeWithVarAssignment(self.allocator, wm, node_id);
        }
        return self.bv_prop.evalNodeWithVarAssignment(self.allocator, &.{}, node_id);
    }

    /// Runs incremental `BvPropSolver` fixpoint propagation over all currently asserted scopes/units
    /// and returns the tightened reduced-product `BvAbsVal` of `node_id` (or `bottom` on root UNSAT).
    pub fn queryBvPropAbsVal(self: *SmtSolver, node_id: BvPropNodeId) Error!BvAbsVal {
        self.backtrackToRoot();
        if (self.sat.unsat_at_root) {
            return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
        }
        defer self.backtrackToRoot();
        if ((try self.sat.propagate()) != null) {
            self.sat.unsat_at_root = true;
            return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
        }
        if (self.sat.scope_lits.items.len > 0) {
            try self.sat.trail_lim.append(self.allocator, @intCast(self.sat.trail.items.len));
            for (self.sat.scope_lits.items) |act_lit| {
                const av = self.sat.litVal(act_lit);
                if (av == .false_) return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
                if (av == .unassigned) {
                    try self.sat.enqueue(act_lit, sat.invalid_clause);
                }
            }
            if ((try self.sat.propagate()) != null) {
                return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
            }
        }
        try self.bv_prop.push();
        defer self.bv_prop.pop();
        for (self.bv_prop_atoms.items) |wa| {
            const lv = self.sat.litVal(wa.pos_lit);
            if (lv == .true_) {
                self.bv_prop.assertTrue(wa.prop_node) catch |err| return mapBvPropErr(err);
            } else if (lv == .false_) {
                self.bv_prop.assertTrue(wa.neg_prop_node) catch |err| return mapBvPropErr(err);
            }
        }
        // Also propagate active unit LIA bounds across any `bv2nat` / `(_ int2bv w)` bridges!
        if (self.bv_lia_bridges.items.len > 0) {
            for (self.bv_lia_bridges.items) |br| {
                var lo_b: i128 = 0;
                var hi_b: i128 = if (br.width <= 126) (@as(i128, 1) << @intCast(br.width)) - 1 else std.math.maxInt(i128);
                for (self.lia_atoms.items) |at| {
                    if (at.terms.len != 1 or at.terms[0].var_id != br.lia_var) continue;
                    const av = self.sat.litVal(sat.posLit(at.sat_var));
                    if (av == .unassigned) continue;
                    const neg = (av == .false_);
                    const c_eff: i128 = if (!neg) at.terms[0].coeff else (expr.checkedSub(0, at.terms[0].coeff) orelse continue);
                    const rhs_eff: i128 = if (!neg)
                        at.rhs
                    else
                        (expr.checkedSub(expr.checkedSub(0, at.rhs) orelse continue, 1) orelse continue);
                    if (c_eff > 0) {
                        if (expr.floorDiv(rhs_eff, c_eff)) |ub| hi_b = @min(hi_b, ub);
                    } else if (c_eff < 0) {
                        const abs_c = expr.checkedSub(0, c_eff) orelse continue;
                        if (expr.floorDiv(rhs_eff, abs_c)) |neg_lb| {
                            if (expr.checkedSub(0, neg_lb)) |lb| lo_b = @max(lo_b, lb);
                        }
                    }
                }
                if (br.src_lia_var) |src_v| {
                    if (br.width <= 126) {
                        var src_lo: ?i128 = null;
                        var src_hi: ?i128 = null;
                        for (self.lia_atoms.items) |at| {
                            if (at.terms.len != 1 or at.terms[0].var_id != src_v) continue;
                            const av = self.sat.litVal(sat.posLit(at.sat_var));
                            if (av == .unassigned) continue;
                            const neg = (av == .false_);
                            const c_eff: i128 = if (!neg) at.terms[0].coeff else (expr.checkedSub(0, at.terms[0].coeff) orelse continue);
                            const rhs_eff: i128 = if (!neg)
                                at.rhs
                            else
                                (expr.checkedSub(expr.checkedSub(0, at.rhs) orelse continue, 1) orelse continue);
                            if (c_eff > 0) {
                                if (expr.floorDiv(rhs_eff, c_eff)) |ub| src_hi = if (src_hi) |cur| @min(cur, ub) else ub;
                            } else if (c_eff < 0) {
                                const abs_c = expr.checkedSub(0, c_eff) orelse continue;
                                if (expr.floorDiv(rhs_eff, abs_c)) |neg_lb| {
                                    if (expr.checkedSub(0, neg_lb)) |lb| src_lo = if (src_lo) |cur| @max(cur, lb) else lb;
                                }
                            }
                        }
                        if (src_lo != null and src_hi != null) {
                            const sl = src_lo.?;
                            const sh = src_hi.?;
                            if (sl > sh) return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
                            const modulus: i128 = @as(i128, 1) << @intCast(br.width);
                            const q_lo = expr.floorDiv(sl, modulus) orelse 0;
                            const q_hi = expr.floorDiv(sh, modulus) orelse 1;
                            if (q_lo == q_hi) {
                                const rem_lo = expr.floorMod(sl, modulus) orelse 0;
                                const rem_hi = expr.floorMod(sh, modulus) orelse (modulus - 1);
                                lo_b = @max(lo_b, rem_lo);
                                hi_b = @min(hi_b, rem_hi);
                            }
                        }
                    }
                }
                if (lo_b > hi_b) return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
                const nat_dom = BvAbsVal.fromNatBounds(br.width, lo_b, hi_b);
                if (!(self.bv_prop.assumeAbsVal(br.bv_node, nat_dom) catch |err| return mapBvPropErr(err))) {
                    return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
                }
            }
        }
        if (!(self.bv_prop.propagateFixpoint(24) catch |err| return mapBvPropErr(err))) {
            return BvAbsVal.bottom(self.bv_prop.widthOf(node_id));
        }
        return self.bv_prop.getAbsVal(node_id);
    }

    /// Word-level `bv2nat` (`1..127`-bit): bridges `bv_node` in `BvPropSolver` to an exact `LiaSolver`
    /// variable `r_var` (`0 <= r_var < 2^width`) without bit-blasting!
    pub fn mkBvProp2Nat(self: *SmtSolver, bv_node: BvPropNodeId) Error!u32 {
        const w = self.bv_prop.widthOf(bv_node);
        if (w == 0 or w > 127) return error.InvalidConstraint;
        if (self.bv2nat_cache.get(bv_node)) |existing| return existing;

        self.backtrackToRoot();
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        if (self.bv_prop.nodes.items[bv_node].op == .const_) {
            const raw = self.bv_prop.nodes.items[bv_node].imm & bv_prop_mod.widthMask128(w);
            if (raw > @as(u128, @intCast(std.math.maxInt(i128)))) return error.Overflow;
            const cval: i128 = @intCast(raw);
            try self.bv2nat_cache.ensureUnusedCapacity(self.allocator, 1);
            const lv = try self.newIntVar();
            const eq_lit = try self.mkLiaEq(&.{.{ .var_id = lv, .coeff = 1 }}, cval);
            try self.assertLit(eq_lit);
            self.bv2nat_cache.putAssumeCapacity(bv_node, lv);
            return lv;
        }

        try self.bv_lia_bridges.ensureUnusedCapacity(self.allocator, 1);
        try self.bv2nat_cache.ensureUnusedCapacity(self.allocator, 1);
        try self.int2bv_cache.ensureUnusedCapacity(self.allocator, 1);

        const r_var = try self.newIntVar();
        const ge0 = try self.mkLiaGe(&.{.{ .var_id = r_var, .coeff = 1 }}, 0);
        try self.assertLit(ge0);
        if (w <= 126) {
            const max_u: i128 = (@as(i128, 1) << @intCast(w)) - 1;
            const le_max = try self.mkLiaLe(&.{.{ .var_id = r_var, .coeff = 1 }}, max_u);
            try self.assertLit(le_max);
        }

        self.bv_lia_bridges.appendAssumeCapacity(.{ .bv_node = bv_node, .width = w, .lia_var = r_var });
        self.bv2nat_cache.putAssumeCapacity(bv_node, r_var);
        if (w <= 126) {
            const key: u64 = (@as(u64, r_var) << 8) | w;
            if (!self.int2bv_cache.contains(key)) {
                self.int2bv_cache.putAssumeCapacity(key, bv_node);
            }
        }
        return r_var;
    }

    /// Word-level `(_ int2bv width)` (`1..126`-bit): bridges an integer `lia_var` in `LiaSolver`
    /// (`lia_var == 2^width * q_var + r_var`, `0 <= r_var < 2^width`) to a `BvPropSolver` node without bit-blasting!
    pub fn mkInt2BvProp(self: *SmtSolver, width: u8, lia_var: u32) Error!BvPropNodeId {
        if (width == 0 or width > 126) return error.InvalidConstraint;
        const key: u64 = (@as(u64, lia_var) << 8) | width;
        if (self.int2bv_cache.get(key)) |existing| return existing;

        self.backtrackToRoot();
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        try self.bv_lia_bridges.ensureUnusedCapacity(self.allocator, 1);
        try self.bv2nat_cache.ensureUnusedCapacity(self.allocator, 1);
        try self.int2bv_cache.ensureUnusedCapacity(self.allocator, 2);

        const bv_node = self.bv_prop.bvVar(width) catch |err| return mapBvPropErr(err);
        const r_var = try self.newIntVar();
        const q_var = try self.newIntVar();
        const modulus: i128 = @as(i128, 1) << @intCast(width);

        const ge0 = try self.mkLiaGe(&.{.{ .var_id = r_var, .coeff = 1 }}, 0);
        try self.assertLit(ge0);
        const le_max = try self.mkLiaLe(&.{.{ .var_id = r_var, .coeff = 1 }}, modulus - 1);
        try self.assertLit(le_max);
        const mod_eq = try self.mkLiaEq(&.{
            .{ .var_id = lia_var, .coeff = 1 },
            .{ .var_id = q_var, .coeff = -modulus },
            .{ .var_id = r_var, .coeff = -1 },
        }, 0);
        try self.assertLit(mod_eq);

        self.bv_lia_bridges.appendAssumeCapacity(.{ .bv_node = bv_node, .width = width, .lia_var = r_var, .src_lia_var = lia_var });
        self.int2bv_cache.putAssumeCapacity(key, bv_node);
        const r_key: u64 = (@as(u64, r_var) << 8) | width;
        if (!self.int2bv_cache.contains(r_key)) {
            self.int2bv_cache.putAssumeCapacity(r_key, bv_node);
        }
        self.bv2nat_cache.putAssumeCapacity(bv_node, r_var);
        return bv_node;
    }

    pub fn mkConstArray(self: *SmtSolver, sort_id: ArraySortId, default_val: TermId) Error!TermId {
        const info = self.arrays.sortInfo(sort_id);
        const term = try self.mkEufApp(info.const_arr_func_id, &.{default_val});
        try self.arrays.recordConstArray(.{
            .term = term,
            .default_val = default_val,
            .sort_id = sort_id,
        });
        return term;
    }

    pub fn mkMapArray(
        self: *SmtSolver,
        op: MapArrayOp,
        arity: u8,
        arg0: TermId,
        arg0_sort: ArraySortId,
        arg1: TermId,
        arg1_sort: ArraySortId,
        res_sort: ArraySortId,
    ) Error!TermId {
        const sym = self.newFuncSymbol();
        const term = if (arity == 1)
            try self.mkEufApp(sym, &.{arg0})
        else
            try self.mkEufApp(sym, &.{ arg0, arg1 });
        try self.arrays.recordMapArray(.{
            .term = term,
            .op = op,
            .arity = arity,
            .arg0 = arg0,
            .arg0_sort = arg0_sort,
            .arg1 = arg1,
            .arg1_sort = arg1_sort,
            .res_sort = res_sort,
        });
        return term;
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

    pub fn registerSharedBvSimp(self: *SmtSolver, term: TermId, sid: bv_simp_mod.BvExprId) Allocator.Error!void {
        if (!self.euf_to_bv_simp.contains(term)) {
            try self.euf_to_bv_simp.put(self.allocator, term, sid);
        }
    }

    fn checkSharedBvSimpRel(self: *SmtSolver, ta: TermId, tb: TermId) bv_simp_mod.BvSimplifier.AddrRel {
        if (!self.enable_abv_memory) return .unknown;
        const simp = self.bv_simp_ref orelse return .unknown;
        const sa = self.euf_to_bv_simp.get(ta) orelse return .unknown;
        const sb = self.euf_to_bv_simp.get(tb) orelse return .unknown;
        return simp.checkAddressRelation(sa, sb) catch .unknown;
    }

    /// Checks whether two array indices are algebraically identical (`(base + 16) + 48 == base + 64`)!
    fn areSyntacticallyIdenticalArrayIndices(self: *SmtSolver, spec: ArraySortSpec, idx_a: TermId, idx_b: TermId) bool {
        if (idx_a == idx_b) return true;
        if (spec.idx_kind == .bv or spec.idx_kind == .bv_prop) {
            if (self.checkSharedBvSimpRel(idx_a, idx_b) == .equal) return true;
        }
        switch (spec.idx_kind) {
            .bv => {
                const ba = self.getSharedBvVal(idx_a) orelse return false;
                const bb = self.getSharedBvVal(idx_b) orelse return false;
                const ra = abv_memory.regionFromBvVal(&self.bv, ba, 1);
                const rb = abv_memory.regionFromBvVal(&self.bv, bb, 1);
                return abv_memory.areScalarAddressesIdentical(&ra, &rb);
            },
            .bv_prop => {
                const pa = self.getSharedBvPropNode(idx_a) orelse return false;
                const pb = self.getSharedBvPropNode(idx_b) orelse return false;
                const ra = abv_memory.regionFromBvProp(&self.bv_prop, pa.node, 1);
                const rb = abv_memory.regionFromBvProp(&self.bv_prop, pb.node, 1);
                return abv_memory.areScalarAddressesIdentical(&ra, &rb);
            },
            .int => {
                const ca = self.euf_to_int_const.get(idx_a) orelse return false;
                const cb = self.euf_to_int_const.get(idx_b) orelse return false;
                return ca == cb;
            },
            .uf => return false,
        }
    }

    /// Root-valid distinctness check powered by `AbvMemorySolver` (`AffinePoly16` modular difference,
    /// 2-adic `ModResidue` stride/bank congruence, `BvBuilder` `SymEntry` DAG, & root `BvProp` domains).
    fn areSyntacticallyDistinctArrayIndices(self: *SmtSolver, spec: ArraySortSpec, idx_a: TermId, idx_b: TermId) bool {
        if (idx_a == idx_b) return false;
        if (!self.enable_abv_memory) {
            return switch (spec.idx_kind) {
                .int => blk: {
                    const ca = self.euf_to_int_const.get(idx_a) orelse break :blk false;
                    const cb = self.euf_to_int_const.get(idx_b) orelse break :blk false;
                    break :blk ca != cb;
                },
                else => false,
            };
        }
        switch (spec.idx_kind) {
            .bv => {
                const ba = self.getSharedBvVal(idx_a) orelse return false;
                const bb = self.getSharedBvVal(idx_b) orelse return false;
                if (ba.width != bb.width) return false;
                const ra = abv_memory.regionFromBvVal(&self.bv, ba, 1);
                const rb = abv_memory.regionFromBvVal(&self.bv, bb, 1);
                return abv_memory.areRegionsDisjoint(null, &ra, &rb);
            },
            .bv_prop => {
                const pa = self.getSharedBvPropNode(idx_a) orelse return false;
                const pb = self.getSharedBvPropNode(idx_b) orelse return false;
                if (pa.width != pb.width) return false;
                const use_doms = (self.bv_prop.scopeDepth() == 0);
                var ra = abv_memory.regionFromBvProp(&self.bv_prop, pa.node, 1);
                var rb = abv_memory.regionFromBvProp(&self.bv_prop, pb.node, 1);
                if (!use_doms) {
                    ra.abs_base = BvAbsVal.top(pa.width);
                    rb.abs_base = BvAbsVal.top(pb.width);
                    ra.res_base = word_bv_opt.ModResidue.top(pa.width);
                    rb.res_base = word_bv_opt.ModResidue.top(pb.width);
                }
                if (abv_memory.areRegionsDisjoint(if (use_doms) &self.bv_prop else null, &ra, &rb)) return true;
                const eq_n = self.bv_prop.bvEq(pa.node, pb.node) catch return false;
                return self.bv_prop.nodes.items[eq_n].op == .const_ and (self.bv_prop.nodes.items[eq_n].imm & 1) == 0;
            },
            .int => {
                const ca = self.euf_to_int_const.get(idx_a) orelse return false;
                const cb = self.euf_to_int_const.get(idx_b) orelse return false;
                return ca != cb;
            },
            .uf => return false,
        }
    }

    fn findStoreInEufClass(self: *SmtSolver, sort_id: ArraySortId, arr_term: TermId) ?arrays_mod.StoreRecord {
        if (self.arrays.store_by_term.get(arr_term)) |st| {
            if (st.sort_id == sort_id) return st;
        }
        const rep = self.euf.find(arr_term);
        for (self.arrays.stores.items) |st| {
            if (st.sort_id == sort_id and self.euf.find(st.term) == rep) return st;
        }
        return null;
    }

    fn ensureArrayElemShared(self: *SmtSolver, elem_kind: arrays_mod.ArrayElemKind, elem_param: u32, term: TermId) Error!void {
        switch (elem_kind) {
            .uf => {},
            .int => {
                if (!self.euf_to_lia_var.contains(term)) {
                    const lv = try self.newIntVar();
                    try self.registerSharedIntTerm(term, lv);
                }
            },
            .bv => {
                if (!self.euf_to_bv_idx.contains(term)) {
                    const bv_v = try self.bv.bvFresh(@intCast(elem_param));
                    try self.registerSharedBvTerm(term, bv_v);
                }
            },
            .bv_prop => {
                if (!self.euf_to_bv_prop_idx.contains(term)) {
                    const w: u8 = @intCast(elem_param);
                    const pn = self.bv_prop.bvVar(w) catch |err| return mapBvPropErr(err);
                    try self.registerSharedBvPropTerm(term, w, pn);
                }
            },
        }
    }

    pub fn applyMapOpToElems(
        self: *SmtSolver,
        op: MapArrayOp,
        arity: u8,
        res_spec: ArraySortSpec,
        e0: TermId,
        e1: TermId,
    ) Error!TermId {
        switch (op) {
            .uf_func => |fid| {
                const t = if (arity == 1)
                    try self.mkEufApp(fid, &.{e0})
                else
                    try self.mkEufApp(fid, &.{ e0, e1 });
                try self.ensureArrayElemShared(res_spec.elem_kind, res_spec.elem_param, t);
                return t;
            },
            .int_add, .int_sub, .int_neg => {
                if (self.euf_to_int_const.get(e0)) |c0| {
                    if (op == .int_neg) {
                        const neg_c = expr.checkedSub(0, c0) orelse return error.Overflow;
                        return self.ensureIntConstEufTerm(neg_c);
                    }
                    if (self.euf_to_int_const.get(e1)) |c1| {
                        const v = if (op == .int_add) expr.checkedAdd(c0, c1) else expr.checkedSub(c0, c1);
                        return self.ensureIntConstEufTerm(v orelse return error.Overflow);
                    }
                }
                try self.ensureArrayElemShared(.int, 0, e0);
                if (arity >= 2) try self.ensureArrayElemShared(.int, 0, e1);
                const lv0 = self.euf_to_lia_var.get(e0).?;
                const res_euf = try self.mkEufConst(self.newFuncSymbol());
                const res_lv = try self.newIntVar();
                try self.registerSharedIntTerm(res_euf, res_lv);

                self.backtrackToRoot();
                const saved_scopes = self.sat.scope_lits.items.len;
                self.sat.scope_lits.items.len = 0;
                defer self.sat.scope_lits.items.len = saved_scopes;

                if (op == .int_neg) {
                    const eq_l = try self.mkLiaEq(&.{
                        .{ .var_id = res_lv, .coeff = 1 },
                        .{ .var_id = lv0, .coeff = 1 },
                    }, 0);
                    try self.sat.addUnit(eq_l);
                } else {
                    const lv1 = self.euf_to_lia_var.get(e1).?;
                    if (lv0 == lv1) {
                        const eq_l = if (op == .int_add)
                            try self.mkLiaEq(&.{
                                .{ .var_id = res_lv, .coeff = 1 },
                                .{ .var_id = lv0, .coeff = -2 },
                            }, 0)
                        else
                            try self.mkLiaEq(&.{.{ .var_id = res_lv, .coeff = 1 }}, 0);
                        try self.sat.addUnit(eq_l);
                    } else {
                        const eq_l = try self.mkLiaEq(&.{
                            .{ .var_id = res_lv, .coeff = 1 },
                            .{ .var_id = lv0, .coeff = -1 },
                            .{ .var_id = lv1, .coeff = if (op == .int_add) @as(i128, -1) else @as(i128, 1) },
                        }, 0);
                        try self.sat.addUnit(eq_l);
                    }
                }
                try self.syncVarTables();
                return res_euf;
            },
            .bv_not, .bv_neg, .bv_and, .bv_or, .bv_xor, .bv_add, .bv_sub, .bv_mul => {
                if (res_spec.elem_kind == .bv_prop) {
                    const p0 = self.getSharedBvPropNode(e0).?;
                    const out_node = switch (op) {
                        .bv_not => self.bv_prop.bvNot(p0.node),
                        .bv_neg => self.bv_prop.bvNeg(p0.node),
                        .bv_and => self.bv_prop.bvAnd(p0.node, self.getSharedBvPropNode(e1).?.node),
                        .bv_or => self.bv_prop.bvOr(p0.node, self.getSharedBvPropNode(e1).?.node),
                        .bv_xor => self.bv_prop.bvXor(p0.node, self.getSharedBvPropNode(e1).?.node),
                        .bv_add => self.bv_prop.bvAdd(p0.node, self.getSharedBvPropNode(e1).?.node),
                        .bv_sub => self.bv_prop.bvSub(p0.node, self.getSharedBvPropNode(e1).?.node),
                        .bv_mul => self.bv_prop.bvMul(p0.node, self.getSharedBvPropNode(e1).?.node),
                        else => unreachable,
                    } catch |err| return mapBvPropErr(err);
                    return self.internSharedBvPropTerm(p0.width, out_node);
                }
                const b0 = self.getSharedBvVal(e0).?;
                const out_bv = switch (op) {
                    .bv_not => self.bv.bvNot(b0),
                    .bv_neg => try self.bv.bvNeg(b0),
                    .bv_and => try self.bv.bvAnd(b0, self.getSharedBvVal(e1).?),
                    .bv_or => try self.bv.bvOr(b0, self.getSharedBvVal(e1).?),
                    .bv_xor => try self.bv.bvXor(b0, self.getSharedBvVal(e1).?),
                    .bv_add => try self.bv.bvAdd(b0, self.getSharedBvVal(e1).?),
                    .bv_sub => try self.bv.bvSub(b0, self.getSharedBvVal(e1).?),
                    .bv_mul => try self.bv.bvMul(b0, self.getSharedBvVal(e1).?),
                    else => unreachable,
                };
                return self.internSharedBvTerm(out_bv);
            },
        }
    }

    pub fn mkSelect(self: *SmtSolver, sort_id: ArraySortId, arr: TermId, idx: TermId) Error!TermId {
        const info = self.arrays.sortInfo(sort_id);

        // Word-level store-chain RoW1 / RoW2, constant-array, & map-array forwarding (`v1.5` up to 4096 hops)!
        var cur_arr = arr;
        var hops: usize = 0;
        while (hops < 4096) : (hops += 1) {
            if (self.arrays.store_by_term.get(cur_arr)) |st| {
                if (self.areSyntacticallyIdenticalArrayIndices(info.spec, st.idx, idx)) {
                    try self.ensureArrayElemShared(info.spec.elem_kind, info.spec.elem_param, st.val);
                    return st.val;
                }
                if (self.areSyntacticallyDistinctArrayIndices(info.spec, st.idx, idx)) {
                    cur_arr = st.base;
                    continue;
                }
            }
            break;
        }
        if (self.arrays.const_by_term.get(cur_arr)) |def_val| {
            try self.ensureArrayElemShared(info.spec.elem_kind, info.spec.elem_param, def_val);
            return def_val;
        }
        if (self.arrays.map_by_term.get(cur_arr)) |mp| {
            const s0 = try self.mkSelect(mp.arg0_sort, mp.arg0, idx);
            const s1 = if (mp.arity >= 2) try self.mkSelect(mp.arg1_sort, mp.arg1, idx) else 0;
            return self.applyMapOpToElems(mp.op, mp.arity, info.spec, s0, s1);
        }

        const term = try self.mkEufApp(info.select_func_id, &.{ cur_arr, idx });
        try self.arrays.recordSelect(.{
            .term = term,
            .arr = cur_arr,
            .idx = idx,
            .sort_id = sort_id,
        });
        try self.ensureArrayElemShared(info.spec.elem_kind, info.spec.elem_param, term);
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

    pub fn checkSatAssuming(self: *SmtSolver, assumptions: []const sat.Lit) Error!SolveResult {
        return self.checkSatWithAssumptions(assumptions);
    }

    pub fn getUnsatAssumptions(self: *const SmtSolver) []const sat.Lit {
        return self.last_unsat_assumptions.items;
    }

    pub fn checkSatWithAssumptions(self: *SmtSolver, assumptions: []const sat.Lit) Error!SolveResult {
        self.clearOptimizationModel();
        try self.syncVarTables();
        self.quant_rounds = 0;
        self.mbqi_incomplete = false;
        self.bv_prop_incomplete = false;
        self.last_unsat_assumptions.clearRetainingCapacity();
        self.last_bv_prop_conflict_nodes.clearRetainingCapacity();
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
        if (res == .unsat and assumptions.len > 0) {
            const raw_core = self.sat.unsatCore();
            if (raw_core.len > 0) {
                try self.last_unsat_assumptions.appendSlice(self.allocator, raw_core);
            } else {
                try self.last_unsat_assumptions.appendSlice(self.allocator, assumptions);
            }
        }
        if (res == .sat and (self.mbqi_incomplete or self.bv_prop_incomplete)) return .unknown;
        return res;
    }

    /// Zero-rebuild batch incremental guard checker (`v1.6.0` `lemma_solver_check_batch` engine):
    /// Pins active root + `push()` scopes ONCE onto `inc_lia_tab` and `bv_prop`, maintains a 4-slot
    /// integer vertex model ring (`~5 ns` O(1) SAT filtering!), and discharges `UNSAT` guards via
    /// single-bound `O(delta)` `SparseTableau` / `BvPropSolver` pushes without per-guard scope replay!
    pub fn tryBatchCheckPinnedGuards(
        self: *SmtSolver,
        base_clauses_len: usize,
        fast_eligible: []const bool,
        guard_conjuncts: []const []const sat.Lit,
        out_results: []SolveResult,
        resolved: []bool,
    ) Error!void {
        try self.syncVarTables();
        self.backtrackToRoot();
        if (self.sat.unsat_at_root) {
            @memset(out_results, .unsat);
            @memset(resolved, true);
            return;
        }

        if (!self.enable_inc_simplex or
            self.euf_atoms.items.len > 0 or
            self.arrays.sorts.items.len > 0 or self.datatypes.hasDatatypes() or
            self.strings.hasStrings() or self.quant.hasAxioms() or
            self.mbqi.hasAxioms() or self.bv_lia_bridges.items.len > 0 or
            self.ite_int_defs.count() > 0)
        {
            return;
        }

        // Propagate any pending level-0 unit gates (`mkAnd` / `mkLiaEq`) in SAT first, then sync onto `lia_trail`:
        if ((try self.sat.propagate()) != null) {
            self.sat.unsat_at_root = true;
            @memset(out_results, .unsat);
            @memset(resolved, true);
            return;
        }
        if (self.sat.theory_qhead < self.sat.trail.items.len) {
            const st0 = self.sat.theory_qhead;
            self.sat.theory_qhead = self.sat.trail.items.len;
            switch (try self.propagate(&self.sat, st0)) {
                .ok, .recheck => {},
                .conflict => {
                    self.sat.unsat_at_root = true;
                    @memset(out_results, .unsat);
                    @memset(resolved, true);
                    return;
                },
            }
        }

        defer {
            if (self.sat.currentLevel() > 0) self.sat.backtrack(0);
            self.sat.theory_qhead = self.sat.trail.items.len;
            self.backtrack(0);
        }

        if (self.sat.scope_lits.items.len > 0) {
            const scope_start = self.sat.trail.items.len;
            try self.sat.trail_lim.append(self.allocator, @intCast(scope_start));
            for (self.sat.scope_lits.items) |act_lit| {
                const av = self.sat.litVal(act_lit);
                if (av == .false_) {
                    @memset(out_results, .unsat);
                    @memset(resolved, true);
                    return;
                }
                if (av == .unassigned) try self.sat.enqueue(act_lit, sat.invalid_clause);
            }
            if ((try self.sat.propagate()) != null) {
                @memset(out_results, .unsat);
                @memset(resolved, true);
                return;
            }
            self.sat.theory_qhead = self.sat.trail.items.len;
            switch (try self.propagate(&self.sat, scope_start)) {
                .ok, .recheck => {},
                .conflict => {
                    @memset(out_results, .unsat);
                    @memset(resolved, true);
                    return;
                },
            }
        }

        // Verify every original asserted clause (`0 .. base_clauses_len`) is already satisfied at the pinned scope!
        const check_len = @min(base_clauses_len, self.sat.clauses.items.len);
        for (self.sat.clauses.items[0..check_len]) |ch| {
            if (ch.flags.deleted or ch.flags.learned) continue;
            const lits = self.sat.clause_lits.items[ch.offset .. ch.offset + ch.len];
            var any_true = false;
            for (lits) |cl| {
                if (self.sat.litVal(cl) == .true_) {
                    any_true = true;
                    break;
                }
            }
            if (!any_true) return;
        }

        // Fast Path A: Pure `QF_BV` Word-Level `BvPropSolver` conflict pruning when `lia_trail.len == 0`!
        if (self.lia_trail.items.len == 0 and self.bv_prop_atoms.items.len > 0) {
            try self.bv_prop.push();
            defer self.bv_prop.pop();
            for (self.bv_prop_atoms.items) |wa| {
                const lv = self.sat.litVal(wa.pos_lit);
                if (lv == .true_) {
                    self.bv_prop.assertTrue(wa.prop_node) catch return;
                } else if (lv == .false_) {
                    self.bv_prop.assertTrue(wa.neg_prop_node) catch return;
                }
            }
            const base_p = self.bv_prop.propagateFixpoint(12) catch return;
            if (!base_p) {
                @memset(out_results, .unsat);
                @memset(resolved, true);
                return;
            }
            for (guard_conjuncts, 0..) |conj, gi| {
                if (!fast_eligible[gi]) continue;
                var trivial_false = false;
                for (conj) |gl| if (self.sat.litVal(gl) == .false_) {
                    trivial_false = true;
                    break;
                };
                if (trivial_false) {
                    out_results[gi] = .unsat;
                    resolved[gi] = true;
                    continue;
                }
                // Map each conjunct literal to a `BvPropAtom` if available:
                var all_mapped = (conj.len > 0);
                try self.bv_prop.push();
                for (conj) |gl| {
                    var found_wa = false;
                    for (self.bv_prop_atoms.items) |wa| {
                        if (wa.pos_lit == gl) {
                            self.bv_prop.assertTrue(wa.prop_node) catch {
                                all_mapped = false;
                                break;
                            };
                            found_wa = true;
                            break;
                        } else if (sat.neg(wa.pos_lit) == gl) {
                            self.bv_prop.assertTrue(wa.neg_prop_node) catch {
                                all_mapped = false;
                                break;
                            };
                            found_wa = true;
                            break;
                        }
                    }
                    if (!found_wa) {
                        all_mapped = false;
                        break;
                    }
                }
                if (all_mapped) {
                    const pr = self.bv_prop.propagateFixpoint(8) catch true;
                    if (!pr) {
                        out_results[gi] = .unsat;
                        resolved[gi] = true;
                    }
                }
                self.bv_prop.pop();
            }
            return;
        }

        if (self.bv_prop_atoms.items.len > 0) return;

        // Fast Path B: Pinned `SparseTableau` (`inc_lia_tab`) + 4-Model Integer Cache for `QF_LIA`!
        if (self.inc_lia_tab) |*existing_tab| {
            if (self.lia_var_count > existing_tab.num_orig_vars and existing_tab.total_vars > existing_tab.num_orig_vars) {
                existing_tab.deinit();
                self.inc_lia_tab = null;
                self.inc_tab_level0_count = 0;
                self.lia_atom_slacks.clearRetainingCapacity();
            }
        }
        if (self.inc_lia_tab == null) {
            self.inc_lia_tab = try simplex_mod.SparseTableau.init(self.allocator, self.lia_var_count);
        }
        var tab = &self.inc_lia_tab.?;
        try tab.ensureOrigVars(self.lia_var_count);

        while (self.lia_atom_slacks.items.len < self.lia_atoms.items.len) {
            const a_idx = self.lia_atom_slacks.items.len;
            const atom = self.lia_atoms.items[a_idx];
            try self.lia_atom_slacks.ensureUnusedCapacity(self.allocator, 1);
            if (atom.terms.len == 0 or (atom.terms.len == 1 and (atom.terms[0].coeff == 1 or atom.terms[0].coeff == -1))) {
                self.lia_atom_slacks.appendAssumeCapacity(null);
            } else {
                const sv = try tab.addUnboundedSlackRow(atom.terms);
                self.lia_atom_slacks.appendAssumeCapacity(sv);
            }
        }

        if (self.inc_tab_level0_count > self.lia_trail.items.len) {
            tab.popBoundsTo(0);
            self.inc_tab_level0_count = 0;
        }

        const pushAtomBound = struct {
            fn apply(s: *const SmtSolver, t: *simplex_mod.SparseTableau, atom_idx: u32, negated: bool, tag: u32) Error!bool {
                const atom = s.lia_atoms.items[atom_idx];
                if (atom.terms.len == 0) {
                    const eff_rhs = if (!negated) atom.rhs else (expr.checkedSub(expr.checkedSub(0, atom.rhs) orelse return error.Overflow, 1) orelse return error.Overflow);
                    return eff_rhs >= 0;
                }
                const fw_opt = if (s.lia_atom_slacks.items[atom_idx]) |sv| blk: {
                    if (!negated) {
                        break :blk try t.pushBound(sv, true, atom.rhs, tag);
                    } else {
                        const lb = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                        break :blk try t.pushBound(sv, false, lb, tag);
                    }
                } else blk: {
                    const v = atom.terms[0].var_id;
                    const c = atom.terms[0].coeff;
                    if (!negated) {
                        if (c == 1) {
                            break :blk try t.pushBound(v, true, atom.rhs, tag);
                        } else {
                            const lb = expr.checkedSub(0, atom.rhs) orelse return error.Overflow;
                            break :blk try t.pushBound(v, false, lb, tag);
                        }
                    } else {
                        const p1 = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                        if (c == 1) {
                            break :blk try t.pushBound(v, false, p1, tag);
                        } else {
                            const ub = expr.checkedSub(0, p1) orelse return error.Overflow;
                            break :blk try t.pushBound(v, true, ub, tag);
                        }
                    }
                };
                if (fw_opt) |fw| {
                    s.allocator.free(fw);
                    return false;
                }
                return true;
            }
        }.apply;

        while (self.inc_tab_level0_count < self.lia_trail.items.len and
            self.lia_trail.items[self.inc_tab_level0_count].level == 0)
        {
            const idx = self.inc_tab_level0_count;
            const e = self.lia_trail.items[idx];
            if (!(try pushAtomBound(self, tab, e.atom_idx, e.negated, @intCast(idx)))) {
                @memset(out_results, .unsat);
                @memset(resolved, true);
                return;
            }
            self.inc_tab_level0_count += 1;
        }

        const scope_undo = tab.undo.items.len;
        defer tab.popBoundsTo(scope_undo);

        for (self.lia_trail.items[self.inc_tab_level0_count..], self.inc_tab_level0_count..) |e, idx| {
            if (!(try pushAtomBound(self, tab, e.atom_idx, e.negated, @intCast(idx)))) {
                @memset(out_results, .unsat);
                @memset(resolved, true);
                return;
            }
        }

        // Base feasibility check + seed integer model ring `model_ring[0..ring_count]`!
        const n_vars = self.lia_var_count;
        var model_ring: [4][]i128 = .{ &.{}, &.{}, &.{}, &.{} };
        var ring_count: usize = 0;
        var ring_write: usize = 0;
        defer {
            for (model_ring[0..ring_count]) |mr| if (mr.len > 0) self.allocator.free(mr);
        }

        const cand_scratch = try self.allocator.alloc(i128, n_vars);
        defer if (cand_scratch.len > 0) self.allocator.free(cand_scratch);

        const WarmBbOutcome = enum { found_int, proved_unsat, inconclusive };

        const recordIntModel = struct {
            fn searchWarmBb(
                alloc: Allocator,
                t: *simplex_mod.SparseTableau,
                nv: u32,
                cand_out: []i128,
                depth: u8,
            ) Allocator.Error!WarmBbOutcome {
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
                for ([_]struct { is_ub: bool, bnd: i128 }{
                    .{ .is_ub = false, .bnd = cl },
                    .{ .is_ub = true, .bnd = fl },
                }) |br| {
                    const u_mark = t.undo.items.len;
                    defer t.popBoundsTo(u_mark);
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
                        .unsat => |fw| {
                            alloc.free(fw);
                        },
                        .feasible => {
                            switch (try searchWarmBb(alloc, t, nv, cand_out, depth - 1)) {
                                .found_int => return .found_int,
                                .proved_unsat => {},
                                .inconclusive => both_unsat = false,
                            }
                        },
                    }
                }
                return if (both_unsat) .proved_unsat else .inconclusive;
            }

            fn save(
                _: *const SmtSolver,
                alloc: Allocator,
                t: *simplex_mod.SparseTableau,
                nv: u32,
                _: []const sat.Lit,
                cand: []i128,
                ring: *[4][]i128,
                cnt: *usize,
                wr: *usize,
            ) Allocator.Error!WarmBbOutcome {
                if (nv == 0) return .found_int;
                var all_int = true;
                for (t.vals.items[0..nv]) |rv| {
                    if (rv.den != 1) {
                        all_int = false;
                        break;
                    }
                }
                if (all_int) {
                    for (0..t.total_vars) |tv| {
                        const val = t.vals.items[tv];
                        if (t.lo.items[tv]) |lb| if (val.cmp(simplex_mod.Rat.fromInt(lb.val)) == .lt) {
                            all_int = false;
                            break;
                        };
                        if (t.hi.items[tv]) |ub| if (val.cmp(simplex_mod.Rat.fromInt(ub.val)) == .gt) {
                            all_int = false;
                            break;
                        };
                    }
                    if (all_int) {
                        for (0..nv) |vi| cand[vi] = t.vals.items[vi].num;
                    }
                }

                if (!all_int) {
                    const bb_res = try searchWarmBb(alloc, t, nv, cand, 6);
                    if (bb_res != .found_int) return bb_res;
                }

                if (cnt.* < 4) {
                    const buf = try alloc.dupe(i128, cand);
                    ring[cnt.*] = buf;
                    cnt.* += 1;
                    wr.* = cnt.* % 4;
                } else {
                    @memcpy(ring[wr.*], cand);
                    wr.* = (wr.* + 1) % 4;
                }
                return .found_int;
            }
        }.save;

        const base_chk = tab.checkFeasible(16384) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return,
        };
        switch (base_chk) {
            .unsat => |fw| {
                self.allocator.free(fw);
                @memset(out_results, .unsat);
                @memset(resolved, true);
                return;
            },
            .feasible => {
                _ = try recordIntModel(self, self.allocator, tab, n_vars, &.{}, cand_scratch, &model_ring, &ring_count, &ring_write);
            },
        }

        // Now evaluate all `N` guards against the 4-model integer cache (`~5 ns`) + pinned `tab` (`~200 ns`)!
        for (guard_conjuncts, 0..) |conj, gi| {
            if (!fast_eligible[gi]) continue;
            if (conj.len == 0) {
                if (ring_count > 0) {
                    out_results[gi] = .sat;
                    resolved[gi] = true;
                }
                continue;
            }

            var trivial_false = false;
            var all_lia = true;
            for (conj) |gl| {
                const lv = self.sat.litVal(gl);
                if (lv == .false_) {
                    trivial_false = true;
                    break;
                }
                if (lv == .true_) continue;
                const gv = sat.varOf(gl);
                if ((gv < self.sat.eliminated.items.len and self.sat.eliminated.items[gv] != 0) or
                    gv >= self.var_to_lia_atom.items.len or self.var_to_lia_atom.items[gv] == std.math.maxInt(u32))
                {
                    all_lia = false;
                }
            }
            if (trivial_false) {
                out_results[gi] = .unsat;
                resolved[gi] = true;
                continue;
            }
            if (!all_lia) continue; // Fall back to full CDCL(T) for Boolean/disjunctive guard

            // Check 1: O(1) 4-model integer ring evaluation (`~5 ns`)!
            var hit_model = false;
            for (model_ring[0..ring_count]) |m_vals| {
                var ok_all = true;
                for (conj) |gl| {
                    if (self.sat.litVal(gl) == .true_) continue;
                    const a_idx = self.var_to_lia_atom.items[sat.varOf(gl)];
                    const atom = self.lia_atoms.items[a_idx];
                    var lhs_sum: i128 = 0;
                    var ovf = false;
                    for (atom.terms) |t| {
                        const mv = if (t.var_id < m_vals.len) m_vals[t.var_id] else 0;
                        const p = expr.checkedMul(t.coeff, mv) orelse {
                            ovf = true;
                            break;
                        };
                        lhs_sum = expr.checkedAdd(lhs_sum, p) orelse {
                            ovf = true;
                            break;
                        };
                    }
                    if (ovf) {
                        ok_all = false;
                        break;
                    }
                    const holds = if (!sat.isNeg(gl)) (lhs_sum <= atom.rhs) else (lhs_sum > atom.rhs);
                    if (!holds) {
                        ok_all = false;
                        break;
                    }
                }
                if (ok_all) {
                    hit_model = true;
                    break;
                }
            }
            if (hit_model) {
                out_results[gi] = .sat;
                resolved[gi] = true;
                continue;
            }

            // Check 2: Push guard bounds onto already-pinned `tab` (`O(delta)`)!
            const guard_undo = tab.undo.items.len;
            var bound_ok = true;
            for (conj) |gl| {
                if (self.sat.litVal(gl) == .true_) continue;
                const a_idx = self.var_to_lia_atom.items[sat.varOf(gl)];
                if (!(try pushAtomBound(self, tab, a_idx, sat.isNeg(gl), 0))) {
                    bound_ok = false;
                    break;
                }
            }
            if (!bound_ok) {
                tab.popBoundsTo(guard_undo);
                out_results[gi] = .unsat;
                resolved[gi] = true;
                continue;
            }

            const g_chk = tab.checkFeasible(4096) catch |err| switch (err) {
                error.OutOfMemory => {
                    tab.popBoundsTo(guard_undo);
                    return error.OutOfMemory;
                },
                else => {
                    tab.popBoundsTo(guard_undo);
                    continue;
                },
            };
            switch (g_chk) {
                .unsat => |fw| {
                    self.allocator.free(fw);
                    tab.popBoundsTo(guard_undo);
                    out_results[gi] = .unsat;
                    resolved[gi] = true;
                },
                .feasible => {
                    switch (try recordIntModel(self, self.allocator, tab, n_vars, conj, cand_scratch, &model_ring, &ring_count, &ring_write)) {
                        .found_int => {
                            out_results[gi] = .sat;
                            resolved[gi] = true;
                        },
                        .proved_unsat => {
                            out_results[gi] = .unsat;
                            resolved[gi] = true;
                        },
                        .inconclusive => {},
                    }
                    tab.popBoundsTo(guard_undo);
                },
            }
        }
    }

    pub const PinnedLiaReady = struct {
        scope_undo: usize,
        seed_model: ?[]i128,
        finished: bool = false,
    };

    pub const PinnedLiaPrep = union(enum) {
        unsupported,
        base_unsat,
        ready: PinnedLiaReady,
    };

    pub fn finishPinnedLiaBatch(self: *SmtSolver, ready: *PinnedLiaReady) void {
        if (ready.finished) return;
        ready.finished = true;
        if (ready.seed_model) |sm| {
            if (sm.len > 0) self.allocator.free(sm);
            ready.seed_model = null;
        }
        if (self.inc_lia_tab) |*tab| {
            tab.popBoundsTo(ready.scope_undo);
        }
        self.backtrackToRoot();
        if (self.sat.theory_qhead > self.sat.trail.items.len) self.sat.theory_qhead = self.sat.trail.items.len;
    }

    /// Pins warm `inc_lia_tab` at the current root + `push()` scope so `N` parallel workers can
    /// `clone()` the factored Simplex basis without mutating `self`.
    pub fn preparePinnedLiaBatch(self: *SmtSolver) Error!PinnedLiaPrep {
        try self.syncVarTables();
        self.backtrackToRoot();
        if (self.sat.unsat_at_root) return .base_unsat;

        if (!self.enable_inc_simplex or
            self.euf_atoms.items.len > 0 or
            self.bv_prop_atoms.items.len > 0 or
            self.arrays.sorts.items.len > 0 or self.datatypes.hasDatatypes() or
            self.strings.hasStrings() or self.quant.hasAxioms() or
            self.mbqi.hasAxioms() or self.bv_lia_bridges.items.len > 0 or
            self.ite_int_defs.count() > 0)
        {
            return .unsupported;
        }

        if ((try self.sat.propagate()) != null) {
            self.sat.unsat_at_root = true;
            return .base_unsat;
        }
        if (self.sat.theory_qhead < self.sat.trail.items.len) {
            const st0 = self.sat.theory_qhead;
            self.sat.theory_qhead = self.sat.trail.items.len;
            switch (try self.propagate(&self.sat, st0)) {
                .ok, .recheck => {},
                .conflict => {
                    self.sat.unsat_at_root = true;
                    return .base_unsat;
                },
            }
        }

        var cleanup_sat_on_exit = true;
        defer if (cleanup_sat_on_exit) {
            if (self.sat.currentLevel() > 0) self.sat.backtrack(0);
            self.sat.theory_qhead = self.sat.trail.items.len;
            self.backtrack(0);
        };

        if (self.sat.scope_lits.items.len > 0) {
            const scope_start = self.sat.trail.items.len;
            try self.sat.trail_lim.append(self.allocator, @intCast(scope_start));
            for (self.sat.scope_lits.items) |act_lit| {
                const av = self.sat.litVal(act_lit);
                if (av == .false_) return .base_unsat;
                if (av == .unassigned) try self.sat.enqueue(act_lit, sat.invalid_clause);
            }
            if ((try self.sat.propagate()) != null) return .base_unsat;
            self.sat.theory_qhead = self.sat.trail.items.len;
            switch (try self.propagate(&self.sat, scope_start)) {
                .ok, .recheck => {},
                .conflict => return .base_unsat,
            }
        }

        for (self.sat.clauses.items) |ch| {
            if (ch.flags.deleted or ch.flags.learned) continue;
            const lits = self.sat.clause_lits.items[ch.offset .. ch.offset + ch.len];
            var any_true = false;
            for (lits) |cl| {
                if (self.sat.litVal(cl) == .true_) {
                    any_true = true;
                    break;
                }
            }
            if (!any_true) return .unsupported;
        }

        if (self.inc_lia_tab) |*existing_tab| {
            if (self.lia_var_count > existing_tab.num_orig_vars and existing_tab.total_vars > existing_tab.num_orig_vars) {
                existing_tab.deinit();
                self.inc_lia_tab = null;
                self.inc_tab_level0_count = 0;
                self.lia_atom_slacks.clearRetainingCapacity();
            }
        }
        if (self.inc_lia_tab == null) {
            self.inc_lia_tab = try simplex_mod.SparseTableau.init(self.allocator, self.lia_var_count);
        }
        var tab = &self.inc_lia_tab.?;
        try tab.ensureOrigVars(self.lia_var_count);

        while (self.lia_atom_slacks.items.len < self.lia_atoms.items.len) {
            const a_idx = self.lia_atom_slacks.items.len;
            const atom = self.lia_atoms.items[a_idx];
            try self.lia_atom_slacks.ensureUnusedCapacity(self.allocator, 1);
            if (atom.terms.len == 0 or (atom.terms.len == 1 and (atom.terms[0].coeff == 1 or atom.terms[0].coeff == -1))) {
                self.lia_atom_slacks.appendAssumeCapacity(null);
            } else {
                const sv = try tab.addUnboundedSlackRow(atom.terms);
                self.lia_atom_slacks.appendAssumeCapacity(sv);
            }
        }

        if (self.inc_tab_level0_count > self.lia_trail.items.len) {
            tab.popBoundsTo(0);
            self.inc_tab_level0_count = 0;
        }

        const pushBaseAtom = struct {
            fn apply(s: *const SmtSolver, t: *simplex_mod.SparseTableau, atom_idx: u32, negated: bool, tag: u32) Error!bool {
                const atom = s.lia_atoms.items[atom_idx];
                if (atom.terms.len == 0) {
                    const eff_rhs = if (!negated) atom.rhs else (expr.checkedSub(expr.checkedSub(0, atom.rhs) orelse return error.Overflow, 1) orelse return error.Overflow);
                    return eff_rhs >= 0;
                }
                const fw_opt = if (s.lia_atom_slacks.items[atom_idx]) |sv| blk: {
                    if (!negated) {
                        break :blk try t.pushBound(sv, true, atom.rhs, tag);
                    } else {
                        const lb = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                        break :blk try t.pushBound(sv, false, lb, tag);
                    }
                } else blk: {
                    const v = atom.terms[0].var_id;
                    const c = atom.terms[0].coeff;
                    if (!negated) {
                        if (c == 1) {
                            break :blk try t.pushBound(v, true, atom.rhs, tag);
                        } else {
                            const lb = expr.checkedSub(0, atom.rhs) orelse return error.Overflow;
                            break :blk try t.pushBound(v, false, lb, tag);
                        }
                    } else {
                        const p1 = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                        if (c == 1) {
                            break :blk try t.pushBound(v, false, p1, tag);
                        } else {
                            const ub = expr.checkedSub(0, p1) orelse return error.Overflow;
                            break :blk try t.pushBound(v, true, ub, tag);
                        }
                    }
                };
                if (fw_opt) |fw| {
                    s.allocator.free(fw);
                    return false;
                }
                return true;
            }
        }.apply;

        while (self.inc_tab_level0_count < self.lia_trail.items.len and
            self.lia_trail.items[self.inc_tab_level0_count].level == 0)
        {
            const idx = self.inc_tab_level0_count;
            const e = self.lia_trail.items[idx];
            if (!(try pushBaseAtom(self, tab, e.atom_idx, e.negated, @intCast(idx)))) {
                return .base_unsat;
            }
            self.inc_tab_level0_count += 1;
        }

        const scope_undo = tab.undo.items.len;
        errdefer tab.popBoundsTo(scope_undo);

        for (self.lia_trail.items[self.inc_tab_level0_count..], self.inc_tab_level0_count..) |e, idx| {
            if (!(try pushBaseAtom(self, tab, e.atom_idx, e.negated, @intCast(idx)))) {
                tab.popBoundsTo(scope_undo);
                return .base_unsat;
            }
        }

        const base_chk = tab.checkFeasible(16384) catch |err| switch (err) {
            error.OutOfMemory => {
                tab.popBoundsTo(scope_undo);
                return error.OutOfMemory;
            },
            else => {
                tab.popBoundsTo(scope_undo);
                return .unsupported;
            },
        };
        switch (base_chk) {
            .unsat => |fw| {
                self.allocator.free(fw);
                tab.popBoundsTo(scope_undo);
                return .base_unsat;
            },
            .feasible => {},
        }

        const nv = self.lia_var_count;
        var seed_model: ?[]i128 = null;
        if (nv > 0) {
            const cand = try self.allocator.alloc(i128, nv);
            var keep_cand = false;
            defer if (!keep_cand) self.allocator.free(cand);

            var all_int = true;
            for (tab.vals.items[0..nv]) |rv| {
                if (rv.den != 1) {
                    all_int = false;
                    break;
                }
            }
            if (all_int) {
                for (0..nv) |vi| cand[vi] = tab.vals.items[vi].num;
                seed_model = cand;
                keep_cand = true;
            } else {
                const searchSeed = struct {
                    fn go(alloc: Allocator, t: *simplex_mod.SparseTableau, nvars: u32, out: []i128, depth: u8) Allocator.Error!enum { found, unsat, unk } {
                        var fv_opt: ?u32 = null;
                        for (0..nvars) |vi| {
                            if (t.vals.items[vi].den != 1) {
                                fv_opt = @intCast(vi);
                                break;
                            }
                        }
                        if (fv_opt == null) {
                            for (0..t.total_vars) |tv| {
                                const val = t.vals.items[tv];
                                if (t.lo.items[tv]) |lb| if (val.cmp(simplex_mod.Rat.fromInt(lb.val)) == .lt) return .unk;
                                if (t.hi.items[tv]) |ub| if (val.cmp(simplex_mod.Rat.fromInt(ub.val)) == .gt) return .unk;
                            }
                            for (0..nvars) |vi| out[vi] = t.vals.items[vi].num;
                            return .found;
                        }
                        if (depth == 0) return .unk;
                        const fv = fv_opt.?;
                        const rv = t.vals.items[fv];
                        const fl = @divFloor(rv.num, rv.den);
                        const cl = expr.checkedAdd(fl, 1) orelse return .unk;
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
                            const c_res = t.checkFeasible(512) catch |err| switch (err) {
                                error.OutOfMemory => return error.OutOfMemory,
                                else => {
                                    both_unsat = false;
                                    continue;
                                },
                            };
                            switch (c_res) {
                                .unsat => |fw| alloc.free(fw),
                                .feasible => switch (try go(alloc, t, nvars, out, depth - 1)) {
                                    .found => return .found,
                                    .unsat => {},
                                    .unk => both_unsat = false,
                                },
                            }
                        }
                        return if (both_unsat) .unsat else .unk;
                    }
                }.go;
                switch (try searchSeed(self.allocator, tab, nv, cand, 6)) {
                    .found => {
                        seed_model = cand;
                        keep_cand = true;
                    },
                    .unsat => {
                        tab.popBoundsTo(scope_undo);
                        return .base_unsat;
                    },
                    .unk => {},
                }
            }
        }

        cleanup_sat_on_exit = false;
        return .{ .ready = .{ .scope_undo = scope_undo, .seed_model = seed_model } };
    }

    /// Computes a strictly 1-minimal (MUS) unsat core of `assumptions` via backward-cone
    /// CDCL `unsatCore()` pruning followed by Junker's divide-and-conquer QuickXplain (`O(k log(n/k))`).
    /// Caller owns the returned slice (`allocator.free`).
    pub fn minimizeAssumptionsQuickXplain(self: *SmtSolver, assumptions: []const sat.Lit) Error![]sat.Lit {
        if (assumptions.len == 0) return self.allocator.alloc(sat.Lit, 0);

        // Check if root/scopes are already UNSAT with zero extra assumptions:
        if ((try self.checkSatWithAssumptions(&.{})) == .unsat) {
            return self.allocator.alloc(sat.Lit, 0);
        }

        // Initial solve + backward-cone `sat.unsatCore()` filter + deduplication:
        if ((try self.checkSatWithAssumptions(assumptions)) != .unsat) {
            return self.allocator.dupe(sat.Lit, assumptions);
        }
        var cands: std.ArrayList(sat.Lit) = .empty;
        defer cands.deinit(self.allocator);
        {
            const raw_core = self.sat.unsatCore();
            for (assumptions) |al| {
                var in_raw = (raw_core.len == 0);
                for (raw_core) |cl| if (cl == al) {
                    in_raw = true;
                    break;
                };
                if (!in_raw) continue;
                var dup = false;
                for (cands.items) |prev| if (prev == al) {
                    dup = true;
                    break;
                };
                if (!dup) try cands.append(self.allocator, al);
            }
        }
        if (cands.items.len <= 1) {
            return cands.toOwnedSlice(self.allocator);
        }

        var bg: std.ArrayList(sat.Lit) = .empty;
        defer bg.deinit(self.allocator);
        var out_core: std.ArrayList(sat.Lit) = .empty;
        errdefer out_core.deinit(self.allocator);
        try self.quickXplainRec(&bg, cands.items, &out_core);
        return out_core.toOwnedSlice(self.allocator);
    }

    fn quickXplainRec(
        self: *SmtSolver,
        bg: *std.ArrayList(sat.Lit),
        cands: []const sat.Lit,
        out_core: *std.ArrayList(sat.Lit),
    ) Error!void {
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

        if ((try self.checkSatWithAssumptions(bg.items)) == .unsat) {
            // `bg U c1` is already UNSAT -> `c2` is completely redundant!
            // Narrow `c1` further by intersecting with `sat.unsatCore()`:
            var narrowed: std.ArrayList(sat.Lit) = .empty;
            defer narrowed.deinit(self.allocator);
            const rc = self.sat.unsatCore();
            for (c1) |l| {
                var hit = (rc.len == 0);
                for (rc) |cl| if (cl == l) {
                    hit = true;
                    break;
                };
                if (hit) try narrowed.append(self.allocator, l);
            }
            bg.shrinkRetainingCapacity(bg_mark);
            return self.quickXplainRec(bg, narrowed.items, out_core);
        }

        // `bg U c1` is SAT: find `delta2 = QX(bg U c1, c2)`.
        var delta2: std.ArrayList(sat.Lit) = .empty;
        defer delta2.deinit(self.allocator);
        try self.quickXplainRec(bg, c2, &delta2);

        // Reset `bg` to `bg_mark`, push `delta2`, and check if `bg U delta2` is already UNSAT!
        bg.shrinkRetainingCapacity(bg_mark);
        try bg.appendSlice(self.allocator, delta2.items);
        if ((try self.checkSatWithAssumptions(bg.items)) != .unsat) {
            try self.quickXplainRec(bg, c1, out_core);
        }
        try out_core.appendSlice(self.allocator, delta2.items);
    }

    /// A read-only view of the winning model. Its only mutable storage is
    /// caller-owned evaluation scratch; no solver allocator, trail, gate table,
    /// theory state or retained model is ever modified. In particular, compound
    /// model queries must evaluate values, not lower new SAT/theory atoms.
    pub const ModelReader = struct {
        solver: *const SmtSolver,
        allocator: Allocator,
        aig_values: ?[]bool = null,

        pub fn deinit(self: *ModelReader) void {
            if (self.aig_values) |v| self.allocator.free(v);
            self.aig_values = null;
        }

        pub fn getBoolValue(self: *const ModelReader, lit: sat.Lit) bool {
            return self.solver.getBoolValue(lit);
        }

        pub fn getIntValue(self: *const ModelReader, variable: u32) i128 {
            return self.solver.getIntValue(variable);
        }

        pub fn getEufRep(self: *const ModelReader, term: TermId) TermId {
            return self.solver.getEufRep(term);
        }

        pub fn getStringValue(self: *const ModelReader, term: TermId) []const u8 {
            const ss = &self.solver.strings;
            if (ss.model_strings.get(term)) |value| return value;
            const rep = self.getEufRep(term);
            if (ss.model_strings.get(rep)) |value| return value;
            var it = ss.model_strings.iterator();
            while (it.next()) |entry| {
                if (self.getEufRep(entry.key_ptr.*) == rep) return entry.value_ptr.*;
            }
            if (ss.euf_to_idx.get(term)) |idx| {
                if (ss.terms.items[idx].kind == .literal) return ss.terms.items[idx].kind.literal;
            }
            return "";
        }

        pub fn getBvValue(self: *ModelReader, value: BvVal) Allocator.Error!u64 {
            if (self.aig_values == null) {
                const aig = &self.solver.bv.aig;
                const values = try self.allocator.alloc(bool, aig.nodes.items.len);
                self.aig_values = values;
                const assigns = self.solver.last_opt_sat_model orelse self.solver.sat.assigns.items;
                for (aig.nodes.items, 0..) |node, i| {
                    if (i < aig.sat_map.items.len) {
                        const lit = aig.sat_map.items[i];
                        const variable = sat.varOf(lit);
                        if (variable < assigns.len and assigns[variable] != 0) {
                            values[i] = (assigns[variable] == 1) != sat.isNeg(lit);
                            continue;
                        }
                    }
                    values[i] = switch (node) {
                        .const_zero, .input => false,
                        .and_gate => |g| (values[bv_mod.aigNode(g.lhs)] != bv_mod.aigIsInv(g.lhs)) and
                            (values[bv_mod.aigNode(g.rhs)] != bv_mod.aigIsInv(g.rhs)),
                    };
                }
            }
            const values = self.aig_values.?;
            var bits: u64 = 0;
            for (value.bits[0..value.width], 0..) |lit, bit| {
                if (values[bv_mod.aigNode(lit)] != bv_mod.aigIsInv(lit)) bits |= @as(u64, 1) << @intCast(bit);
            }
            return bits;
        }

        pub fn getBvPropValue(self: *const ModelReader, node: BvPropNodeId) Allocator.Error!u128 {
            return self.solver.bv_prop.evalNodeWithVarAssignment(self.allocator, self.solver.last_bv_prop_model orelse &.{}, node);
        }
    };

    pub fn readModel(self: *const SmtSolver, allocator: Allocator) ModelReader {
        return .{ .solver = self, .allocator = allocator };
    }

    pub fn getBoolValue(self: *const SmtSolver, lit: sat.Lit) bool {
        if (self.last_opt_sat_model) |values| {
            const v = sat.varOf(lit);
            if (v < values.len and values[v] != 0) return (values[v] == 1) != sat.isNeg(lit);
            return sat.isNeg(lit); // Complete unconstrained Boolean inputs with false.
        }
        return self.sat.litVal(lit) == .true_;
    }

    pub fn getIntValue(self: *const SmtSolver, lia_var: u32) i128 {
        if (self.last_lia_model) |*m| return m.get(lia_var);
        return 0;
    }

    pub fn getBvValue(self: *const SmtSolver, v: BvVal) u64 {
        if (self.last_opt_sat_model) |values| {
            // Read-only view: neither its trail nor the live assignments change.
            var model_sat = self.sat;
            model_sat.assigns.items = values;
            return self.bv.evalModel(&model_sat, v);
        }
        return self.bv.evalModel(&self.sat, v);
    }

    pub fn fpBuilder(self: *SmtSolver) FpBuilder {
        return FpBuilder.init(&self.bv);
    }

    pub fn getFpValue(self: *const SmtSolver, v: FpVal) u64 {
        return self.getBvValue(v.bits);
    }

    // --- Theory of Strings & Regular Expressions (`QF_S` / `QF_SLIA`) API ---

    fn ensureEmptyStr(self: *SmtSolver) Error!TermId {
        if (self.empty_str_term) |et| return et;
        const et = try self.mkEufConst(self.newFuncSymbol());
        const lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaEq(&.{.{ .var_id = lv, .coeff = 1 }}, 0));
        _ = try self.strings.registerLiteral(et, lv, "");
        self.empty_str_term = et;
        return et;
    }

    fn linkZeroLenToEmpty(self: *SmtSolver, term: TermId, len_var: u32) Error!void {
        const emp = try self.ensureEmptyStr();
        if (term == emp) return;
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;
        const is_zero = try self.mkLiaEq(&.{.{ .var_id = len_var, .coeff = 1 }}, 0);
        const eq_emp = try self.mkEufEq(term, emp);
        try self.assertClause(&.{ sat.neg(is_zero), eq_emp });
        try self.assertClause(&.{ sat.neg(eq_emp), is_zero });
    }

    pub fn mkStrLiteral(self: *SmtSolver, bytes: []const u8) Error!TermId {
        if (bytes.len == 0) return self.ensureEmptyStr();
        if (self.strings.findInternedLiteral(bytes)) |info| return info.euf_term;

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const et = try self.mkEufConst(self.newFuncSymbol());
        const lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaEq(&.{.{ .var_id = lv, .coeff = 1 }}, @intCast(bytes.len)));

        // Pairwise EUF disequality against all existing distinct string literals!
        for (self.strings.terms.items) |other| {
            if (other.kind == .literal and !std.mem.eql(u8, other.kind.literal, bytes)) {
                try self.assertLit(sat.neg(try self.mkEufEq(et, other.euf_term)));
            }
        }
        _ = try self.strings.registerLiteral(et, lv, bytes);
        return et;
    }

    pub fn registerStringTerm(self: *SmtSolver, term: TermId) Error!u32 {
        if (self.strings.lenVarOf(term)) |lv| return lv;
        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = lv, .coeff = 1 }}, 0));
        try self.strings.registerTerm(term, lv, .variable);
        try self.linkZeroLenToEmpty(term, lv);
        return lv;
    }

    pub fn newStrVar(self: *SmtSolver) Error!TermId {
        const et = try self.mkEufConst(self.newFuncSymbol());
        _ = try self.registerStringTerm(et);
        return et;
    }

    pub fn mkStrLen(self: *SmtSolver, term: TermId) Error!u32 {
        return self.registerStringTerm(term);
    }

    pub fn mkStrConcat(self: *SmtSolver, raw_parts: []const TermId) Error!TermId {
        // Flatten nested concats, drop `""`, and fold adjacent literals!
        var flat: std.ArrayList(TermId) = .empty;
        defer flat.deinit(self.allocator);
        var lit_acc: std.ArrayList(u8) = .empty;
        defer lit_acc.deinit(self.allocator);

        const flushLit = struct {
            fn run(s: *SmtSolver, acc: *std.ArrayList(u8), out: *std.ArrayList(TermId)) Error!void {
                if (acc.items.len == 0) return;
                const lt = try s.mkStrLiteral(acc.items);
                try out.append(s.allocator, lt);
                acc.clearRetainingCapacity();
            }
        }.run;

        var stack: std.ArrayList(TermId) = .empty;
        defer stack.deinit(self.allocator);
        var k = raw_parts.len;
        while (k > 0) {
            k -= 1;
            try stack.append(self.allocator, raw_parts[k]);
        }
        while (stack.pop()) |pt| {
            _ = try self.registerStringTerm(pt);
            const idx = self.strings.euf_to_idx.get(pt).?;
            switch (self.strings.terms.items[idx].kind) {
                .literal => |b| try lit_acc.appendSlice(self.allocator, b),
                .concat => |sub_parts| {
                    var j = sub_parts.len;
                    while (j > 0) {
                        j -= 1;
                        try stack.append(self.allocator, sub_parts[j]);
                    }
                },
                else => {
                    try flushLit(self, &lit_acc, &flat);
                    try flat.append(self.allocator, pt);
                },
            }
        }
        try flushLit(self, &lit_acc, &flat);

        if (flat.items.len == 0) return self.ensureEmptyStr();
        if (flat.items.len == 1) return flat.items[0];

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const res_t = try self.mkEufConst(self.newFuncSymbol());
        const res_lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = res_lv, .coeff = 1 }}, 0));

        // Exact additive length invariant: `len(res) - sum_i len(flat[i]) == 0`!
        var lterms: std.ArrayList(lia_mod.Term) = .empty;
        defer lterms.deinit(self.allocator);
        try lterms.append(self.allocator, .{ .var_id = res_lv, .coeff = 1 });
        for (flat.items) |pt| {
            const plv = try self.registerStringTerm(pt);
            // Merge duplicate vars in `lterms` cleanly (e.g. `str.++(x, x)` -> `len(res) - 2*len(x) == 0`)!
            var merged = false;
            for (lterms.items) |*lt| {
                if (lt.var_id == plv) {
                    lt.coeff -= 1;
                    merged = true;
                    break;
                }
            }
            if (!merged) try lterms.append(self.allocator, .{ .var_id = plv, .coeff = -1 });
        }
        try self.assertLit(try self.mkLiaEq(lterms.items, 0));

        const parts_owned = try self.allocator.dupe(TermId, flat.items);
        errdefer self.allocator.free(parts_owned);
        try self.strings.registerTerm(res_t, res_lv, .{ .concat = parts_owned });
        try self.linkZeroLenToEmpty(res_t, res_lv);
        return res_t;
    }

    pub fn mkStrSubstr(self: *SmtSolver, src: TermId, off_var: u32, req_len_var: u32) Error!TermId {
        const src_lv = try self.registerStringTerm(src);
        const emp = try self.ensureEmptyStr();

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const res_t = try self.mkEufConst(self.newFuncSymbol());
        const res_lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = res_lv, .coeff = 1 }}, 0));
        // `len(res) <= len(src)` always
        try self.assertLit(try self.mkLiaLe(&.{ .{ .var_id = res_lv, .coeff = 1 }, .{ .var_id = src_lv, .coeff = -1 } }, 0));

        const eq_emp = try self.mkEufEq(res_t, emp);
        const off_neg = try self.mkLiaLt(&.{.{ .var_id = off_var, .coeff = 1 }}, 0);
        const req_nonpos = try self.mkLiaLe(&.{.{ .var_id = req_len_var, .coeff = 1 }}, 0);
        const off_oob = try self.mkLiaGe(&.{ .{ .var_id = off_var, .coeff = 1 }, .{ .var_id = src_lv, .coeff = -1 } }, 0);

        // Out-of-bounds / non-positive length => `res == ""`
        try self.assertClause(&.{ sat.neg(off_neg), eq_emp });
        try self.assertClause(&.{ sat.neg(req_nonpos), eq_emp });
        try self.assertClause(&.{ sat.neg(off_oob), eq_emp });

        // In-bounds full slice `off >= 0 /\ req > 0 /\ off + req <= len(src) => len(res) == req`
        const fits = try self.mkLiaLe(&.{
            .{ .var_id = off_var, .coeff = 1 },
            .{ .var_id = req_len_var, .coeff = 1 },
            .{ .var_id = src_lv, .coeff = -1 },
        }, 0);
        const len_eq_req = try self.mkLiaEq(&.{
            .{ .var_id = res_lv, .coeff = 1 },
            .{ .var_id = req_len_var, .coeff = -1 },
        }, 0);
        try self.assertClause(&.{ off_neg, req_nonpos, sat.neg(fits), len_eq_req });

        // Clamped tail slice `off >= 0 /\ req > 0 /\ off < len(src) /\ off + req > len(src) => len(res) == len(src) - off`
        const len_eq_rem = try self.mkLiaEq(&.{
            .{ .var_id = res_lv, .coeff = 1 },
            .{ .var_id = off_var, .coeff = 1 },
            .{ .var_id = src_lv, .coeff = -1 },
        }, 0);
        try self.assertClause(&.{ off_neg, req_nonpos, off_oob, fits, len_eq_rem });

        try self.strings.registerTerm(res_t, res_lv, .{ .substr = .{
            .src = src,
            .off_var = off_var,
            .req_len_var = req_len_var,
        } });
        try self.linkZeroLenToEmpty(res_t, res_lv);
        return res_t;
    }

    pub fn mkStrIndexOf(self: *SmtSolver, s: TermId, sub: TermId, off_var: u32) Error!u32 {
        const s_lv = try self.registerStringTerm(s);
        const sub_lv = try self.registerStringTerm(sub);

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const res_v = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = res_v, .coeff = 1 }}, -1));
        try self.assertLit(try self.mkLiaLe(&.{ .{ .var_id = res_v, .coeff = 1 }, .{ .var_id = s_lv, .coeff = -1 } }, 0));

        const res_neg1 = try self.mkLiaEq(&.{.{ .var_id = res_v, .coeff = 1 }}, -1);
        const off_neg = try self.mkLiaLt(&.{.{ .var_id = off_var, .coeff = 1 }}, 0);
        const off_gt_len = try self.mkLiaGt(&.{ .{ .var_id = off_var, .coeff = 1 }, .{ .var_id = s_lv, .coeff = -1 } }, 0);
        try self.assertClause(&.{ sat.neg(off_neg), res_neg1 });
        try self.assertClause(&.{ sat.neg(off_gt_len), res_neg1 });

        // When `res_v >= 0`: `res_v >= off_var` AND `res_v + len(sub) <= len(s)`!
        const res_nonneg = try self.mkLiaGe(&.{.{ .var_id = res_v, .coeff = 1 }}, 0);
        const ge_off = try self.mkLiaGe(&.{ .{ .var_id = res_v, .coeff = 1 }, .{ .var_id = off_var, .coeff = -1 } }, 0);
        const fits = try self.mkLiaLe(&.{
            .{ .var_id = res_v, .coeff = 1 },
            .{ .var_id = sub_lv, .coeff = 1 },
            .{ .var_id = s_lv, .coeff = -1 },
        }, 0);
        try self.assertClause(&.{ sat.neg(res_nonneg), ge_off });
        try self.assertClause(&.{ sat.neg(res_nonneg), fits });

        try self.strings.indexof_ops.append(self.allocator, .{
            .s_term = s,
            .sub_term = sub,
            .off_var = off_var,
            .res_var = res_v,
        });
        return res_v;
    }

    pub fn mkStrPred(self: *SmtSolver, kind: str_mod.PredKind, a: TermId, b: TermId) Error!sat.Lit {
        const lv_a = try self.registerStringTerm(a);
        const lv_b = try self.registerStringTerm(b);
        const emp = try self.ensureEmptyStr();

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const lit = try self.newBoolVar();
        // `contains(s, sub)`: `a = s, b = sub` => `lit => len(sub) <= len(s)`, `(sub == "") => lit`
        // `prefixof/suffixof(p, s)`: `a = p, b = s` => `lit => len(p) <= len(s)`, `(p == "") => lit`
        const needle = if (kind == .contains) b else a;
        const hay_lv = if (kind == .contains) lv_a else lv_b;
        const needle_lv = if (kind == .contains) lv_b else lv_a;

        const len_ok = try self.mkLiaLe(&.{
            .{ .var_id = needle_lv, .coeff = 1 },
            .{ .var_id = hay_lv, .coeff = -1 },
        }, 0);
        const needle_emp = try self.mkEufEq(needle, emp);
        try self.assertClause(&.{ sat.neg(lit), len_ok });
        try self.assertClause(&.{ sat.neg(needle_emp), lit });

        // Equal lengths + containment/prefix/suffix => strings are equal!
        const same_len = try self.mkLiaEq(&.{
            .{ .var_id = needle_lv, .coeff = 1 },
            .{ .var_id = hay_lv, .coeff = -1 },
        }, 0);
        const same_str = try self.mkEufEq(a, b);
        try self.assertClause(&.{ sat.neg(lit), sat.neg(same_len), same_str });
        try self.assertClause(&.{ sat.neg(same_str), lit });

        try self.strings.pred_atoms.append(self.allocator, .{
            .lit = lit,
            .kind = kind,
            .a = a,
            .b = b,
        });
        return lit;
    }

    pub fn mkStrReplace(self: *SmtSolver, src: TermId, pat: TermId, dst: TermId) Error!TermId {
        const src_lv = try self.registerStringTerm(src);
        const pat_lv = try self.registerStringTerm(pat);
        const dst_lv = try self.registerStringTerm(dst);

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const res_t = try self.mkEufConst(self.newFuncSymbol());
        const res_lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = res_lv, .coeff = 1 }}, 0));

        const has_pat = try self.mkStrPred(.contains, src, pat);
        // `~contains(src, pat) => res == src`
        const eq_unchanged = try self.mkEufEq(res_t, src);
        try self.assertClause(&.{ has_pat, eq_unchanged });
        // `contains(src, pat) => len(res) == len(src) - len(pat) + len(dst)`
        var lterms: std.ArrayList(lia_mod.Term) = .empty;
        defer lterms.deinit(self.allocator);
        const addTerm = struct {
            fn add(alloc: Allocator, list: *std.ArrayList(lia_mod.Term), vid: u32, delta: i128) Allocator.Error!void {
                for (list.items) |*t| if (t.var_id == vid) {
                    t.coeff += delta;
                    return;
                };
                try list.append(alloc, .{ .var_id = vid, .coeff = delta });
            }
        }.add;
        try addTerm(self.allocator, &lterms, res_lv, 1);
        try addTerm(self.allocator, &lterms, src_lv, -1);
        try addTerm(self.allocator, &lterms, pat_lv, 1);
        try addTerm(self.allocator, &lterms, dst_lv, -1);
        const len_replaced = try self.mkLiaEq(lterms.items, 0);
        try self.assertClause(&.{ sat.neg(has_pat), len_replaced });

        try self.strings.registerTerm(res_t, res_lv, .{ .replace = .{ .src = src, .pat = pat, .dst = dst } });
        try self.linkZeroLenToEmpty(res_t, res_lv);
        return res_t;
    }

    pub fn mkStrToInt(self: *SmtSolver, s: TermId) Error!u32 {
        _ = try self.registerStringTerm(s);
        const emp = try self.ensureEmptyStr();

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const res_v = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = res_v, .coeff = 1 }}, -1));
        const is_emp = try self.mkEufEq(s, emp);
        const is_neg1 = try self.mkLiaEq(&.{.{ .var_id = res_v, .coeff = 1 }}, -1);
        try self.assertClause(&.{ sat.neg(is_emp), is_neg1 });

        try self.strings.to_int_ops.append(self.allocator, .{ .s_term = s, .res_var = res_v });
        return res_v;
    }

    pub fn mkStrFromInt(self: *SmtSolver, n_var: u32) Error!TermId {
        const emp = try self.ensureEmptyStr();

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const res_t = try self.mkEufConst(self.newFuncSymbol());
        const res_lv = try self.newIntVar();
        try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = res_lv, .coeff = 1 }}, 0));

        const n_neg = try self.mkLiaLt(&.{.{ .var_id = n_var, .coeff = 1 }}, 0);
        const eq_emp = try self.mkEufEq(res_t, emp);
        try self.assertClause(&.{ sat.neg(n_neg), eq_emp });

        // Exact decimal digit-count LIA bounds for `0 <= n <= 9999`!
        const len_ge1 = try self.mkLiaGe(&.{.{ .var_id = res_lv, .coeff = 1 }}, 1);
        try self.assertClause(&.{ n_neg, len_ge1 });

        const le9 = try self.mkLiaLe(&.{.{ .var_id = n_var, .coeff = 1 }}, 9);
        const len1 = try self.mkLiaEq(&.{.{ .var_id = res_lv, .coeff = 1 }}, 1);
        try self.assertClause(&.{ n_neg, sat.neg(le9), len1 });
        try self.assertClause(&.{ n_neg, sat.neg(len1), le9 });

        const ge10 = sat.neg(le9);
        const le99 = try self.mkLiaLe(&.{.{ .var_id = n_var, .coeff = 1 }}, 99);
        const len2 = try self.mkLiaEq(&.{.{ .var_id = res_lv, .coeff = 1 }}, 2);
        try self.assertClause(&.{ sat.neg(ge10), sat.neg(le99), len2 });
        try self.assertClause(&.{ n_neg, sat.neg(len2), ge10 });
        try self.assertClause(&.{ n_neg, sat.neg(len2), le99 });

        try self.strings.registerTerm(res_t, res_lv, .{ .from_int = .{ .int_var = n_var } });
        try self.linkZeroLenToEmpty(res_t, res_lv);
        return res_t;
    }

    pub fn mkStrInRe(self: *SmtSolver, s: TermId, regex_id: RegexId) Error!sat.Lit {
        const s_lv = try self.registerStringTerm(s);

        const saved_scopes = self.sat.scope_lits.items.len;
        self.sat.scope_lits.items.len = 0;
        defer self.sat.scope_lits.items.len = saved_scopes;

        const lit = try self.newBoolVar();
        if (regex_id == str_mod.RegexArena.id_none) {
            try self.assertLit(sat.neg(lit));
            return lit;
        }
        if (regex_id == str_mod.RegexArena.id_all) {
            try self.assertLit(lit);
            return lit;
        }

        // Propagate exact memoized Brzozowski DFA `[min_len, max_len]` + periodicity bounds into LIA
        // for BOTH `lit` (`s in R`) and `~lit` (`s in comp(R)`)!
        const sum = try self.strings.re.dfaSummary(regex_id);
        if (sum.is_empty) {
            try self.assertLit(sat.neg(lit));
            return lit;
        }
        if (sum.min_len > 0) {
            const ge_min = try self.mkLiaGe(&.{.{ .var_id = s_lv, .coeff = 1 }}, sum.min_len);
            try self.assertClause(&.{ sat.neg(lit), ge_min });
        }
        if (sum.max_len) |mx| {
            const le_max = try self.mkLiaLe(&.{.{ .var_id = s_lv, .coeff = 1 }}, mx);
            try self.assertClause(&.{ sat.neg(lit), le_max });
        }
        if (sum.period_gcd >= 2) {
            const q_var = try self.newIntVar();
            try self.assertLit(try self.mkLiaGe(&.{.{ .var_id = q_var, .coeff = 1 }}, 0));
            const mod_eq = try self.mkLiaEq(&.{
                .{ .var_id = s_lv, .coeff = 1 },
                .{ .var_id = q_var, .coeff = -@as(i128, sum.period_gcd) },
            }, sum.min_len);
            try self.assertClause(&.{ sat.neg(lit), mod_eq });
        }

        if (self.strings.re.enable_dfa_acceleration) {
            const comp_id = try self.strings.re.reComp(regex_id);
            const csum = try self.strings.re.dfaSummary(comp_id);
            if (csum.is_empty) {
                try self.assertLit(lit);
                return lit;
            }
            if (csum.min_len > 0) {
                const c_ge_min = try self.mkLiaGe(&.{.{ .var_id = s_lv, .coeff = 1 }}, csum.min_len);
                try self.assertClause(&.{ lit, c_ge_min });
            }
            if (csum.max_len) |cmx| {
                const c_le_max = try self.mkLiaLe(&.{.{ .var_id = s_lv, .coeff = 1 }}, cmx);
                try self.assertClause(&.{ lit, c_le_max });
            }
        }

        try self.strings.regex_atoms.append(self.allocator, .{
            .lit = lit,
            .s_term = s,
            .regex_id = regex_id,
        });
        return lit;
    }

    pub fn getStringValue(self: *const SmtSolver, term: TermId) []const u8 {
        return self.strings.getModelValue(&self.euf, term);
    }

    pub fn getEufRep(self: *const SmtSolver, t: TermId) TermId {
        if (self.last_opt_euf_model) |reps| if (t < reps.len) return reps[t];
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

        // 1. Original CNF clauses + active `push()` scope activation units + active `checkSatAssuming` core units
        const n_orig = self.sat.orig_clauses_log.items.len;
        const n_scope = self.sat.scope_lits.items.len;
        const n_assump = self.last_unsat_assumptions.items.len;
        const total_cls = n_orig + n_scope + n_assump;
        if (total_cls > 0) {
            const cls = try allocator.alloc([]u32, total_cls);
            var built: usize = 0;
            errdefer {
                for (cls[0..built]) |c| allocator.free(c);
                allocator.free(cls);
            }
            for (self.sat.orig_clauses_log.items) |c| {
                cls[built] = try allocator.dupe(u32, c);
                built += 1;
            }
            for (self.sat.scope_lits.items) |sl| {
                const u = try allocator.alloc(u32, 1);
                u[0] = sl;
                cls[built] = u;
                built += 1;
            }
            for (self.last_unsat_assumptions.items) |al| {
                const u = try allocator.alloc(u32, 1);
                u[0] = al;
                cls[built] = u;
                built += 1;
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

        // 4. Deep-clone recorded `smt_steps` (plus any pre-solve `sat.rup_steps` + final empty clause under scopes/assumptions!)
        {
            const base_steps = self.sat.rup_steps.items.len + self.smt_steps.items.len;
            const has_final_empty = blk: {
                if (self.smt_steps.items.len > 0) {
                    const last = self.smt_steps.items[self.smt_steps.items.len - 1];
                    break :blk switch (last) {
                        .rup_add => |l| l.len == 0,
                        .euf_lemma => |el| el.clause.len == 0,
                        .lia_lemma => |ll| ll.clause.len == 0,
                        else => false,
                    };
                }
                if (self.sat.rup_steps.items.len > 0) {
                    const last = self.sat.rup_steps.items[self.sat.rup_steps.items.len - 1];
                    break :blk (last == .add and last.add.len == 0);
                }
                break :blk false;
            };
            const append_empty = !has_final_empty and (n_scope > 0 or n_assump > 0 or base_steps > 0);
            const total_steps = base_steps + @as(usize, if (append_empty) 1 else 0);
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
            if (append_empty) {
                steps[s_built] = .{ .rup_add = try allocator.alloc(u32, 0) };
                s_built += 1;
            }
            bundle.cert = .{ .smt = .{ .steps = steps } };
        }
        if (self.sat.enable_proof_trimming and bundle.cert.smt.steps.len > 0) {
            try proof_io.trimSmtBundleInPlace(&bundle);
        }
        if (self.last_bv_prop_conflict_nodes.items.len > 0) {
            if (!(try bundle.verifyChecked())) {
                if (try word_bv_opt.buildBvPropProof(allocator, &self.bv_prop, self.last_bv_prop_conflict_nodes.items)) |bv_bundle| {
                    bundle.deinit();
                    return bv_bundle;
                }
            }
        }
        return bundle;
    }

    /// Zero-rebuild warm-basis `SparseTableau` check for `QF_LIA` / `QF_LRA` incremental solving!
    /// Returns:
    /// - `.conflict` with exact minimal Farkas conflict & optional proof step if LP-infeasible;
    /// - `.sat_integer` (populating `self.last_lia_model`) if LP-feasible at an exact integer vertex;
    /// - `.need_cut_solver` if LP optimum is fractional (requiring MIR / Gomory / B&B cuts).
    const WarmSimplexOutcome = union(enum) {
        conflict: []const sat.Lit,
        sat_integer,
        need_cut_solver,
    };

    fn trySolveWarmSimplex(self: *SmtSolver, sat_solver: *SatSolver) Error!WarmSimplexOutcome {
        if (self.inc_lia_tab) |*existing_tab| {
            if (self.lia_var_count > existing_tab.num_orig_vars and existing_tab.total_vars > existing_tab.num_orig_vars) {
                existing_tab.deinit();
                self.inc_lia_tab = null;
                self.inc_tab_level0_count = 0;
                self.lia_atom_slacks.clearRetainingCapacity();
            }
        }
        if (self.inc_lia_tab == null) {
            self.inc_lia_tab = try simplex_mod.SparseTableau.init(self.allocator, self.lia_var_count);
        }
        var tab = &self.inc_lia_tab.?;
        try tab.ensureOrigVars(self.lia_var_count);

        while (self.lia_atom_slacks.items.len < self.lia_atoms.items.len) {
            const a_idx = self.lia_atom_slacks.items.len;
            const atom = self.lia_atoms.items[a_idx];
            try self.lia_atom_slacks.ensureUnusedCapacity(self.allocator, 1);
            if (atom.terms.len == 0 or (atom.terms.len == 1 and (atom.terms[0].coeff == 1 or atom.terms[0].coeff == -1))) {
                self.lia_atom_slacks.appendAssumeCapacity(null);
            } else {
                const sv = try tab.addUnboundedSlackRow(atom.terms);
                self.lia_atom_slacks.appendAssumeCapacity(sv);
            }
        }

        const DummySeq = struct { a: TermId, b: TermId, base_cidx: u32 };
        const empty_seq: []const DummySeq = &.{};
        const n_lia_trail: u32 = @intCast(self.lia_trail.items.len);

        if (self.inc_tab_level0_count > self.lia_trail.items.len) {
            // Defensive reset if trail ever shrank below cached level-0 prefix:
            tab.popBoundsTo(0);
            self.inc_tab_level0_count = 0;
        }

        const applyTrailEntry = struct {
            fn apply(
                s: *SmtSolver,
                t: *simplex_mod.SparseTableau,
                ss: *SatSolver,
                entry: LiaTrailEntry,
                t_idx: u32,
                n_trail: u32,
                eseq: []const DummySeq,
            ) Error!?[]const sat.Lit {
                const atom = s.lia_atoms.items[entry.atom_idx];
                if (atom.terms.len == 0) {
                    const eff_rhs = if (!entry.negated) atom.rhs else (expr.checkedSub(expr.checkedSub(0, atom.rhs) orelse return error.Overflow, 1) orelse return error.Overflow);
                    if (eff_rhs < 0) {
                        const fw = try s.allocator.alloc(proof.FarkasWeight, 1);
                        fw[0] = .{ .constraint_idx = t_idx, .weight = 1 };
                        var cert: proof.ProofCertificate = .{ .farkas = .{ .multipliers = fw } };
                        defer cert.deinit(s.allocator);
                        try s.extractMinimalLiaConflict(&cert, n_trail, eseq);
                        if (s.enable_proof_log) {
                            try s.recordLiaConflictWithProof(ss, &cert, n_trail, eseq);
                        }
                        return s.theory_conflict_buf.items;
                    }
                    return null;
                }

                const direct_fw_opt = if (s.lia_atom_slacks.items[entry.atom_idx]) |sv| blk: {
                    if (!entry.negated) {
                        break :blk try t.pushBound(sv, true, atom.rhs, t_idx);
                    } else {
                        const lb = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                        break :blk try t.pushBound(sv, false, lb, t_idx);
                    }
                } else blk: {
                    const v = atom.terms[0].var_id;
                    const c = atom.terms[0].coeff;
                    if (!entry.negated) {
                        if (c == 1) {
                            break :blk try t.pushBound(v, true, atom.rhs, t_idx);
                        } else {
                            const lb = expr.checkedSub(0, atom.rhs) orelse return error.Overflow;
                            break :blk try t.pushBound(v, false, lb, t_idx);
                        }
                    } else {
                        const plus_one = expr.checkedAdd(atom.rhs, 1) orelse return error.Overflow;
                        if (c == 1) {
                            break :blk try t.pushBound(v, false, plus_one, t_idx);
                        } else {
                            const ub = expr.checkedSub(0, plus_one) orelse return error.Overflow;
                            break :blk try t.pushBound(v, true, ub, t_idx);
                        }
                    }
                };

                if (direct_fw_opt) |fw| {
                    var cert: proof.ProofCertificate = .{ .farkas = .{ .multipliers = fw } };
                    defer cert.deinit(s.allocator);
                    try s.extractMinimalLiaConflict(&cert, n_trail, eseq);
                    if (s.enable_proof_log) {
                        try s.recordLiaConflictWithProof(ss, &cert, n_trail, eseq);
                    }
                    return s.theory_conflict_buf.items;
                }
                return null;
            }
        }.apply;

        // 1. Permanently pin new level-0 root bounds onto `inc_lia_tab` (`O(delta)` across queries!):
        while (self.inc_tab_level0_count < self.lia_trail.items.len and
            self.lia_trail.items[self.inc_tab_level0_count].level == 0)
        {
            const idx = self.inc_tab_level0_count;
            if (try applyTrailEntry(self, tab, sat_solver, self.lia_trail.items[idx], @intCast(idx), n_lia_trail, empty_seq)) |clits| {
                return .{ .conflict = clits };
            }
            self.inc_tab_level0_count += 1;
        }

        // 2. Push ONLY scoped / assumption bounds (`level >= 1`) and pop them on return!
        const undo_mark = tab.undo.items.len;
        defer tab.popBoundsTo(undo_mark);

        for (self.lia_trail.items[self.inc_tab_level0_count..], self.inc_tab_level0_count..) |entry, idx| {
            if (try applyTrailEntry(self, tab, sat_solver, entry, @intCast(idx), n_lia_trail, empty_seq)) |clits| {
                return .{ .conflict = clits };
            }
        }

        const check_res = tab.checkFeasible(16384) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .need_cut_solver,
        };
        switch (check_res) {
            .unsat => |fw| {
                var cert: proof.ProofCertificate = .{ .farkas = .{ .multipliers = fw } };
                defer cert.deinit(self.allocator);
                try self.extractMinimalLiaConflict(&cert, n_lia_trail, empty_seq);
                if (self.enable_proof_log) {
                    try self.recordLiaConflictWithProof(sat_solver, &cert, n_lia_trail, empty_seq);
                }
                return .{ .conflict = self.theory_conflict_buf.items };
            },
            .feasible => {
                // Fast check whether current warm vertex is already all-integer before snapping:
                var all_int = true;
                for (tab.vals.items[0..self.lia_var_count]) |rv| {
                    if (rv.den != 1) {
                        all_int = false;
                        break;
                    }
                }
                if (!all_int) {
                    tab.snapToExtremeVertex() catch {};
                    all_int = true;
                    for (tab.vals.items[0..self.lia_var_count]) |rv| {
                        if (rv.den != 1) {
                            all_int = false;
                            break;
                        }
                    }
                }
                if (!all_int) return .need_cut_solver;

                var m: lia_mod.Model = .{ .allocator = self.allocator };
                errdefer m.deinit();
                for (0..self.lia_var_count) |vi| {
                    const nv = tab.vals.items[vi].num;
                    if (nv != 0) {
                        try m.values.put(self.allocator, @intCast(vi), nv);
                    }
                }
                if (self.last_lia_model) |*old| old.deinit();
                self.last_lia_model = m;
                return .sat_integer;
            },
        }
    }

    fn addLiaTrailEntryToRatSimplex(
        self: *const SmtSolver,
        rs: *rat_simplex.RationalSimplex,
        entry: LiaTrailEntry,
    ) Allocator.Error!void {
        const atom = self.lia_atoms.items[entry.atom_idx];
        const terms = try self.allocator.alloc(rat_simplex.Term, atom.terms.len);
        var built: usize = 0;
        defer {
            for (terms[0..built]) |*t| t.deinit();
            if (terms.len > 0) self.allocator.free(terms);
        }
        for (atom.terms, 0..) |lt, i| {
            const c_rat = if (!entry.negated)
                try rat_simplex.BigRat.fromInt(self.allocator, lt.coeff)
            else blk: {
                var bi = try rat_simplex.BigInt.fromInt(self.allocator, lt.coeff);
                defer bi.deinit();
                break :blk rat_simplex.BigRat{ .num = try bi.neg(self.allocator), .den = rat_simplex.BigInt.one };
            };
            terms[i] = .{ .var_id = lt.var_id, .coeff = c_rat };
            built = i + 1;
        }
        var rhs_r = if (!entry.negated)
            try rat_simplex.BigRat.fromInt(self.allocator, atom.rhs)
        else blk: {
            var bi = try rat_simplex.BigInt.fromInt(self.allocator, atom.rhs);
            defer bi.deinit();
            var p1 = try rat_simplex.BigInt.add(self.allocator, &bi, &rat_simplex.BigInt.one);
            defer p1.deinit();
            break :blk rat_simplex.BigRat{ .num = try p1.neg(self.allocator), .den = rat_simplex.BigInt.one };
        };
        defer rhs_r.deinit();
        try rs.addLe(terms, &rhs_r);
    }

    /// Exact infinite-precision `QF_LIA` incremental generalized GMI + FBBT + push/pop B&B solver
    /// with minimal Farkas IIS conflict extraction (zero `i128` overflow!).
    fn trySolveExactGmiBnb(self: *SmtSolver) Error!WarmSimplexOutcome {
        // Verify cached depth-0 prefix still matches `lia_trail` identically (safe across user `pop` + re-assert):
        if (self.inc_exact_lia) |*rs| {
            var prefix_ok = (self.inc_exact_lia_l0_lits.items.len <= self.lia_trail.items.len);
            if (prefix_ok) {
                for (self.inc_exact_lia_l0_lits.items, 0..) |clit, idx| {
                    if (self.lia_trail.items[idx].level != 0 or self.lia_trail.items[idx].lit != clit) {
                        prefix_ok = false;
                        break;
                    }
                }
            }
            if (!prefix_ok) {
                rs.deinit();
                self.inc_exact_lia = null;
                self.inc_exact_lia_l0_lits.clearRetainingCapacity();
            }
        }
        if (self.inc_exact_lia == null) {
            self.inc_exact_lia = rat_simplex.RationalSimplex.init(self.allocator);
        }
        const rs = &self.inc_exact_lia.?;
        rs.ensureVars(self.lia_var_count);

        // Permanently assert any new level-0 root bounds onto `rs`:
        while (self.inc_exact_lia_l0_lits.items.len < self.lia_trail.items.len and
            self.lia_trail.items[self.inc_exact_lia_l0_lits.items.len].level == 0)
        {
            const idx = self.inc_exact_lia_l0_lits.items.len;
            try self.inc_exact_lia_l0_lits.ensureUnusedCapacity(self.allocator, 1);
            try self.addLiaTrailEntryToRatSimplex(rs, self.lia_trail.items[idx]);
            self.inc_exact_lia_l0_lits.appendAssumeCapacity(self.lia_trail.items[idx].lit);
        }

        // Push ONLY scoped / decision bounds (`level >= 1`) and pop unconditionally on exit:
        try rs.push();
        defer rs.pop();
        const l0_cnt = self.inc_exact_lia_l0_lits.items.len;
        for (self.lia_trail.items[l0_cnt..]) |entry| {
            try self.addLiaTrailEntryToRatSimplex(rs, entry);
        }

        const is_int = try self.allocator.alloc(bool, self.lia_var_count);
        defer if (self.lia_var_count > 0) self.allocator.free(is_int);
        @memset(is_int, true);

        var res = try rs.solveMixedIntegerIncremental(is_int, .{});
        defer res.deinit(self.allocator);
        switch (res) {
            .unknown => return .need_cut_solver,
            .unsat => |*core| {
                self.theory_conflict_buf.clearRetainingCapacity();
                for (core.orig_indices) |ci| {
                    if (ci < self.lia_trail.items.len) {
                        const neg_lit = sat.neg(self.lia_trail.items[ci].lit);
                        var dup = false;
                        for (self.theory_conflict_buf.items) |ex| if (ex == neg_lit) {
                            dup = true;
                            break;
                        };
                        if (!dup) try self.theory_conflict_buf.append(self.allocator, neg_lit);
                    }
                }
                if (self.theory_conflict_buf.items.len == 0) {
                    for (self.lia_trail.items) |entry| {
                        try self.theory_conflict_buf.append(self.allocator, sat.neg(entry.lit));
                    }
                }
                return .{ .conflict = self.theory_conflict_buf.items };
            },
            .sat => |*w| {
                var m: lia_mod.Model = .{ .allocator = self.allocator };
                errdefer m.deinit();
                for (0..self.lia_var_count) |vi| {
                    const v_i128: i128 = switch (w.values[vi].num) {
                        .small => |sv| sv,
                        .big => |bm| bm.toInt(i128) catch {
                            m.deinit();
                            return .need_cut_solver;
                        },
                    };
                    if (v_i128 != 0) {
                        try m.values.put(self.allocator, @intCast(vi), v_i128);
                    }
                }
                if (self.last_lia_model) |*old| old.deinit();
                self.last_lia_model = m;
                return .sat_integer;
            },
        }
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
        // 0. Bounded E-matching + Symbolic Range/Array Critical-Index instantiation over active EUF classes.
        if (self.quant.hasAxioms() and self.quant_rounds < self.quant.max_rounds) {
            var matches: std.ArrayList(quant_mod.MatchBinding) = .empty;
            defer {
                for (matches.items) |m| self.allocator.free(m.subst);
                matches.deinit(self.allocator);
            }
            try self.quant.findNewMatches(sat_solver, &self.euf, &matches);
            var backed_up_in_range = false;
            if (matches.items.len == 0) {
                backed_up_in_range = try self.collectRangeCriticalMatches(sat_solver, &matches);
            }
            if (matches.items.len > 0 or backed_up_in_range) {
                if (matches.items.len > 0) self.quant_rounds += 1;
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
                            const sort_spec = self.arrays.sortInfo(r.sort_id).spec;
                            const sel = r.select_rec;
                            // `v1.5` `AbvMemorySolver` EUF Store-Chain Fast-Forwarding:
                            // Walk across arbitrarily deep store chains (`64+` buffers!) in ONE pass,
                            // skipping bit-blasted `st.idx == sel.idx` comparators for every store proven
                            // root-disjoint from `sel.idx`!
                            var premises: std.ArrayList(sat.Lit) = .empty;
                            defer premises.deinit(self.allocator);

                            var cur_st = r.store_rec;
                            if (sel.arr != cur_st.term) {
                                try premises.append(self.allocator, sat.neg(try self.mkEufEq(sel.arr, cur_st.term)));
                            }

                            var chain_hops: usize = 0;
                            while (chain_hops < 4096) : (chain_hops += 1) {
                                if (self.areSyntacticallyIdenticalArrayIndices(sort_spec, cur_st.idx, sel.idx)) {
                                    const eq_val = try self.mkEufEq(sel.term, cur_st.val);
                                    try premises.append(self.allocator, eq_val);
                                    try sat_solver.addClause(premises.items);
                                    break;
                                }
                                if (self.areSyntacticallyDistinctArrayIndices(sort_spec, cur_st.idx, sel.idx)) {
                                    if (self.findStoreInEufClass(r.sort_id, cur_st.base)) |prev_st| {
                                        if (cur_st.base != prev_st.term) {
                                            try premises.append(self.allocator, sat.neg(try self.mkEufEq(cur_st.base, prev_st.term)));
                                        }
                                        const skip_key = (@as(u64, prev_st.term) << 32) | @as(u64, sel.term);
                                        try self.arrays.row_emitted.put(self.allocator, skip_key, {});
                                        cur_st = prev_st;
                                        continue;
                                    }
                                    // Reached root base array without a single aliasing store!
                                    const base_sel = try self.mkSelect(r.sort_id, cur_st.base, sel.idx);
                                    const eq_base = try self.mkEufEq(sel.term, base_sel);
                                    try premises.append(self.allocator, eq_base);
                                    try sat_solver.addClause(premises.items);
                                    break;
                                }

                                // Potential alias at `cur_st`: emit McCarthy RoW1 + RoW2 from `cur_st`!
                                const eq_idx = try self.mkEufEq(cur_st.idx, sel.idx);
                                const eq_val = try self.mkEufEq(sel.term, cur_st.val);
                                const mark_len = premises.items.len;
                                try premises.append(self.allocator, sat.neg(eq_idx));
                                try premises.append(self.allocator, eq_val);
                                try sat_solver.addClause(premises.items);

                                premises.shrinkRetainingCapacity(mark_len);
                                const base_sel = try self.mkSelect(r.sort_id, cur_st.base, sel.idx);
                                const eq_base = try self.mkEufEq(sel.term, base_sel);
                                try premises.append(self.allocator, eq_idx);
                                try premises.append(self.allocator, eq_base);
                                try sat_solver.addClause(premises.items);
                                break;
                            }
                        },
                        .const_read => |cr| {
                            // `(select_arr == arr_term) => (select(select_arr, j) == default_val)`
                            const eq_val = try self.mkEufEq(cr.select_term, cr.default_val);
                            if (cr.select_arr == cr.arr_term) {
                                try sat_solver.addUnit(eq_val);
                            } else {
                                const eq_arr = try self.mkEufEq(cr.select_arr, cr.arr_term);
                                try sat_solver.addBinary(sat.neg(eq_arr), eq_val);
                            }
                        },
                        .map_read => |mr| {
                            const mp = mr.map_rec;
                            const sel = mr.select_rec;
                            const res_info = self.arrays.sortInfo(mp.res_sort);
                            const s0 = try self.mkSelect(mp.arg0_sort, mp.arg0, sel.idx);
                            const s1 = if (mp.arity >= 2) try self.mkSelect(mp.arg1_sort, mp.arg1, sel.idx) else 0;
                            const mapped_val = try self.applyMapOpToElems(mp.op, mp.arity, res_info.spec, s0, s1);
                            const eq_val = try self.mkEufEq(sel.term, mapped_val);
                            if (sel.arr == mp.term) {
                                try sat_solver.addUnit(eq_val);
                            } else {
                                const eq_arr = try self.mkEufEq(sel.arr, mp.term);
                                try sat_solver.addBinary(sat.neg(eq_arr), eq_val);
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
                                .bv_prop => {
                                    const w: u8 = @intCast(info.spec.idx_param);
                                    const kp = self.bv_prop.bvVar(w) catch |err| return mapBvPropErr(err);
                                    try self.registerSharedBvPropTerm(k_euf, w, kp);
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

        // 0c. Nelson-Oppen EUF <-> QF_BV equality & disequality sharing (`QF_UFBV` / `QF_ABV`).
        if (self.shared_bv_terms.items.len >= 2) {
            var emitted_bv_bridge = false;
            for (0..self.shared_bv_terms.items.len) |i| {
                const ti = self.shared_bv_terms.items[i];
                for (i + 1..self.shared_bv_terms.items.len) |j| {
                    const tj = self.shared_bv_terms.items[j];
                    if (ti.bv_val.width != tj.bv_val.width) continue;
                    const euf_eq = self.euf.areEqual(ti.euf_term, tj.euf_term);
                    const bv_eq = self.bv.evalModel(sat_solver, ti.bv_val) == self.bv.evalModel(sat_solver, tj.bv_val);
                    if (euf_eq != bv_eq or self.eufEntailsDiseq(ti.euf_term, tj.euf_term)) {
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
                            const rel = if (!self.enable_proof_log) self.checkSharedBvSimpRel(ti.euf_term, tj.euf_term) else .unknown;
                            if (rel == .disjoint) {
                                try sat_solver.addUnit(sat.neg(eq_euf));
                            } else if (rel == .equal) {
                                try sat_solver.addUnit(eq_euf);
                            } else {
                                const eq_bv_aig = try self.bv.bvEq(ti.bv_val, tj.bv_val);
                                const eq_bv = try self.bv.aig.blastToSat(sat_solver, eq_bv_aig);
                                try sat_solver.addBinary(sat.neg(eq_euf), eq_bv);
                                try sat_solver.addBinary(eq_euf, sat.neg(eq_bv));
                            }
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

        // 0d. Incremental `1..128`-bit word-level `BvPropSolver` + Nelson-Oppen `QF_UFBV`/`QF_ABV` equality & disequality sharing!
        if (self.bv_prop_atoms.items.len > 0 or self.shared_bv_prop_terms.items.len >= 2) {
            // Direction 1 (`EUF` -> `BvProp`): link EUF-equal AND EUF-disequal (direct or congruence-inferred) pairs!
            if (self.shared_bv_prop_terms.items.len >= 2) {
                var linked_any = false;
                for (0..self.shared_bv_prop_terms.items.len) |i| {
                    const ti = self.shared_bv_prop_terms.items[i];
                    for (i + 1..self.shared_bv_prop_terms.items.len) |j| {
                        const tj = self.shared_bv_prop_terms.items[j];
                        if (ti.width != tj.width) continue;
                        if (!self.euf.areEqual(ti.euf_term, tj.euf_term) and !self.eufEntailsDiseq(ti.euf_term, tj.euf_term)) continue;
                        const key = pairKey(ti.euf_term, tj.euf_term);
                        if (self.bv_prop_eq_linked.contains(key)) continue;
                        if (!linked_any) {
                            sat_solver.backtrack(0);
                            self.backtrack(0);
                            linked_any = true;
                        }
                        const saved_scopes = sat_solver.scope_lits.items.len;
                        sat_solver.scope_lits.items.len = 0;
                        defer sat_solver.scope_lits.items.len = saved_scopes;
                        const eq_euf = try self.mkEufEq(ti.euf_term, tj.euf_term);
                        const eq_node = self.bv_prop.bvEq(ti.node, tj.node) catch |err| return mapBvPropErr(err);
                        const eq_bv_lit = try self.mkBvPropPred(eq_node);
                        try sat_solver.addBinary(sat.neg(eq_euf), eq_bv_lit);
                        try sat_solver.addBinary(eq_euf, sat.neg(eq_bv_lit));
                        try self.bv_prop_eq_linked.put(self.allocator, key, {});
                    }
                }
                if (linked_any) {
                    try self.syncVarTables();
                    return .recheck;
                }
            }

            if (self.bv_prop_atoms.items.len > 0) {
                var active_nodes: std.ArrayList(BvPropNodeId) = .empty;
                defer active_nodes.deinit(self.allocator);
                var active_lits: std.ArrayList(sat.Lit) = .empty;
                defer active_lits.deinit(self.allocator);

                for (self.bv_prop_atoms.items) |wa| {
                    const lv = sat_solver.litVal(wa.pos_lit);
                    if (lv == .true_) {
                        try active_nodes.append(self.allocator, wa.prop_node);
                        try active_lits.append(self.allocator, wa.pos_lit);
                    } else if (lv == .false_) {
                        try active_nodes.append(self.allocator, wa.neg_prop_node);
                        try active_lits.append(self.allocator, sat.neg(wa.pos_lit));
                    }
                }

                if (active_nodes.items.len > 0) {
                    var pres = self.bv_prop.solveAssuming(active_nodes.items) catch |err| return mapBvPropErr(err);
                    if (pres == .unknown) {
                        pres = try bv_simp_mod.solveBvPropWordFallback(self.allocator, &self.bv_prop, active_nodes.items);
                    }
                    switch (pres) {
                        .sat => |wm| {
                            if (self.last_bv_prop_model) |old_wm| {
                                if (old_wm.len > 0) self.allocator.free(old_wm);
                            }
                            self.last_bv_prop_model = wm;
                        },
                        .unknown => {
                            self.bv_prop_incomplete = true;
                        },
                        .unsat => {
                            // Greedy assumption-core minimization via fast fixpoint propagation when compact:
                            self.theory_conflict_buf.clearRetainingCapacity();
                            if (active_nodes.items.len <= 24) {
                                var keep = try self.allocator.alloc(bool, active_nodes.items.len);
                                defer self.allocator.free(keep);
                                @memset(keep, true);
                                for (0..active_nodes.items.len) |drop_idx| {
                                    keep[drop_idx] = false;
                                    try self.bv_prop.push();
                                    for (active_nodes.items, 0..) |an, k| {
                                        if (keep[k]) (self.bv_prop.assertTrue(an) catch |err| return mapBvPropErr(err));
                                    }
                                    const still_conflict = !(try self.bv_prop.propagateFixpoint(24));
                                    self.bv_prop.pop();
                                    if (!still_conflict) keep[drop_idx] = true;
                                }
                                self.last_bv_prop_conflict_nodes.clearRetainingCapacity();
                                for (active_lits.items, 0..) |al, k| {
                                    if (keep[k]) {
                                        try self.theory_conflict_buf.append(self.allocator, sat.neg(al));
                                        try self.last_bv_prop_conflict_nodes.append(self.allocator, active_nodes.items[k]);
                                    }
                                }
                            } else {
                                self.last_bv_prop_conflict_nodes.clearRetainingCapacity();
                                try self.last_bv_prop_conflict_nodes.appendSlice(self.allocator, active_nodes.items);
                                for (active_lits.items) |al| {
                                    try self.theory_conflict_buf.append(self.allocator, sat.neg(al));
                                }
                            }
                            if (self.enable_proof_log and sat_solver.scope_lits.items.len == 0) {
                                const ccopy = try self.allocator.dupe(sat.Lit, self.theory_conflict_buf.items);
                                errdefer self.allocator.free(ccopy);
                                try sat_solver.orig_clauses_log.append(self.allocator, ccopy);
                            }
                            return .{ .conflict = self.theory_conflict_buf.items };
                        },
                    }
                }
            }

            // Nelson-Oppen Direction 2 (`BvProp` -> `EUF`): split any accidentally equal shared `BvProp` terms!
            if (self.shared_bv_prop_terms.items.len >= 2) {
                var emitted_split = false;
                for (0..self.shared_bv_prop_terms.items.len) |i| {
                    const ti = self.shared_bv_prop_terms.items[i];
                    for (i + 1..self.shared_bv_prop_terms.items.len) |j| {
                        const tj = self.shared_bv_prop_terms.items[j];
                        if (ti.width != tj.width) continue;
                        if (self.euf.areEqual(ti.euf_term, tj.euf_term)) continue;
                        const vi = try self.evalBvPropModel(ti.node);
                        const vj = try self.evalBvPropModel(tj.node);
                        if (vi == vj) {
                            const key = pairKey(ti.euf_term, tj.euf_term);
                            if (!self.bv_prop_eq_linked.contains(key)) {
                                if (!emitted_split) {
                                    sat_solver.backtrack(0);
                                    self.backtrack(0);
                                    emitted_split = true;
                                }
                                const saved_scopes = sat_solver.scope_lits.items.len;
                                sat_solver.scope_lits.items.len = 0;
                                defer sat_solver.scope_lits.items.len = saved_scopes;
                                const eq_euf = try self.mkEufEq(ti.euf_term, tj.euf_term);
                                const eq_node = self.bv_prop.bvEq(ti.node, tj.node) catch |err| return mapBvPropErr(err);
                                const eq_bv_lit = try self.mkBvPropPred(eq_node);
                                try sat_solver.addBinary(sat.neg(eq_euf), eq_bv_lit);
                                try sat_solver.addBinary(eq_euf, sat.neg(eq_bv_lit));
                                try self.bv_prop_eq_linked.put(self.allocator, key, {});
                            }
                        }
                    }
                }
                if (emitted_split) {
                    try self.syncVarTables();
                    return .recheck;
                }
            }
        }

        if (self.lia_trail.items.len == 0 and self.shared_int_terms.items.len == 0 and
            self.bv_lia_bridges.items.len == 0 and !self.strings.hasStrings())
        {
            return self.runMbqiFinalCheck(sat_solver);
        }

        const has_nontrivial_euf = (self.euf.app_terms.items.len > 0 or self.euf_atoms.items.len > 0);
        if (self.enable_inc_simplex and (!has_nontrivial_euf or self.shared_int_terms.items.len == 0) and
            self.bv_lia_bridges.items.len == 0 and !self.strings.hasStrings())
        {
            switch (try self.trySolveWarmSimplex(sat_solver)) {
                .conflict => |clits| return .{ .conflict = clits },
                .sat_integer => return self.runMbqiFinalCheck(sat_solver),
                .need_cut_solver => {
                    if (self.enable_exact_gmi_bnb and !self.enable_proof_log) {
                        switch (try self.trySolveExactGmiBnb()) {
                            .conflict => |clits| return .{ .conflict = clits },
                            .sat_integer => return self.runMbqiFinalCheck(sat_solver),
                            .need_cut_solver => {},
                        }
                    }
                },
            }
        }

        // Build LIA system: active LIA assertions + all EUF-entailed equalities between shared Int terms
        // + bidirectional word-level `BvPropSolver` <-> `LiaSolver` (`bv2nat` / `int2bv`) reduced-product bounds!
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

        const n_bridges = self.bv_lia_bridges.items.len;
        const pure_lia_base: u32 = @intCast(solver.ineqs.items.len);

        var bv_active_nodes: std.ArrayList(BvPropNodeId) = .empty;
        defer bv_active_nodes.deinit(self.allocator);
        var bv_active_lits: std.ArrayList(sat.Lit) = .empty;
        defer bv_active_lits.deinit(self.allocator);
        var bridge_lia_lits: std.ArrayList(sat.Lit) = .empty;
        defer bridge_lia_lits.deinit(self.allocator);

        var bridge_lia_lo: []i128 = &.{};
        defer if (bridge_lia_lo.len > 0) self.allocator.free(bridge_lia_lo);
        var bridge_lia_hi: []i128 = &.{};
        defer if (bridge_lia_hi.len > 0) self.allocator.free(bridge_lia_hi);
        var bridge_abs: []BvAbsVal = &.{};
        defer if (bridge_abs.len > 0) self.allocator.free(bridge_abs);

        if (n_bridges > 0) {
            bridge_lia_lo = try self.allocator.alloc(i128, n_bridges);
            bridge_lia_hi = try self.allocator.alloc(i128, n_bridges);
            bridge_abs = try self.allocator.alloc(BvAbsVal, n_bridges);

            for (self.bv_prop_atoms.items) |wa| {
                const lv = sat_solver.litVal(wa.pos_lit);
                if (lv == .true_) {
                    try bv_active_nodes.append(self.allocator, wa.prop_node);
                    try bv_active_lits.append(self.allocator, wa.pos_lit);
                } else if (lv == .false_) {
                    try bv_active_nodes.append(self.allocator, wa.neg_prop_node);
                    try bv_active_lits.append(self.allocator, sat.neg(wa.pos_lit));
                }
            }

            // Collect tightest active unit LIA bounds `[lo, hi]` on bridged variables (`LIA` -> `BvProp`):
            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                var lo_b: i128 = 0;
                var hi_b: i128 = if (br.width <= 126) (@as(i128, 1) << @intCast(br.width)) - 1 else std.math.maxInt(i128);
                var lo_lit: ?sat.Lit = null;
                var hi_lit: ?sat.Lit = null;
                for (self.lia_trail.items) |entry| {
                    const at = self.lia_atoms.items[entry.atom_idx];
                    if (at.terms.len != 1 or at.terms[0].var_id != br.lia_var) continue;
                    const c_eff: i128 = if (!entry.negated) at.terms[0].coeff else (expr.checkedSub(0, at.terms[0].coeff) orelse continue);
                    const rhs_eff: i128 = if (!entry.negated)
                        at.rhs
                    else
                        (expr.checkedSub(expr.checkedSub(0, at.rhs) orelse continue, 1) orelse continue);
                    if (c_eff > 0) {
                        if (expr.floorDiv(rhs_eff, c_eff)) |ub| {
                            if (ub < hi_b or hi_lit == null) {
                                if (ub <= hi_b) {
                                    hi_b = ub;
                                    hi_lit = entry.lit;
                                }
                            }
                        }
                    } else if (c_eff < 0) {
                        const abs_c = expr.checkedSub(0, c_eff) orelse continue;
                        if (expr.floorDiv(rhs_eff, abs_c)) |neg_lb| {
                            if (expr.checkedSub(0, neg_lb)) |lb| {
                                if (lb > lo_b or lo_lit == null) {
                                    if (lb >= lo_b) {
                                        lo_b = lb;
                                        lo_lit = entry.lit;
                                    }
                                }
                            }
                        }
                    }
                }
                bridge_lia_lo[bi] = lo_b;
                bridge_lia_hi[bi] = hi_b;
                if (lo_lit) |ll| try bridge_lia_lits.append(self.allocator, ll);
                if (hi_lit) |hl| try bridge_lia_lits.append(self.allocator, hl);
            }

            // Run reduced-product fixpoint (`BvProp` + `LIA` bounds) and export `[lo, hi]` + `low_mod` to `LiaSolver`!
            try self.bv_prop.push();
            var pushed_bvp = true;
            defer if (pushed_bvp) self.bv_prop.pop();

            for (bv_active_nodes.items) |an| {
                self.bv_prop.assertTrue(an) catch |err| return mapBvPropErr(err);
            }
            var dom_ok = true;
            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                const nat_dom = BvAbsVal.fromNatBounds(br.width, bridge_lia_lo[bi], bridge_lia_hi[bi]);
                if (!(self.bv_prop.assumeAbsVal(br.bv_node, nat_dom) catch |err| return mapBvPropErr(err))) {
                    dom_ok = false;
                    break;
                }
            }
            if (dom_ok) {
                dom_ok = self.bv_prop.propagateFixpoint(24) catch |err| return mapBvPropErr(err);
            }
            if (!dom_ok) {
                pushed_bvp = false;
                self.bv_prop.pop();
                return .{ .conflict = try self.buildBridgeConflictClause(sat_solver, bv_active_lits.items, bridge_lia_lits.items) };
            }

            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                bridge_abs[bi] = self.bv_prop.getAbsVal(br.bv_node);
                if (bridge_abs[bi].toNatBridgeBounds()) |nb| {
                    try solver.addGe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, nb.lo);
                    try solver.addLe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, nb.hi);
                    if (nb.low_mod >= 2) {
                        try solver.addDivisible(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, -nb.low_rem, nb.low_mod);
                    }
                }
            }
            pushed_bvp = false;
            self.bv_prop.pop();
        }

        const total_with_bridge: u32 = @intCast(solver.ineqs.items.len + solver.divs.items.len * 2);
        var res = try solver.solve();
        switch (res) {
            .unsat => |*cert| {
                defer cert.deinit(self.allocator);
                const used_bridge = if (n_bridges > 0)
                    try certUsesIndexAtOrAbove(self.allocator, cert, pure_lia_base, total_with_bridge)
                else
                    false;
                try self.extractMinimalLiaConflict(cert, n_lia_trail, shared_eqs.items);
                if (used_bridge) {
                    try self.appendUniqueNegatedLits(bv_active_lits.items);
                    try self.appendUniqueNegatedLits(bridge_lia_lits.items);
                    if (self.enable_proof_log and sat_solver.scope_lits.items.len == 0) {
                        const ccopy = try self.allocator.dupe(sat.Lit, self.theory_conflict_buf.items);
                        errdefer self.allocator.free(ccopy);
                        try sat_solver.orig_clauses_log.append(self.allocator, ccopy);
                    }
                } else if (self.enable_proof_log) {
                    try self.recordLiaConflictWithProof(sat_solver, cert, n_lia_trail, shared_eqs.items);
                }
                return .{ .conflict = self.theory_conflict_buf.items };
            },
            .sat => |model| {
                var lia_model = model;
                var owns_lia_model = true;
                errdefer if (owns_lia_model) lia_model.deinit();

                if (n_bridges > 0) {
                    const bridge_act = try self.reconcileBvLiaWitness(
                        sat_solver,
                        &solver,
                        &lia_model,
                        &owns_lia_model,
                        bv_active_nodes.items,
                        bv_active_lits.items,
                        bridge_lia_lo,
                        bridge_lia_hi,
                        bridge_lia_lits.items,
                        bridge_abs,
                    );
                    if (bridge_act) |act| {
                        if (owns_lia_model) {
                            lia_model.deinit();
                            owns_lia_model = false;
                        }
                        return act;
                    }
                }

                if (owns_lia_model) {
                    if (self.last_lia_model) |*old| old.deinit();
                    self.last_lia_model = lia_model;
                    owns_lia_model = false;
                }
            },
        }

        // Nelson-Oppen Direction 2 (LIA -> EUF): model-based equality sharing + splitting-on-demand.
        const need_full_no = self.euf.app_terms.items.len > 0 or
            self.arrays.sorts.items.len > 0 or
            self.datatypes.hasDatatypes() or
            self.strings.hasStrings() or
            self.quant.hasAxioms() or
            self.mbqi.hasAxioms();
        if (self.shared_int_terms.items.len >= 2 and (need_full_no or self.euf.diseqs.items.len > 0)) {
            const cur_model = &self.last_lia_model.?;
            for (0..self.shared_int_terms.items.len) |i| {
                const ti = self.shared_int_terms.items[i];
                for (i + 1..self.shared_int_terms.items.len) |j| {
                    const tj = self.shared_int_terms.items[j];
                    if (self.euf.areEqual(ti.euf_term, tj.euf_term)) continue;
                    if (cur_model.get(ti.lia_var) != cur_model.get(tj.lia_var)) continue;
                    if (!need_full_no and !self.euf.hasActiveDiseqBetween(ti.euf_term, tj.euf_term)) continue;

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

        // Theory of Strings & Regular Expressions (`QF_S` / `QF_SLIA`) check & model construction!
        if (self.strings.hasStrings()) {
            const lm_ptr: ?*const lia_mod.Model = if (self.last_lia_model) |*m| m else null;
            const sres = try self.strings.checkAndBuildModel(self, sat_solver, &self.euf, lm_ptr);
            switch (sres) {
                .ok => {},
                .need_len_bridge => |br| {
                    const lv_a = self.strings.lenVarOf(br.a).?;
                    const lv_b = self.strings.lenVarOf(br.b).?;
                    sat_solver.backtrack(0);
                    self.backtrack(0);
                    const saved_scopes = sat_solver.scope_lits.items.len;
                    sat_solver.scope_lits.items.len = 0;
                    defer sat_solver.scope_lits.items.len = saved_scopes;
                    const eq_ab = try self.mkEufEq(br.a, br.b);
                    const eq_len = try self.mkLiaEq(&.{
                        .{ .var_id = lv_a, .coeff = 1 },
                        .{ .var_id = lv_b, .coeff = -1 },
                    }, 0);
                    try sat_solver.addBinary(sat.neg(eq_ab), eq_len);
                    try self.syncVarTables();
                    return .recheck;
                },
                .add_lemma => |raw_lits| {
                    const copy = try self.allocator.dupe(sat.Lit, raw_lits);
                    defer self.allocator.free(copy);
                    sat_solver.backtrack(0);
                    self.backtrack(0);
                    const saved_scopes = sat_solver.scope_lits.items.len;
                    sat_solver.scope_lits.items.len = 0;
                    defer sat_solver.scope_lits.items.len = saved_scopes;
                    try sat_solver.addClause(copy);
                    try self.syncVarTables();
                    return .recheck;
                },
            }
        }

        return self.runMbqiFinalCheck(sat_solver);
    }

    fn runMbqiFinalCheck(self: *SmtSolver, sat_solver: *SatSolver) Error!sat.TheoryAction {
        if (!self.mbqi.hasAxioms()) return .ok;
        return switch (try self.mbqi.checkModelAndInstantiate(self, sat_solver)) {
            .verified_sat => .ok,
            .instantiated => .recheck,
            .budget_exhausted => blk: {
                self.mbqi_incomplete = true;
                break :blk .ok;
            },
        };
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

        const saved_lock = sat_solver.lock_orig_clauses;
        sat_solver.lock_orig_clauses = true;
        defer sat_solver.lock_orig_clauses = saved_lock;
        try sat_solver.addBinary(sat.neg(e_lit), le_lit);
        try sat_solver.addBinary(sat.neg(e_lit), ge_lit);
        try sat_solver.addTernary(e_lit, sat.neg(le_lit), sat.neg(ge_lit));
        try self.syncVarTables();
        return .recheck;
    }

    fn ensureTermHasSharedInt(self: *SmtSolver, t: TermId) Error!u32 {
        if (self.euf_to_lia_var.get(t)) |lv| return lv;
        const rep = self.euf.find(t);
        for (self.shared_int_terms.items) |si| {
            if (self.euf.find(si.euf_term) == rep) {
                try self.registerSharedIntTerm(t, si.lia_var);
                return si.lia_var;
            }
        }
        const nv = try self.newIntVar();
        try self.registerSharedIntTerm(t, nv);
        return nv;
    }

    fn shiftIntEufTerm(self: *SmtSolver, base_term: TermId, offset: i128) Error!TermId {
        if (offset == 0) return base_term;
        if (self.euf_to_int_const.get(base_term)) |c| {
            const sum = expr.checkedAdd(c, offset) orelse return error.Overflow;
            return self.ensureIntConstEufTerm(sum);
        }
        const base_lv = try self.ensureTermHasSharedInt(base_term);
        const res_lv = try self.newIntVar();
        const eq_lit = try self.mkLiaEq(&.{
            .{ .var_id = res_lv, .coeff = 1 },
            .{ .var_id = base_lv, .coeff = -1 },
        }, offset);
        try self.sat.addUnit(eq_lit);
        const res_et = try self.mkEufConst(self.newFuncSymbol());
        try self.registerSharedIntTerm(res_et, res_lv);
        return res_et;
    }

    fn appendUniqueTerm(allocator: Allocator, list: *std.ArrayList(TermId), euf: *const EufSolver, t: TermId) Allocator.Error!void {
        const rep = euf.find(t);
        for (list.items) |ex| {
            if (euf.find(ex) == rep) return;
        }
        try list.append(allocator, rep);
    }

    /// Symbolic Critical-Index & Range-Boundary Quantifier Instantiation:
    /// For active `forall` axioms with `lo <= i < hi` bounds or `select(a, i + c)` array reads,
    /// instantiates `i` symbolically at boundary terms (`lo`, `hi - 1`) and critical array
    /// `store`/`select` indices (`k - c`) — refuting symbolic range/store/const-array/map hazards
    /// in 1 round regardless of domain size (`hi = 10^18`)!
    fn collectRangeCriticalMatches(
        self: *SmtSolver,
        sat_solver: *SatSolver,
        out_bindings: *std.ArrayList(quant_mod.MatchBinding),
    ) Error!bool {
        if (self.quant.total_instances >= self.quant.max_instances) return false;

        var active_axs: std.ArrayList(u32) = .empty;
        defer active_axs.deinit(self.allocator);
        const cur_stores = self.arrays.stores.items.len;
        for (self.quant.axioms.items, 0..) |ax, idx| {
            if (sat_solver.litVal(ax.guard_lit) != .true_) continue;
            if (ax.num_vars == 0 or ax.num_vars > 4) continue;
            if (ax.range_bounds.len == 0 and ax.array_accesses.len == 0) continue;
            if (ax.range_seeded and (ax.array_accesses.len == 0 or ax.seeded_stores == cur_stores)) continue;
            try active_axs.append(self.allocator, @intCast(idx));
        }
        if (active_axs.items.len == 0) return false;

        // Snapshot current stores/selects count and prepare level-0 term creation if needed:
        var backed_up_root = false;
        const saved_scopes = sat_solver.scope_lits.items.len;
        defer if (backed_up_root) {
            sat_solver.scope_lits.items.len = saved_scopes;
        };

        for (active_axs.items) |ax_idx| {
            if (self.quant.total_instances >= self.quant.max_instances) break;
            if (!backed_up_root) {
                sat_solver.backtrack(0);
                self.backtrack(0);
                sat_solver.scope_lits.items.len = 0;
                backed_up_root = true;
            }
            const ax_ptr = &self.quant.axioms.items[ax_idx];
            ax_ptr.range_seeded = true;
            ax_ptr.seeded_stores = cur_stores;
            const ax = ax_ptr.*;

            var var_cands = try self.allocator.alloc(std.ArrayList(TermId), ax.num_vars);
            defer {
                for (var_cands) |*vc| vc.deinit(self.allocator);
                self.allocator.free(var_cands);
            }
            for (var_cands) |*vc| vc.* = .empty;

            const empty_subst: [0]TermId = .{};
            // 1. Symbolic range boundary candidates (`lo - offset`, `hi - 1 - offset`):
            for (ax.range_bounds) |rb| {
                if (rb.bvar >= ax.num_vars or var_cands[rb.bvar].items.len >= 8) continue;
                const base_t = try self.instantiatePatTerm(rb.base_pat, &empty_subst);
                const shifted = try self.shiftIntEufTerm(base_t, rb.offset);
                try appendUniqueTerm(self.allocator, &var_cands[rb.bvar], &self.euf, shifted);
            }

            // 2. Symbolic `store` & `select` critical indices (`idx - idx_offset`) on matching array sorts:
            for (ax.array_accesses) |aa| {
                if (aa.bvar >= ax.num_vars or var_cands[aa.bvar].items.len >= 12) continue;
                const info = self.arrays.sortInfo(aa.sort_id);
                for (self.arrays.stores.items) |st| {
                    if (st.sort_id != aa.sort_id) continue;
                    if (var_cands[aa.bvar].items.len >= 12) break;
                    const cand_t = if (info.spec.idx_kind == .int)
                        try self.shiftIntEufTerm(st.idx, -aa.idx_offset)
                    else if (aa.idx_offset == 0)
                        st.idx
                    else
                        continue;
                    try appendUniqueTerm(self.allocator, &var_cands[aa.bvar], &self.euf, cand_t);
                }
                for (self.arrays.selects.items) |sr| {
                    if (sr.sort_id != aa.sort_id) continue;
                    if (var_cands[aa.bvar].items.len >= 12) break;
                    const cand_t = if (info.spec.idx_kind == .int)
                        try self.shiftIntEufTerm(sr.idx, -aa.idx_offset)
                    else if (aa.idx_offset == 0)
                        sr.idx
                    else
                        continue;
                    try appendUniqueTerm(self.allocator, &var_cands[aa.bvar], &self.euf, cand_t);
                }
            }

            var all_nonempty = true;
            for (0..ax.num_vars) |v| {
                if (var_cands[v].items.len == 0) {
                    all_nonempty = false;
                    break;
                }
            }
            if (!all_nonempty) continue;

            const subst = try self.allocator.alloc(TermId, ax.num_vars);
            defer self.allocator.free(subst);
            var emitted_for_ax: usize = 0;
            try self.emitRangeCartesian(ax_idx, 0, var_cands, subst, &emitted_for_ax, out_bindings);
        }
        if (backed_up_root) {
            try self.syncVarTables();
        }
        return backed_up_root;
    }

    fn emitRangeCartesian(
        self: *SmtSolver,
        ax_idx: u32,
        pos: usize,
        var_cands: []const std.ArrayList(TermId),
        subst: []TermId,
        emitted_for_ax: *usize,
        out_bindings: *std.ArrayList(quant_mod.MatchBinding),
    ) Allocator.Error!void {
        if (emitted_for_ax.* >= 16 or self.quant.total_instances >= self.quant.max_instances) return;
        if (pos == subst.len) {
            const h = quant_mod.hashBinding(ax_idx, subst);
            if (self.quant.seen_hashes.contains(h) or self.quant.seen_range_hashes.contains(h)) return;
            try self.quant.seen_range_hashes.put(self.allocator, h, {});
            try self.quant.seen_hashes.put(self.allocator, h, {});
            const copy = try self.allocator.dupe(TermId, subst);
            errdefer self.allocator.free(copy);
            try out_bindings.append(self.allocator, .{ .axiom_idx = ax_idx, .subst = copy });
            self.quant.total_instances += 1;
            self.quant.stats.range_instantiations += 1;
            emitted_for_ax.* += 1;
            return;
        }
        for (var_cands[pos].items) |ct| {
            if (emitted_for_ax.* >= 16 or self.quant.total_instances >= self.quant.max_instances) break;
            subst[pos] = ct;
            try self.emitRangeCartesian(ax_idx, pos + 1, var_cands, subst, emitted_for_ax, out_bindings);
        }
    }

    fn addPatIntLinear(
        self: *SmtSolver,
        pid: quant_mod.PatTermId,
        subst: []const TermId,
        scale: i128,
        terms: *std.ArrayList(lia_mod.Term),
        constant: *i128,
    ) Error!void {
        if (scale == 0) return;
        switch (self.quant.pat_terms.items[pid]) {
            .int_const => |c| {
                const prod = expr.checkedMul(c, scale) orelse return error.Overflow;
                constant.* = expr.checkedAdd(constant.*, prod) orelse return error.Overflow;
            },
            .int_add => |p| {
                try self.addPatIntLinear(p.lhs, subst, scale, terms, constant);
                try self.addPatIntLinear(p.rhs, subst, scale, terms, constant);
            },
            .int_sub => |p| {
                try self.addPatIntLinear(p.lhs, subst, scale, terms, constant);
                const neg_s = expr.checkedSub(0, scale) orelse return error.Overflow;
                try self.addPatIntLinear(p.rhs, subst, neg_s, terms, constant);
            },
            .int_mul_const => |m| {
                const next_s = expr.checkedMul(scale, m.coeff) orelse return error.Overflow;
                try self.addPatIntLinear(m.inner, subst, next_s, terms, constant);
            },
            else => {
                const et = try self.instantiatePatTerm(pid, subst);
                if (self.euf_to_int_const.get(et)) |c| {
                    const prod = expr.checkedMul(c, scale) orelse return error.Overflow;
                    constant.* = expr.checkedAdd(constant.*, prod) orelse return error.Overflow;
                    return;
                }
                const lv = try self.ensureTermHasSharedInt(et);
                for (terms.items) |*tm| {
                    if (tm.var_id == lv) {
                        tm.coeff = expr.checkedAdd(tm.coeff, scale) orelse return error.Overflow;
                        return;
                    }
                }
                try terms.append(self.allocator, .{ .var_id = lv, .coeff = scale });
            },
        }
    }

    fn isPatIntExpr(self: *const SmtSolver, pid: quant_mod.PatTermId) bool {
        return switch (self.quant.pat_terms.items[pid]) {
            .int_const, .int_add, .int_sub, .int_mul_const => true,
            else => false,
        };
    }

    fn instantiatePatTerm(self: *SmtSolver, pid: quant_mod.PatTermId, subst: []const TermId) Error!TermId {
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
            .array_select => |s| blk: {
                const arr_t = try self.instantiatePatTerm(s.arr, subst);
                const idx_t = try self.instantiatePatTerm(s.idx, subst);
                break :blk try self.mkSelect(s.sort_id, arr_t, idx_t);
            },
            .array_store => |st| blk: {
                const arr_t = try self.instantiatePatTerm(st.arr, subst);
                const idx_t = try self.instantiatePatTerm(st.idx, subst);
                const val_t = try self.instantiatePatTerm(st.val, subst);
                break :blk try self.mkStore(st.sort_id, arr_t, idx_t, val_t);
            },
            .int_const => |c| try self.ensureIntConstEufTerm(c),
            .int_add, .int_sub, .int_mul_const => blk: {
                var terms: std.ArrayList(lia_mod.Term) = .empty;
                defer terms.deinit(self.allocator);
                var constant: i128 = 0;
                try self.addPatIntLinear(pid, subst, 1, &terms, &constant);
                var w: usize = 0;
                for (terms.items) |tm| {
                    if (tm.coeff != 0) {
                        terms.items[w] = tm;
                        w += 1;
                    }
                }
                terms.shrinkRetainingCapacity(w);
                if (terms.items.len == 0) {
                    break :blk try self.ensureIntConstEufTerm(constant);
                }
                const rv = try self.newIntVar();
                try terms.append(self.allocator, .{ .var_id = rv, .coeff = -1 });
                const neg_c = expr.checkedSub(0, constant) orelse return error.Overflow;
                const eq_lit = try self.mkLiaEq(terms.items, neg_c);
                try self.sat.addUnit(eq_lit);
                const et = try self.mkEufConst(self.newFuncSymbol());
                try self.registerSharedIntTerm(et, rv);
                break :blk et;
            },
        };
    }

    fn instantiatePatFormula(self: *SmtSolver, fid: quant_mod.PatFormulaId, subst: []const TermId) Error!sat.Lit {
        return switch (self.quant.pat_formulas.items[fid]) {
            .bool_const => |b| blk: {
                const t = try self.newBoolVar();
                try self.sat.addUnit(t);
                break :blk if (b) t else sat.neg(t);
            },
            .ground_lit => |gl| gl,
            .eq => |e| blk: {
                if (self.isPatIntExpr(e.lhs) or self.isPatIntExpr(e.rhs)) {
                    var terms: std.ArrayList(lia_mod.Term) = .empty;
                    defer terms.deinit(self.allocator);
                    var constant: i128 = 0;
                    try self.addPatIntLinear(e.lhs, subst, 1, &terms, &constant);
                    try self.addPatIntLinear(e.rhs, subst, -1, &terms, &constant);
                    const rhs = expr.checkedSub(0, constant) orelse return error.Overflow;
                    break :blk try self.mkLiaEq(terms.items, rhs);
                }
                break :blk try self.mkEufEq(try self.instantiatePatTerm(e.lhs, subst), try self.instantiatePatTerm(e.rhs, subst));
            },
            .neq => |e| blk: {
                if (self.isPatIntExpr(e.lhs) or self.isPatIntExpr(e.rhs)) {
                    var terms: std.ArrayList(lia_mod.Term) = .empty;
                    defer terms.deinit(self.allocator);
                    var constant: i128 = 0;
                    try self.addPatIntLinear(e.lhs, subst, 1, &terms, &constant);
                    try self.addPatIntLinear(e.rhs, subst, -1, &terms, &constant);
                    const rhs = expr.checkedSub(0, constant) orelse return error.Overflow;
                    break :blk sat.neg(try self.mkLiaEq(terms.items, rhs));
                }
                break :blk sat.neg(try self.mkEufEq(try self.instantiatePatTerm(e.lhs, subst), try self.instantiatePatTerm(e.rhs, subst)));
            },
            .int_le => |e| blk: {
                var terms: std.ArrayList(lia_mod.Term) = .empty;
                defer terms.deinit(self.allocator);
                var constant: i128 = 0;
                try self.addPatIntLinear(e.lhs, subst, 1, &terms, &constant);
                try self.addPatIntLinear(e.rhs, subst, -1, &terms, &constant);
                const rhs = expr.checkedSub(0, constant) orelse return error.Overflow;
                break :blk try self.mkLiaLe(terms.items, rhs);
            },
            .int_lt => |e| blk: {
                var terms: std.ArrayList(lia_mod.Term) = .empty;
                defer terms.deinit(self.allocator);
                var constant: i128 = 0;
                try self.addPatIntLinear(e.lhs, subst, 1, &terms, &constant);
                try self.addPatIntLinear(e.rhs, subst, -1, &terms, &constant);
                const rhs = expr.checkedSub(0, constant) orelse return error.Overflow;
                break :blk try self.mkLiaLt(terms.items, rhs);
            },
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

    fn appendUniqueNegatedLits(self: *SmtSolver, lits: []const sat.Lit) Allocator.Error!void {
        for (lits) |l| {
            const nl = sat.neg(l);
            var exists = false;
            for (self.theory_conflict_buf.items) |cur| {
                if (cur == nl) {
                    exists = true;
                    break;
                }
            }
            if (!exists) try self.theory_conflict_buf.append(self.allocator, nl);
        }
    }

    fn buildBridgeConflictClause(
        self: *SmtSolver,
        sat_solver: *SatSolver,
        bv_lits: []const sat.Lit,
        lia_lits: []const sat.Lit,
    ) Allocator.Error![]const sat.Lit {
        self.theory_conflict_buf.clearRetainingCapacity();
        try self.appendUniqueNegatedLits(bv_lits);
        try self.appendUniqueNegatedLits(lia_lits);
        if (self.enable_proof_log and sat_solver.scope_lits.items.len == 0) {
            const ccopy = try self.allocator.dupe(sat.Lit, self.theory_conflict_buf.items);
            errdefer self.allocator.free(ccopy);
            try sat_solver.orig_clauses_log.append(self.allocator, ccopy);
        }
        return self.theory_conflict_buf.items;
    }

    fn checkSharedBvPropCollisions(self: *SmtSolver, sat_solver: *SatSolver) Error!bool {
        if (self.shared_bv_prop_terms.items.len < 2) return false;
        var emitted_split = false;
        for (0..self.shared_bv_prop_terms.items.len) |i| {
            const ti = self.shared_bv_prop_terms.items[i];
            for (i + 1..self.shared_bv_prop_terms.items.len) |j| {
                const tj = self.shared_bv_prop_terms.items[j];
                if (ti.width != tj.width) continue;
                if (self.euf.areEqual(ti.euf_term, tj.euf_term)) continue;
                const vi = try self.evalBvPropModel(ti.node);
                const vj = try self.evalBvPropModel(tj.node);
                if (vi == vj) {
                    const key = pairKey(ti.euf_term, tj.euf_term);
                    if (!self.bv_prop_eq_linked.contains(key)) {
                        if (!emitted_split) {
                            sat_solver.backtrack(0);
                            self.backtrack(0);
                            emitted_split = true;
                        }
                        const saved_scopes = sat_solver.scope_lits.items.len;
                        sat_solver.scope_lits.items.len = 0;
                        defer sat_solver.scope_lits.items.len = saved_scopes;
                        const eq_euf = try self.mkEufEq(ti.euf_term, tj.euf_term);
                        const eq_node = self.bv_prop.bvEq(ti.node, tj.node) catch |err| return mapBvPropErr(err);
                        const eq_bv_lit = try self.mkBvPropPred(eq_node);
                        try sat_solver.addBinary(sat.neg(eq_euf), eq_bv_lit);
                        try sat_solver.addBinary(eq_euf, sat.neg(eq_bv_lit));
                        try self.bv_prop_eq_linked.put(self.allocator, key, {});
                    }
                }
            }
        }
        if (emitted_split) try self.syncVarTables();
        return emitted_split;
    }

    /// Reconciles `LiaSolver` integer candidates with `BvPropSolver` across `bv_lia_bridges`
    /// without bit-blasting via bidirectional witness handshaking + Known-Bits Gap / Nogood splitting.
    fn reconcileBvLiaWitness(
        self: *SmtSolver,
        sat_solver: *SatSolver,
        solver: *lia_mod.LiaSolver,
        lia_model: *lia_mod.Model,
        owns_lia_model: *bool,
        bv_active_nodes: []const BvPropNodeId,
        bv_active_lits: []const sat.Lit,
        bridge_lia_lo: []const i128,
        bridge_lia_hi: []const i128,
        bridge_lia_lits: []const sat.Lit,
        bridge_abs: []const BvAbsVal,
    ) Error!?sat.TheoryAction {
        const n_bridges = self.bv_lia_bridges.items.len;
        const cand_u = try self.allocator.alloc(u128, n_bridges);
        defer self.allocator.free(cand_u);

        for (self.bv_lia_bridges.items, 0..) |br, bi| {
            const iv = lia_model.get(br.lia_var);
            cand_u[bi] = @as(u128, @bitCast(iv)) & bv_prop_mod.widthMask128(br.width);
        }

        // 1. Forward Witness Handshake (`LIA` -> `BvProp`): check if `BvProp` accepts `cand_u`!
        {
            try self.bv_prop.push();
            defer self.bv_prop.pop();
            for (bv_active_nodes) |an| self.bv_prop.assertTrue(an) catch |err| return mapBvPropErr(err);
            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                const cn = self.bv_prop.bvConst(cand_u[bi], br.width) catch |err| return mapBvPropErr(err);
                const eq_n = self.bv_prop.bvEq(br.bv_node, cn) catch |err| return mapBvPropErr(err);
                self.bv_prop.assertTrue(eq_n) catch |err| return mapBvPropErr(err);
            }
            const pres = self.bv_prop.solve() catch |err| return mapBvPropErr(err);
            switch (pres) {
                .sat => |wm| {
                    if (self.last_bv_prop_model) |old_wm| {
                        if (old_wm.len > 0) self.allocator.free(old_wm);
                    }
                    self.last_bv_prop_model = wm;
                    if (try self.checkSharedBvPropCollisions(sat_solver)) return .recheck;
                    return null;
                },
                .unknown => {
                    self.bv_prop_incomplete = true;
                    return null;
                },
                .unsat => {},
            }
        }

        // 2. Reverse Witness Handshake (`BvProp` -> `LIA`): ask `BvProp` for a witness inside `[lia_lo, lia_hi]`!
        {
            try self.bv_prop.push();
            var pushed = true;
            defer if (pushed) self.bv_prop.pop();
            for (bv_active_nodes) |an| self.bv_prop.assertTrue(an) catch |err| return mapBvPropErr(err);
            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                const m = bv_prop_mod.widthMask128(br.width);
                const lo_u: u128 = if (bridge_lia_lo[bi] <= 0) 0 else @min(m, @as(u128, @intCast(bridge_lia_lo[bi])));
                const hi_u: u128 = if (bridge_lia_hi[bi] < 0) 0 else @min(m, @as(u128, @intCast(bridge_lia_hi[bi])));
                const lo_n = self.bv_prop.bvConst(lo_u, br.width) catch |err| return mapBvPropErr(err);
                const hi_n = self.bv_prop.bvConst(hi_u, br.width) catch |err| return mapBvPropErr(err);
                const ge_n = self.bv_prop.bvUle(lo_n, br.bv_node) catch |err| return mapBvPropErr(err);
                const le_n = self.bv_prop.bvUle(br.bv_node, hi_n) catch |err| return mapBvPropErr(err);
                self.bv_prop.assertTrue(ge_n) catch |err| return mapBvPropErr(err);
                self.bv_prop.assertTrue(le_n) catch |err| return mapBvPropErr(err);
            }
            const rev_res = self.bv_prop.solve() catch |err| return mapBvPropErr(err);
            pushed = false;
            self.bv_prop.pop();

            switch (rev_res) {
                .unsat => {
                    return .{ .conflict = try self.buildBridgeConflictClause(sat_solver, bv_active_lits, bridge_lia_lits) };
                },
                .unknown => {
                    self.bv_prop_incomplete = true;
                    return null;
                },
                .sat => |wm_cand| {
                    var owns_wm = true;
                    defer if (owns_wm and wm_cand.len > 0) self.allocator.free(wm_cand);

                    const mark_ineqs = solver.ineqs.items.len;
                    defer {
                        for (solver.ineqs.items[mark_ineqs..]) |row| solver.allocator.free(row.terms);
                        solver.ineqs.shrinkRetainingCapacity(mark_ineqs);
                    }
                    var can_pin_all = true;
                    for (self.bv_lia_bridges.items) |br| {
                        const wv = self.bv_prop.evalNodeZeroAlloc(wm_cand, br.bv_node);
                        if (wv > @as(u128, @intCast(std.math.maxInt(i128)))) {
                            can_pin_all = false;
                            break;
                        }
                        try solver.addEq(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, @intCast(wv));
                    }
                    if (can_pin_all) {
                        var rev_lia = try solver.solve();
                        switch (rev_lia) {
                            .sat => |lia_m2| {
                                var m2 = lia_m2;
                                var owns_m2 = true;
                                errdefer if (owns_m2) m2.deinit();

                                if (self.last_bv_prop_model) |old_wm| {
                                    if (old_wm.len > 0) self.allocator.free(old_wm);
                                }
                                self.last_bv_prop_model = wm_cand;
                                owns_wm = false;

                                if (owns_lia_model.*) {
                                    lia_model.deinit();
                                    owns_lia_model.* = false;
                                }
                                if (self.last_lia_model) |*old_lm| old_lm.deinit();
                                self.last_lia_model = m2;
                                owns_m2 = false;

                                if (try self.checkSharedBvPropCollisions(sat_solver)) return .recheck;
                                return null;
                            },
                            .unsat => |*c2| c2.deinit(self.allocator),
                        }
                    }
                },
            }
        }

        // 3. Disjoint Witness Refinement: emit Known-Bits Interval Gap Lemma (`maxCompatibleBelow` /
        //    `minCompatibleAbove`, jumping up to `2^k` incompatible integers in 1 step!) or exact
        //    word-level cross-theory nogood clause!
        var lemma_lits: std.ArrayList(sat.Lit) = .empty;
        defer lemma_lits.deinit(self.allocator);
        for (bv_active_lits) |al| try lemma_lits.append(self.allocator, sat.neg(al));

        sat_solver.backtrack(0);
        self.backtrack(0);
        const saved_scopes = sat_solver.scope_lits.items.len;
        sat_solver.scope_lits.items.len = 0;
        defer sat_solver.scope_lits.items.len = saved_scopes;

        for (self.bv_lia_bridges.items, 0..) |br, bi| {
            const abs = bridge_abs[bi];
            const u_val = cand_u[bi];
            if (!abs.empty and ((u_val & abs.known_zero) != 0 or (u_val & abs.known_one) != abs.known_one)) {
                if (bv_prop_mod.maxCompatibleBelow(u_val, abs.known_zero, abs.known_one, br.width)) |prev_v| {
                    if (prev_v <= @as(u128, @intCast(std.math.maxInt(i128)))) {
                        const le_lit = try self.mkLiaLe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, @intCast(prev_v));
                        try lemma_lits.append(self.allocator, le_lit);
                    }
                }
                if (bv_prop_mod.minCompatibleAbove(u_val, abs.known_zero, abs.known_one, br.width)) |next_v| {
                    if (next_v <= @as(u128, @intCast(std.math.maxInt(i128)))) {
                        const ge_lit = try self.mkLiaGe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, @intCast(next_v));
                        try lemma_lits.append(self.allocator, ge_lit);
                    }
                }
                if (self.enable_proof_log and saved_scopes == 0) {
                    const ccopy = try self.allocator.dupe(sat.Lit, lemma_lits.items);
                    errdefer self.allocator.free(ccopy);
                    try sat_solver.orig_clauses_log.append(self.allocator, ccopy);
                }
                try sat_solver.addClause(lemma_lits.items);
                try self.syncVarTables();
                return .recheck;
            }
        }

        // Check if any single bridge item `bi` alone conflicts with `bv_active_nodes` (unary exclusion!):
        var emitted_unary = false;
        if (n_bridges > 1) {
            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                const u_val = cand_u[bi];
                if (u_val > @as(u128, @intCast(std.math.maxInt(i128)))) continue;
                try self.bv_prop.push();
                for (bv_active_nodes) |an| self.bv_prop.assertTrue(an) catch |err| {
                    self.bv_prop.pop();
                    return mapBvPropErr(err);
                };
                const cn = self.bv_prop.bvConst(u_val, br.width) catch |err| {
                    self.bv_prop.pop();
                    return mapBvPropErr(err);
                };
                const eqn = self.bv_prop.bvEq(br.bv_node, cn) catch |err| {
                    self.bv_prop.pop();
                    return mapBvPropErr(err);
                };
                self.bv_prop.assertTrue(eqn) catch |err| {
                    self.bv_prop.pop();
                    return mapBvPropErr(err);
                };
                const sub_r = self.bv_prop.solve() catch |err| {
                    self.bv_prop.pop();
                    return mapBvPropErr(err);
                };
                self.bv_prop.pop();
                switch (sub_r) {
                    .sat => |swm| if (swm.len > 0) self.allocator.free(swm),
                    .unknown => {},
                    .unsat => {
                        const iv: i128 = @intCast(u_val);
                        if (iv > 0) {
                            const lt_lit = try self.mkLiaLe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, iv - 1);
                            try lemma_lits.append(self.allocator, lt_lit);
                        }
                        const max_u: i128 = if (br.width <= 126) (@as(i128, 1) << @intCast(br.width)) - 1 else std.math.maxInt(i128);
                        if (iv < max_u) {
                            const gt_lit = try self.mkLiaGe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, iv + 1);
                            try lemma_lits.append(self.allocator, gt_lit);
                        }
                        emitted_unary = true;
                        break;
                    },
                }
            }
        }

        if (!emitted_unary) {
            for (self.bv_lia_bridges.items, 0..) |br, bi| {
                const u_val = cand_u[bi];
                if (u_val > @as(u128, @intCast(std.math.maxInt(i128)))) continue;
                const iv: i128 = @intCast(u_val);
                if (iv > 0) {
                    const lt_lit = try self.mkLiaLe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, iv - 1);
                    try lemma_lits.append(self.allocator, lt_lit);
                }
                const max_u: i128 = if (br.width <= 126) (@as(i128, 1) << @intCast(br.width)) - 1 else std.math.maxInt(i128);
                if (iv < max_u) {
                    const gt_lit = try self.mkLiaGe(&.{.{ .var_id = br.lia_var, .coeff = 1 }}, iv + 1);
                    try lemma_lits.append(self.allocator, gt_lit);
                }
            }
        }

        if (self.enable_proof_log and saved_scopes == 0) {
            const ccopy = try self.allocator.dupe(sat.Lit, lemma_lits.items);
            errdefer self.allocator.free(ccopy);
            try sat_solver.orig_clauses_log.append(self.allocator, ccopy);
        }
        try sat_solver.addClause(lemma_lits.items);
        try self.syncVarTables();
        return .recheck;
    }
};

fn certUsesIndexAtOrAbove(
    allocator: Allocator,
    cert: *const proof.ProofCertificate,
    threshold: u32,
    total_with_bridge: u32,
) Allocator.Error!bool {
    switch (cert.*) {
        .farkas => |f| {
            for (f.multipliers) |fw| {
                if (fw.constraint_idx >= threshold) return true;
            }
            return false;
        },
        .presburger => |*p| {
            if (p.* == .div_direct) return true;
            var used: std.AutoHashMapUnmanaged(u32, void) = .empty;
            defer used.deinit(allocator);
            try collectPresburgerIndices(allocator, p, total_with_bridge, &used);
            var it = used.keyIterator();
            while (it.next()) |k| {
                if (k.* >= threshold) return true;
            }
            return false;
        },
        else => return false,
    }
}

/// Exact backward cone-of-influence extraction over a `PresburgerNode` proof DAG:
/// traces only the base constraints (`< total_base`) transitively used by the final
/// UNSAT leaf, ignoring unused speculative cutting planes or bound tightenings!
fn collectPresburgerIndices(
    allocator: Allocator,
    node: *const proof.PresburgerNode,
    total_base: u32,
    out: *std.AutoHashMapUnmanaged(u32, void),
) Allocator.Error!void {
    var needed: std.AutoHashMapUnmanaged(u32, void) = .empty;
    defer needed.deinit(allocator);
    try collectPresburgerCone(allocator, node, total_base, &needed);
    var it = needed.keyIterator();
    while (it.next()) |kptr| {
        if (kptr.* < total_base) try out.put(allocator, kptr.*, {});
    }
}

fn collectPresburgerCone(
    allocator: Allocator,
    node: *const proof.PresburgerNode,
    cur_limit: u32,
    needed: *std.AutoHashMapUnmanaged(u32, void),
) Allocator.Error!void {
    switch (node.*) {
        .farkas => |weights| {
            for (weights) |fw| try needed.put(allocator, fw.constraint_idx, {});
        },
        .div_direct => {},
        .steps => |s| {
            try needed.put(allocator, s.final_idx, {});
            try propagateStepsBackward(allocator, s.derived, cur_limit, needed);
        },
        .with_cuts => |wc| {
            const next_limit: u32 = cur_limit + @as(u32, @intCast(wc.derived.len));
            try collectPresburgerCone(allocator, wc.child, next_limit, needed);
            try propagateStepsBackward(allocator, wc.derived, cur_limit, needed);
        },
        .branch_split => |b| {
            var left_set: std.AutoHashMapUnmanaged(u32, void) = .empty;
            defer left_set.deinit(allocator);
            try collectPresburgerCone(allocator, b.left, cur_limit + 1, &left_set);
            _ = left_set.remove(cur_limit);
            var lit = left_set.keyIterator();
            while (lit.next()) |k| try needed.put(allocator, k.*, {});

            var right_set: std.AutoHashMapUnmanaged(u32, void) = .empty;
            defer right_set.deinit(allocator);
            try collectPresburgerCone(allocator, b.right, cur_limit + 1, &right_set);
            _ = right_set.remove(cur_limit);
            var rit = right_set.keyIterator();
            while (rit.next()) |k| try needed.put(allocator, k.*, {});
        },
    }
}

fn propagateStepsBackward(
    allocator: Allocator,
    steps: []const proof.CuttingPlaneStep,
    base_limit: u32,
    needed: *std.AutoHashMapUnmanaged(u32, void),
) Allocator.Error!void {
    var k: usize = steps.len;
    while (k > 0) {
        k -= 1;
        const step_cidx: u32 = base_limit + @as(u32, @intCast(k));
        if (!needed.remove(step_cidx)) continue;
        switch (steps[k]) {
            .farkas_combine => |weights| {
                for (weights) |fw| try needed.put(allocator, fw.constraint_idx, {});
            },
            .cg_round => |cg| {
                try needed.put(allocator, cg.source_idx, {});
            },
        }
    }
}

fn pairKey(a: TermId, b: TermId) u64 {
    const lo = @min(a, b);
    const hi = @max(a, b);
    return (@as(u64, lo) << 32) | @as(u64, hi);
}
