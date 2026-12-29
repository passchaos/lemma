const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const lia_mod = @import("lia.zig");
const bv_mod = @import("bv.zig");
const fp_mod = @import("fp.zig");
const proof = @import("proof.zig");
const expr = @import("expr.zig");
const proof_io = @import("proof_io.zig");
const quant_mod = @import("quant.zig");
const mbqi_mod = @import("mbqi.zig");
const arrays_mod = @import("arrays.zig");
const dt_mod = @import("datatypes.zig");
const str_mod = @import("strings.zig");
pub const QuantEngine = quant_mod.QuantEngine;
pub const MbqiEngine = mbqi_mod.MbqiEngine;
pub const ArraySolver = arrays_mod.ArraySolver;
pub const ArraySortId = arrays_mod.ArraySortId;
pub const ArraySortSpec = arrays_mod.ArraySortSpec;
pub const DatatypeSolver = dt_mod.DatatypeSolver;
pub const DatatypeId = dt_mod.DatatypeId;
pub const StringSolver = str_mod.StringSolver;
pub const RegexId = str_mod.RegexId;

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
        self.strings.deinit();
        self.datatypes.deinit();
        self.arrays.deinit();
        self.int_const_euf.deinit(self.allocator);
        self.euf_to_int_const.deinit(self.allocator);
        self.ite_int_defs.deinit(self.allocator);
        self.mbqi.deinit();
        self.quant.deinit();
        self.bv.deinit();
        self.euf.deinit();
        self.sat.deinit();
    }

    /// Resets both `self.sat` and all attached theory trails (`euf`, `lia_trail`) to decision level 0
    /// before adding permanent/scoped clauses after a prior `checkSat` model!
    pub fn backtrackToRoot(self: *SmtSolver) void {
        if (self.sat.currentLevel() > 0) {
            self.sat.backtrack(0);
        }
        self.backtrack(0);
    }

    pub fn push(self: *SmtSolver) Allocator.Error!void {
        self.backtrackToRoot();
        try self.sat.push();
    }

    pub fn pop(self: *SmtSolver) sat.Error!void {
        self.backtrackToRoot();
        try self.sat.pop();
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

    /// Pure tautological syntactic distinctness check for array indices (`QF_ABV` `p + c1 != p + c2`
    /// via exact AIG bit-complementarity & `QF_AUFLIA` distinct integer constants).
    fn areSyntacticallyDistinctArrayIndices(self: *const SmtSolver, spec: ArraySortSpec, idx_a: TermId, idx_b: TermId) bool {
        if (idx_a == idx_b) return false;
        switch (spec.idx_kind) {
            .bv => {
                const ba = self.getSharedBvVal(idx_a) orelse return false;
                const bb = self.getSharedBvVal(idx_b) orelse return false;
                if (ba.width != bb.width) return false;
                for (0..ba.width) |k| {
                    if (ba.bits[k] == bv_mod.aigNot(bb.bits[k])) return true;
                }
                return false;
            },
            .int => {
                const ca = self.euf_to_int_const.get(idx_a) orelse return false;
                const cb = self.euf_to_int_const.get(idx_b) orelse return false;
                return ca != cb;
            },
            .uf => return false,
        }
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
        }
    }

    pub fn mkSelect(self: *SmtSolver, sort_id: ArraySortId, arr: TermId, idx: TermId) Error!TermId {
        const info = self.arrays.sortInfo(sort_id);

        // Word-level store-chain RoW1 / RoW2 & constant-array forwarding!
        var cur_arr = arr;
        var hops: usize = 0;
        while (hops < 256) : (hops += 1) {
            if (self.arrays.store_by_term.get(cur_arr)) |st| {
                if (st.idx == idx) {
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

    pub fn checkSatWithAssumptions(self: *SmtSolver, assumptions: []const sat.Lit) Error!SolveResult {
        try self.syncVarTables();
        self.quant_rounds = 0;
        self.mbqi_incomplete = false;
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
        if (res == .sat and self.mbqi_incomplete) return .unknown;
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

    pub fn fpBuilder(self: *SmtSolver) FpBuilder {
        return FpBuilder.init(&self.bv);
    }

    pub fn getFpValue(self: *const SmtSolver, v: FpVal) u64 {
        return self.bv.evalModel(&self.sat, v.bits);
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
        {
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
        }
        if (self.sat.enable_proof_trimming and bundle.cert.smt.steps.len > 0) {
            try proof_io.trimSmtBundleInPlace(&bundle);
        }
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

        if (self.lia_trail.items.len == 0 and self.shared_int_terms.items.len == 0 and !self.strings.hasStrings()) {
            return self.runMbqiFinalCheck(sat_solver);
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
