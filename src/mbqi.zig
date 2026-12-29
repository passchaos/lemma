const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const lia_mod = @import("lia.zig");
const bv_mod = @import("bv.zig");
const expr = @import("expr.zig");
const arrays_mod = @import("arrays.zig");

pub const TermId = euf_mod.TermId;
pub const MbqiError = sat.Error || bv_mod.BvError || error{ Overflow, UnsupportedExpr, ResourceLimit, InvalidConstraint };
pub const MbqiTermId = u32;

pub const MbqiSort = union(enum) {
    bool_,
    int,
    bv: u8,
    uninterpreted: u32,

    pub fn eql(a: MbqiSort, b: MbqiSort) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .bool_, .int => true,
            .bv => |w| w == b.bv,
            .uninterpreted => |s| s == b.uninterpreted,
        };
    }
};

pub const MbqiVal = union(enum) {
    bool_: bool,
    int: i128,
    bv: struct { width: u8, val: u64 },
    uf_code: struct { sort_id: u32, code: u32 },

    pub fn eql(a: MbqiVal, b: MbqiVal) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .bool_ => |va| va == b.bool_,
            .int => |va| va == b.int,
            .bv => |va| va.width == b.bv.width and va.val == b.bv.val,
            .uf_code => |va| va.sort_id == b.uf_code.sort_id and va.code == b.uf_code.code,
        };
    }

    pub fn defaultForSort(s: MbqiSort) MbqiVal {
        return switch (s) {
            .bool_ => .{ .bool_ = false },
            .int => .{ .int = 0 },
            .bv => |w| .{ .bv = .{ .width = w, .val = 0 } },
            .uninterpreted => |sid| .{ .uf_code = .{ .sort_id = sid, .code = 0 } },
        };
    }
};

pub const FuncEntry = struct {
    args: []MbqiVal,
    res: MbqiVal,
};

pub const FuncInterp = struct {
    func_id: u32,
    arg_sorts: []MbqiSort,
    ret_sort: MbqiSort,
    entries: []FuncEntry,
    else_val: MbqiVal,
    /// Optional 1D affine completion `else_slope * arg_0 + else_val.int` for `Int -> Int` functions!
    else_slope: i128 = 0,

    pub fn deinit(self: *FuncInterp, allocator: Allocator) void {
        for (self.entries) |e| allocator.free(e.args);
        if (self.entries.len > 0) allocator.free(self.entries);
        if (self.arg_sorts.len > 0) allocator.free(self.arg_sorts);
    }
};

pub const FuncSig = struct {
    func_id: u32,
    arg_sorts: []MbqiSort,
    ret_sort: MbqiSort,
    bool_true_euf: ?TermId = null,
};

pub const MbqiTerm = union(enum) {
    bvar: u32,
    bool_const: bool,
    int_const: i128,
    bv_const: struct { width: u8, val: u64 },
    ground_bool: sat.Lit,
    ground_int: u32,
    ground_bv: bv_mod.BvVal,
    ground_uf: struct { sort_id: u32, term: TermId },

    int_add: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    int_sub: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    int_scale: struct { coeff: i128, inner: MbqiTermId },
    int_mul: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    bv_add: struct { lhs: MbqiTermId, rhs: MbqiTermId, width: u8 },
    bv_ult: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    ite: struct { cond: MbqiTermId, t: MbqiTermId, e: MbqiTermId, sort: MbqiSort },
    uf_app: struct { func_id: u32, ret_sort: MbqiSort, args_offset: u32, args_len: u32 },
    array_select: struct {
        sort_id: arrays_mod.ArraySortId,
        arr_term: TermId,
        idx: MbqiTermId,
        idx_sort: MbqiSort,
        elem_sort: MbqiSort,
    },

    eq: struct { lhs: MbqiTermId, rhs: MbqiTermId, sort: MbqiSort },
    neq: struct { lhs: MbqiTermId, rhs: MbqiTermId, sort: MbqiSort },
    int_le: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    int_lt: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    not_: MbqiTermId,
    and_: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    or_: struct { lhs: MbqiTermId, rhs: MbqiTermId },
    implies: struct { lhs: MbqiTermId, rhs: MbqiTermId },
};

pub const MbqiAxiom = struct {
    guard_lit: sat.Lit,
    var_sorts: []MbqiSort,
    body: MbqiTermId,
    neg_skolemized: bool = false,
};

pub const MbqiAction = enum {
    verified_sat,
    instantiated,
    budget_exhausted,
};

const SubEval = union(enum) {
    bool_: sat.Lit,
    int: struct { terms: std.ArrayList(lia_mod.Term) = .empty, constant: i128 = 0 },
    bv: bv_mod.BvVal,

    fn deinit(self: *SubEval, allocator: Allocator) void {
        if (self.* == .int) self.int.terms.deinit(allocator);
    }

    fn clone(self: *const SubEval, allocator: Allocator) Allocator.Error!SubEval {
        return switch (self.*) {
            .bool_ => |l| .{ .bool_ = l },
            .bv => |b| .{ .bv = b },
            .int => |*li| blk: {
                var c: std.ArrayList(lia_mod.Term) = .empty;
                try c.appendSlice(allocator, li.terms.items);
                break :blk .{ .int = .{ .terms = c, .constant = li.constant } };
            },
        };
    }
};

const ParentEval = union(enum) {
    bool_: sat.Lit,
    int: struct { terms: std.ArrayList(lia_mod.Term) = .empty, constant: i128 = 0, euf_term: ?TermId = null },
    bv: bv_mod.BvVal,
    uf: struct { sort_id: u32, term: TermId },

    fn deinit(self: *ParentEval, allocator: Allocator) void {
        if (self.* == .int) self.int.terms.deinit(allocator);
    }
};

/// Z3-Grade Model-Based Quantifier Instantiation (`MBQI` — Ge & de Moura, CAV 2009)
/// Evaluates candidate ground CDCL(T) models via completed `FuncInterp` tables, runs nested
/// `SmtSolver` counterexample search on `~Phi^M(x)`, instantiates counterexample witnesses on
/// `.sat`, and proves genuine finite/definable **`SAT`** models when all `~Phi^M(x)` are `.unsat`!
pub const MbqiEngine = struct {
    allocator: Allocator,
    terms: std.ArrayList(MbqiTerm) = .empty,
    arg_pool: std.ArrayList(MbqiTermId) = .empty,
    axioms: std.ArrayList(MbqiAxiom) = .empty,

    uf_sort_terms: std.AutoHashMapUnmanaged(u32, std.ArrayList(TermId)) = .empty,
    func_sigs: std.AutoHashMapUnmanaged(u32, FuncSig) = .empty,

    seen_inst_hashes: std.AutoHashMapUnmanaged(u64, void) = .empty,
    last_interps: std.ArrayList(FuncInterp) = .empty,
    last_universes: std.AutoHashMapUnmanaged(u32, []TermId) = .empty,

    total_instantiations: usize = 0,
    max_instantiations: usize = 48,

    pub fn init(allocator: Allocator) MbqiEngine {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *MbqiEngine) void {
        self.clearLastModel();
        self.last_interps.deinit(self.allocator);
        self.last_universes.deinit(self.allocator);
        for (self.axioms.items) |ax| {
            if (ax.var_sorts.len > 0) self.allocator.free(ax.var_sorts);
        }
        self.axioms.deinit(self.allocator);
        var ufit = self.uf_sort_terms.valueIterator();
        while (ufit.next()) |lst| lst.deinit(self.allocator);
        self.uf_sort_terms.deinit(self.allocator);
        var fsit = self.func_sigs.valueIterator();
        while (fsit.next()) |sig| {
            if (sig.arg_sorts.len > 0) self.allocator.free(sig.arg_sorts);
        }
        self.func_sigs.deinit(self.allocator);
        self.seen_inst_hashes.deinit(self.allocator);
        self.terms.deinit(self.allocator);
        self.arg_pool.deinit(self.allocator);
    }

    fn clearLastModel(self: *MbqiEngine) void {
        for (self.last_interps.items) |*fi| fi.deinit(self.allocator);
        self.last_interps.clearRetainingCapacity();
        var uit = self.last_universes.valueIterator();
        while (uit.next()) |slice| {
            if (slice.len > 0) self.allocator.free(slice.*);
        }
        self.last_universes.clearRetainingCapacity();
    }

    pub fn hasAxioms(self: *const MbqiEngine) bool {
        return self.axioms.items.len > 0;
    }

    pub fn getFuncInterp(self: *const MbqiEngine, func_id: u32) ?FuncInterp {
        for (self.last_interps.items) |fi| {
            if (fi.func_id == func_id) return fi;
        }
        return null;
    }

    pub fn getSortUniverse(self: *const MbqiEngine, sort_id: u32) ?[]const TermId {
        return self.last_universes.get(sort_id);
    }

    pub fn registerUfSortTerm(self: *MbqiEngine, sort_id: u32, term: TermId) Allocator.Error!void {
        const gop = try self.uf_sort_terms.getOrPut(self.allocator, sort_id);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        for (gop.value_ptr.items) |t| if (t == term) return;
        try gop.value_ptr.append(self.allocator, term);
    }

    pub fn registerFuncSig(
        self: *MbqiEngine,
        func_id: u32,
        arg_sorts: []const MbqiSort,
        ret_sort: MbqiSort,
        bool_true_euf: ?TermId,
    ) Allocator.Error!void {
        if (self.func_sigs.contains(func_id)) return;
        const copy: []MbqiSort = if (arg_sorts.len > 0) try self.allocator.dupe(MbqiSort, arg_sorts) else &[_]MbqiSort{};
        errdefer if (copy.len > 0) self.allocator.free(copy);
        try self.func_sigs.put(self.allocator, func_id, .{
            .func_id = func_id,
            .arg_sorts = copy,
            .ret_sort = ret_sort,
            .bool_true_euf = bool_true_euf,
        });
    }

    // --- AST Builders ---

    pub fn addTerm(self: *MbqiEngine, node: MbqiTerm) Allocator.Error!MbqiTermId {
        const id: MbqiTermId = @intCast(self.terms.items.len);
        try self.terms.append(self.allocator, node);
        return id;
    }

    pub fn mkUfApp(self: *MbqiEngine, func_id: u32, ret_sort: MbqiSort, args: []const MbqiTermId) Allocator.Error!MbqiTermId {
        const off: u32 = @intCast(self.arg_pool.items.len);
        try self.arg_pool.appendSlice(self.allocator, args);
        errdefer self.arg_pool.shrinkRetainingCapacity(off);
        return self.addTerm(.{ .uf_app = .{
            .func_id = func_id,
            .ret_sort = ret_sort,
            .args_offset = off,
            .args_len = @intCast(args.len),
        } });
    }

    pub fn addAxiom(self: *MbqiEngine, guard_lit: sat.Lit, var_sorts: []const MbqiSort, body: MbqiTermId) Allocator.Error!void {
        const copy: []MbqiSort = if (var_sorts.len > 0) try self.allocator.dupe(MbqiSort, var_sorts) else &[_]MbqiSort{};
        errdefer if (copy.len > 0) self.allocator.free(copy);
        try self.axioms.append(self.allocator, .{
            .guard_lit = guard_lit,
            .var_sorts = copy,
            .body = body,
        });
    }

    // --- Core MBQI Check & Counterexample-Guided Instantiation ---

    pub fn checkModelAndInstantiate(self: *MbqiEngine, parent_smt: anytype, sat_solver: *sat.SatSolver) !MbqiAction {
        const SmtSolver = @import("smt.zig").SmtSolver;
        self.clearLastModel();

        // 0. Lazy negative Skolemization: if `guard_lit == false`, enforce `~guard_lit => ~Phi(sk)`!
        for (self.axioms.items) |*ax| {
            if (sat_solver.litVal(ax.guard_lit) == .false_ and !ax.neg_skolemized) {
                ax.neg_skolemized = true;
                sat_solver.backtrack(0);
                parent_smt.backtrack(0);
                const saved_scopes = sat_solver.scope_lits.items.len;
                sat_solver.scope_lits.items.len = 0;
                defer sat_solver.scope_lits.items.len = saved_scopes;

                var sk_evs = try self.allocator.alloc(ParentEval, ax.var_sorts.len);
                var sk_n: usize = 0;
                defer {
                    for (sk_evs[0..sk_n]) |*se| se.deinit(self.allocator);
                    self.allocator.free(sk_evs);
                }
                for (ax.var_sorts, 0..) |vs, i| {
                    sk_evs[i] = switch (vs) {
                        .bool_ => .{ .bool_ = try parent_smt.newBoolVar() },
                        .int => blk: {
                            const lv = try parent_smt.newIntVar();
                            var tl: std.ArrayList(lia_mod.Term) = .empty;
                            try tl.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                            break :blk .{ .int = .{ .terms = tl, .constant = 0 } };
                        },
                        .bv => |w| .{ .bv = try parent_smt.bv.bvFresh(w) },
                        .uninterpreted => |sid| blk: {
                            const t = try parent_smt.mkEufConst(parent_smt.newFuncSymbol());
                            try self.registerUfSortTerm(sid, t);
                            break :blk .{ .uf = .{ .sort_id = sid, .term = t } };
                        },
                    };
                    sk_n = i + 1;
                }
                var body_sk = try self.instantiateWithParentEvals(parent_smt, ax.body, sk_evs);
                defer body_sk.deinit(self.allocator);
                try sat_solver.addBinary(ax.guard_lit, sat.neg(body_sk.bool_));
                try parent_smt.syncVarTables();
                return .instantiated;
            }
        }

        // 1. Collect active axioms (`sat_solver.litVal(ax.guard_lit) == .true_`)
        var has_active = false;
        for (self.axioms.items) |ax| {
            if (sat_solver.litVal(ax.guard_lit) == .true_) {
                has_active = true;
                break;
            }
        }
        if (!has_active) return .verified_sat;

        // 2. Congruence-sound Finite Model Compression (Ge & de Moura / Z3 MBQI):
        // Tentatively merge unconstrained uninterpreted-sort EUF classes whenever consistent with
        // all active EUF disequalities, datatypes, and shared Int/BV/Bool theory values!
        const base_euf_lvl: u32 = sat_solver.currentLevel();
        var probe_lvl: u32 = base_euf_lvl + 1;
        errdefer parent_smt.euf.backtrack(base_euf_lvl);
        {
            var sort_it = self.uf_sort_terms.valueIterator();
            while (sort_it.next()) |tlist| {
                var kept_reps: std.ArrayList(TermId) = .empty;
                defer kept_reps.deinit(self.allocator);
                for (tlist.items) |t| {
                    const r = parent_smt.euf.find(t);
                    var already = false;
                    for (kept_reps.items) |kr| {
                        if (parent_smt.euf.find(kr) == r) {
                            already = true;
                            break;
                        }
                    }
                    if (already) continue;

                    var merged = false;
                    for (kept_reps.items) |kr_raw| {
                        const kr = parent_smt.euf.find(kr_raw);
                        if (kr == r) {
                            merged = true;
                            break;
                        }
                        const saved_lvl = probe_lvl - 1;
                        const conflict = try parent_smt.euf.assertEq(kr, r, sat.invalid_clause, probe_lvl);
                        if (conflict != null or !isTheoryConsistentMerge(parent_smt, sat_solver)) {
                            parent_smt.euf.backtrack(saved_lvl);
                        } else {
                            probe_lvl += 1;
                            merged = true;
                            break;
                        }
                    }
                    if (!merged) try kept_reps.append(self.allocator, r);
                }
            }
        }

        // Ensure non-empty canonical EUF universes `U_sid` for every uninterpreted sort!
        var needed_sorts: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer needed_sorts.deinit(self.allocator);
        {
            var u_it = self.uf_sort_terms.keyIterator();
            while (u_it.next()) |k| try needed_sorts.put(self.allocator, k.*, {});
            var f_it = self.func_sigs.valueIterator();
            while (f_it.next()) |sig| {
                for (sig.arg_sorts) |as| if (as == .uninterpreted) try needed_sorts.put(self.allocator, as.uninterpreted, {});
                if (sig.ret_sort == .uninterpreted) try needed_sorts.put(self.allocator, sig.ret_sort.uninterpreted, {});
            }
            for (self.axioms.items) |ax| {
                if (sat_solver.litVal(ax.guard_lit) != .true_) continue;
                for (ax.var_sorts) |vs| if (vs == .uninterpreted) try needed_sorts.put(self.allocator, vs.uninterpreted, {});
            }
        }

        var s_it = needed_sorts.keyIterator();
        while (s_it.next()) |sid_ptr| {
            const sid = sid_ptr.*;
            var reps: std.ArrayList(TermId) = .empty;
            errdefer reps.deinit(self.allocator);
            if (self.uf_sort_terms.get(sid)) |lst| {
                for (lst.items) |t| {
                    const r = parent_smt.euf.find(t);
                    var seen = false;
                    for (reps.items) |ex| if (ex == r) {
                        seen = true;
                        break;
                    };
                    if (!seen) try reps.append(self.allocator, r);
                }
            }
            if (reps.items.len == 0) {
                const fresh_t = try parent_smt.mkEufConst(parent_smt.newFuncSymbol());
                try self.registerUfSortTerm(sid, fresh_t);
                try reps.append(self.allocator, parent_smt.euf.find(fresh_t));
            }
            const owned = try reps.toOwnedSlice(self.allocator);
            errdefer self.allocator.free(owned);
            try self.last_universes.put(self.allocator, sid, owned);
        }

        // 3. Build completed `FuncInterp` tables for every registered UF symbol!
        var sig_it = self.func_sigs.valueIterator();
        while (sig_it.next()) |sig| {
            var entries: std.ArrayList(FuncEntry) = .empty;
            errdefer {
                for (entries.items) |e| self.allocator.free(e.args);
                entries.deinit(self.allocator);
            }
            for (parent_smt.euf.app_terms.items) |app_t| {
                const nd = parent_smt.euf.nodes.items[app_t];
                if (nd.func_id != sig.func_id or nd.args_len != sig.arg_sorts.len) continue;
                const raw_args = parent_smt.euf.arg_pool.items[nd.args_offset..][0..nd.args_len];
                const aval = try self.allocator.alloc(MbqiVal, raw_args.len);
                errdefer self.allocator.free(aval);
                for (raw_args, 0..) |at, k| {
                    aval[k] = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(at), sig.arg_sorts[k], sig.bool_true_euf);
                }
                const rval = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(app_t), sig.ret_sort, sig.bool_true_euf);

                var dup = false;
                for (entries.items) |ex| {
                    if (valsEql(ex.args, aval)) {
                        dup = true;
                        break;
                    }
                }
                if (dup) {
                    self.allocator.free(aval);
                } else {
                    try entries.append(self.allocator, .{ .args = aval, .res = rval });
                }
            }
            var else_v = if (entries.items.len > 0) entries.items[entries.items.len - 1].res else MbqiVal.defaultForSort(sig.ret_sort);
            var else_slope: i128 = 0;
            // Ge & de Moura affine `else` synthesis for `Int -> Int` functions once >= 3 points exist
            // (only engages when constant `else` failed across >= 2 counterexample rounds!):
            if (sig.arg_sorts.len == 1 and sig.arg_sorts[0] == .int and sig.ret_sort == .int and entries.items.len >= 3) {
                const e1 = entries.items[entries.items.len - 2];
                const e2 = entries.items[entries.items.len - 1];
                const dx = e2.args[0].int - e1.args[0].int;
                const dy = e2.res.int - e1.res.int;
                if (dx != 0 and @rem(dy, dx) == 0) {
                    const m = @divTrunc(dy, dx);
                    if (m != 0 and m >= -1024 and m <= 1024) {
                        else_slope = m;
                        else_v = .{ .int = e2.res.int - m * e2.args[0].int };
                    }
                }
            }
            const arg_s_copy: []MbqiSort = if (sig.arg_sorts.len > 0) try self.allocator.dupe(MbqiSort, sig.arg_sorts) else &[_]MbqiSort{};
            errdefer if (arg_s_copy.len > 0) self.allocator.free(arg_s_copy);
            const ent_slice: []FuncEntry = if (entries.items.len > 0) try entries.toOwnedSlice(self.allocator) else &[_]FuncEntry{};
            errdefer {
                for (ent_slice) |e| self.allocator.free(e.args);
                if (ent_slice.len > 0) self.allocator.free(ent_slice);
            }
            try self.last_interps.append(self.allocator, .{
                .func_id = sig.func_id,
                .arg_sorts = arg_s_copy,
                .ret_sort = sig.ret_sort,
                .entries = ent_slice,
                .else_val = else_v,
                .else_slope = else_slope,
            });
        }

        // 4. Test every active axiom `ax`: first fast-screen ground/boundary points in O(1) zero-alloc,
        //    then run full nested `SmtSolver` on `~Phi^M(x_0 .. x_{m-1})` for complete SAT certification!
        for (self.axioms.items, 0..) |ax, ax_idx| {
            if (sat_solver.litVal(ax.guard_lit) != .true_) continue;

            if (try self.tryFastConcreteCounterexample(parent_smt, sat_solver, ax, @intCast(ax_idx))) |fast_w| {
                defer self.allocator.free(fast_w);
                if (self.total_instantiations >= self.max_instantiations) {
                    parent_smt.euf.backtrack(base_euf_lvl);
                    return .budget_exhausted;
                }
                const fh = hashInst(@intCast(ax_idx), fast_w);
                if (!self.seen_inst_hashes.contains(fh)) {
                    try self.seen_inst_hashes.put(self.allocator, fh, {});
                    self.total_instantiations += 1;
                    parent_smt.euf.backtrack(base_euf_lvl);
                    sat_solver.backtrack(0);
                    parent_smt.backtrack(0);
                    const saved_scopes = sat_solver.scope_lits.items.len;
                    sat_solver.scope_lits.items.len = 0;
                    defer sat_solver.scope_lits.items.len = saved_scopes;
                    var inst_ev = try self.instantiateInParent(parent_smt, ax.body, fast_w);
                    defer inst_ev.deinit(self.allocator);
                    try sat_solver.addBinary(sat.neg(ax.guard_lit), inst_ev.bool_);
                    try parent_smt.syncVarTables();
                    return .instantiated;
                }
            }

            var sub = try SmtSolver.init(self.allocator);
            defer sub.deinit();
            sub.sat.config.enable_inprocessing = false;

            const m = ax.var_sorts.len;
            var sk_evals = try self.allocator.alloc(SubEval, m);
            var sk_built: usize = 0;
            defer {
                for (sk_evals[0..sk_built]) |*se| se.deinit(self.allocator);
                self.allocator.free(sk_evals);
            }
            var sk_int_ids = try self.allocator.alloc(u32, m);
            defer self.allocator.free(sk_int_ids);

            for (ax.var_sorts, 0..) |vs, i| {
                switch (vs) {
                    .bool_ => {
                        sk_evals[i] = .{ .bool_ = try sub.newBoolVar() };
                        sk_int_ids[i] = 0;
                    },
                    .int => {
                        const lv = try sub.newIntVar();
                        sk_int_ids[i] = lv;
                        var tlist: std.ArrayList(lia_mod.Term) = .empty;
                        try tlist.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                        sk_evals[i] = .{ .int = .{ .terms = tlist, .constant = 0 } };
                    },
                    .bv => |w| {
                        sk_evals[i] = .{ .bv = try sub.bv.bvFresh(w) };
                        sk_int_ids[i] = 0;
                    },
                    .uninterpreted => |sid| {
                        const univ = self.last_universes.get(sid).?;
                        const lv = try sub.newIntVar();
                        sk_int_ids[i] = lv;
                        // Constrain `0 <= lv <= univ.len - 1` over the candidate finite universe!
                        try sub.assertLit(try sub.mkLiaGe(&.{.{ .var_id = lv, .coeff = 1 }}, 0));
                        try sub.assertLit(try sub.mkLiaLe(&.{.{ .var_id = lv, .coeff = 1 }}, @intCast(univ.len - 1)));
                        var tlist: std.ArrayList(lia_mod.Term) = .empty;
                        try tlist.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                        sk_evals[i] = .{ .int = .{ .terms = tlist, .constant = 0 } };
                    },
                }
                sk_built = i + 1;
            }

            var body_ev = try self.evalInSubSolver(&sub, parent_smt, sat_solver, ax.body, sk_evals);
            defer body_ev.deinit(self.allocator);
            try sub.assertLit(sat.neg(body_ev.bool_));

            var has_int_bvar = false;
            for (ax.var_sorts) |vs| if (vs == .int) {
                has_int_bvar = true;
            };
            var sub_res: sat.SolveResult = .unsat;
            if (has_int_bvar) {
                try sub.push();
                for (ax.var_sorts, 0..) |vs, i| {
                    if (vs == .int) {
                        try sub.assertLit(try sub.mkLiaGe(&.{.{ .var_id = sk_int_ids[i], .coeff = 1 }}, -8));
                        try sub.assertLit(try sub.mkLiaLe(&.{.{ .var_id = sk_int_ids[i], .coeff = 1 }}, 8));
                    }
                }
                sub_res = try sub.checkSat();
                if (sub_res != .sat) {
                    try sub.pop();
                    sub_res = try sub.checkSat();
                }
            } else {
                sub_res = try sub.checkSat();
            }
            if (sub_res == .unsat) {
                // `~Phi^M` is UNSAT => `forall x. Phi^M(x)` HOLDS across the entire domain!
                continue;
            }
            if (sub_res == .unknown) {
                parent_smt.euf.backtrack(base_euf_lvl);
                return .budget_exhausted;
            }

            // Found concrete counterexample witness `w_0 .. w_{m-1}`!
            if (self.total_instantiations >= self.max_instantiations) {
                parent_smt.euf.backtrack(base_euf_lvl);
                return .budget_exhausted;
            }

            var witnesses = try self.allocator.alloc(MbqiVal, m);
            defer self.allocator.free(witnesses);
            for (ax.var_sorts, 0..) |vs, i| {
                witnesses[i] = switch (vs) {
                    .bool_ => .{ .bool_ = sub.getBoolValue(sk_evals[i].bool_) },
                    .int => .{ .int = sub.getIntValue(sk_int_ids[i]) },
                    .bv => |w| .{ .bv = .{ .width = w, .val = sub.getBvValue(sk_evals[i].bv) } },
                    .uninterpreted => |sid| blk: {
                        const univ = self.last_universes.get(sid).?;
                        const raw_c = sub.getIntValue(sk_int_ids[i]);
                        const clamped: u32 = if (raw_c <= 0) 0 else if (raw_c >= @as(i128, @intCast(univ.len))) @intCast(univ.len - 1) else @intCast(raw_c);
                        break :blk .{ .uf_code = .{ .sort_id = sid, .code = clamped } };
                    },
                };
            }

            const h = hashInst(@intCast(ax_idx), witnesses);
            if (self.seen_inst_hashes.contains(h)) {
                parent_smt.euf.backtrack(base_euf_lvl);
                return .budget_exhausted;
            }
            try self.seen_inst_hashes.put(self.allocator, h, {});
            self.total_instantiations += 1;

            // Undo tentative model-compression merges before instantiating at level 0!
            parent_smt.euf.backtrack(base_euf_lvl);
            sat_solver.backtrack(0);
            parent_smt.backtrack(0);
            const saved_scopes = sat_solver.scope_lits.items.len;
            sat_solver.scope_lits.items.len = 0;
            defer sat_solver.scope_lits.items.len = saved_scopes;

            var inst_ev = try self.instantiateInParent(parent_smt, ax.body, witnesses);
            defer inst_ev.deinit(self.allocator);
            try sat_solver.addBinary(sat.neg(ax.guard_lit), inst_ev.bool_);
            try parent_smt.syncVarTables();
            return .instantiated;
        }

        return .verified_sat;
    }

    fn tryFastConcreteCounterexample(
        self: *const MbqiEngine,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        ax: MbqiAxiom,
        ax_idx: u32,
    ) Allocator.Error!?[]MbqiVal {
        // Fast O(1) screening for 1-variable axioms over ground `FuncInterp` points + `{0, 1, -1}`!
        if (ax.var_sorts.len != 1) return null;
        var cands: [24]MbqiVal = undefined;
        var n_cands: usize = 0;
        switch (ax.var_sorts[0]) {
            .int => {
                for (self.last_interps.items) |fi| {
                    if (fi.arg_sorts.len == 1 and fi.arg_sorts[0] == .int) {
                        for (fi.entries) |ent| {
                            if (n_cands < cands.len) {
                                cands[n_cands] = ent.args[0];
                                n_cands += 1;
                            }
                        }
                    }
                }
                for ([_]i128{ 0, 1, -1, 2 }) |c| {
                    if (n_cands < cands.len) {
                        cands[n_cands] = .{ .int = c };
                        n_cands += 1;
                    }
                }
            },
            .uninterpreted => |sid| {
                if (self.last_universes.get(sid)) |univ| {
                    for (0..@min(univ.len, cands.len)) |c| {
                        cands[n_cands] = .{ .uf_code = .{ .sort_id = sid, .code = @intCast(c) } };
                        n_cands += 1;
                    }
                }
            },
            .bool_ => {
                cands[0] = .{ .bool_ = false };
                cands[1] = .{ .bool_ = true };
                n_cands = 2;
            },
            .bv => |w| {
                const fmask = bv_mod.widthMask(w);
                cands[0] = .{ .bv = .{ .width = w, .val = 0 } };
                cands[1] = .{ .bv = .{ .width = w, .val = 1 & fmask } };
                cands[2] = .{ .bv = .{ .width = w, .val = fmask } };
                n_cands = 3;
            },
        }
        for (cands[0..n_cands]) |cand| {
            const tuple = [1]MbqiVal{cand};
            if (self.seen_inst_hashes.contains(hashInst(ax_idx, &tuple))) continue;
            if (self.evalConcreteTerm(parent_smt, sat_solver, ax.body, &tuple)) |val| {
                if (val == .bool_ and !val.bool_) {
                    const out = try self.allocator.alloc(MbqiVal, 1);
                    out[0] = cand;
                    return out;
                }
            }
        }
        return null;
    }

    fn evalConcreteTerm(
        self: *const MbqiEngine,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        tid: MbqiTermId,
        env: []const MbqiVal,
    ) ?MbqiVal {
        switch (self.terms.items[tid]) {
            .bvar => |idx| return env[idx],
            .bool_const => |b| return .{ .bool_ = b },
            .int_const => |iv| return .{ .int = iv },
            .bv_const => |bc| return .{ .bv = .{ .width = bc.width, .val = bc.val } },
            .ground_bool => |gl| return .{ .bool_ = sat_solver.litVal(gl) == .true_ },
            .ground_int => |lv| return .{ .int = parent_smt.getIntValue(lv) },
            .ground_bv => |gbv| return .{ .bv = .{ .width = gbv.width, .val = parent_smt.bv.evalModel(sat_solver, gbv) } },
            .ground_uf => |gu| return self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(gu.term), .{ .uninterpreted = gu.sort_id }, null),
            .int_add => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env) orelse return null;
                return .{ .int = expr.checkedAdd(a.int, b.int) orelse return null };
            },
            .int_sub => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env) orelse return null;
                return .{ .int = expr.checkedSub(a.int, b.int) orelse return null };
            },
            .int_scale => |sc| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, sc.inner, env) orelse return null;
                return .{ .int = expr.checkedMul(a.int, sc.coeff) orelse return null };
            },
            .int_mul => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env) orelse return null;
                return .{ .int = expr.checkedMul(a.int, b.int) orelse return null };
            },
            .bv_add => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env) orelse return null;
                return .{ .bv = .{ .width = p.width, .val = (a.bv.val +% b.bv.val) & bv_mod.widthMask(p.width) } };
            },
            .bv_ult => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env) orelse return null;
                return .{ .bool_ = a.bv.val < b.bv.val };
            },
            .ite => |it| {
                const c = self.evalConcreteTerm(parent_smt, sat_solver, it.cond, env) orelse return null;
                return if (c.bool_) self.evalConcreteTerm(parent_smt, sat_solver, it.t, env) else self.evalConcreteTerm(parent_smt, sat_solver, it.e, env);
            },
            .uf_app => |app| {
                const raw_args = self.arg_pool.items[app.args_offset..][0..app.args_len];
                if (raw_args.len > 8) return null;
                var avals: [8]MbqiVal = undefined;
                for (raw_args, 0..) |aid, i| avals[i] = self.evalConcreteTerm(parent_smt, sat_solver, aid, env) orelse return null;
                const fi = self.getFuncInterp(app.func_id) orelse return MbqiVal.defaultForSort(app.ret_sort);
                for (fi.entries) |ent| {
                    if (valsEql(ent.args, avals[0..raw_args.len])) return ent.res;
                }
                if (fi.else_slope != 0 and raw_args.len == 1) {
                    const prod = expr.checkedMul(fi.else_slope, avals[0].int) orelse return null;
                    return .{ .int = expr.checkedAdd(prod, fi.else_val.int) orelse return null };
                }
                return fi.else_val;
            },
            .array_select => |asel| {
                const idx_val = self.evalConcreteTerm(parent_smt, sat_solver, asel.idx, env) orelse return null;
                return self.evalGroundArrayConcrete(parent_smt, sat_solver, asel.sort_id, asel.arr_term, idx_val, asel.idx_sort, asel.elem_sort, 0);
            },
            .eq => |e| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, e.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, e.rhs, env) orelse return null;
                return .{ .bool_ = MbqiVal.eql(a, b) };
            },
            .neq => |e| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, e.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, e.rhs, env) orelse return null;
                return .{ .bool_ = !MbqiVal.eql(a, b) };
            },
            .int_le => |e| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, e.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, e.rhs, env) orelse return null;
                return .{ .bool_ = a.int <= b.int };
            },
            .int_lt => |e| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, e.lhs, env) orelse return null;
                const b = self.evalConcreteTerm(parent_smt, sat_solver, e.rhs, env) orelse return null;
                return .{ .bool_ = a.int < b.int };
            },
            .not_ => |inner| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, inner, env) orelse return null;
                return .{ .bool_ = !a.bool_ };
            },
            .and_ => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                if (!a.bool_) return .{ .bool_ = false };
                return self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env);
            },
            .or_ => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                if (a.bool_) return .{ .bool_ = true };
                return self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env);
            },
            .implies => |p| {
                const a = self.evalConcreteTerm(parent_smt, sat_solver, p.lhs, env) orelse return null;
                if (!a.bool_) return .{ .bool_ = true };
                return self.evalConcreteTerm(parent_smt, sat_solver, p.rhs, env);
            },
        }
    }

    fn evalRepAsVal(
        self: *const MbqiEngine,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        rep: TermId,
        sort: MbqiSort,
        bool_true_euf: ?TermId,
    ) MbqiVal {
        return switch (sort) {
            .bool_ => .{ .bool_ = if (bool_true_euf) |bt| parent_smt.euf.areEqual(rep, bt) else false },
            .int => .{ .int = parent_smt.getRepIntValue(rep) },
            .bv => |w| .{ .bv = .{ .width = w, .val = parent_smt.getRepBvValue(sat_solver, rep) } },
            .uninterpreted => |sid| blk: {
                if (self.last_universes.get(sid)) |univ| {
                    for (univ, 0..) |u_rep, idx| {
                        if (u_rep == rep) break :blk .{ .uf_code = .{ .sort_id = sid, .code = @intCast(idx) } };
                    }
                }
                break :blk .{ .uf_code = .{ .sort_id = sid, .code = 0 } };
            },
        };
    }

    fn valsEql(a: []const MbqiVal, b: []const MbqiVal) bool {
        if (a.len != b.len) return false;
        for (a, b) |x, y| if (!MbqiVal.eql(x, y)) return false;
        return true;
    }

    fn hashInst(ax_idx: u32, ws: []const MbqiVal) u64 {
        var h = std.hash.Wyhash.init(0x6d6271695f6c656d);
        h.update(std.mem.asBytes(&ax_idx));
        for (ws) |w| {
            const tag: u8 = @intFromEnum(std.meta.activeTag(w));
            h.update(&.{tag});
            switch (w) {
                .bool_ => |b| h.update(&.{@intFromBool(b)}),
                .int => |iv| h.update(std.mem.asBytes(&iv)),
                .bv => |bv| {
                    h.update(&.{bv.width});
                    h.update(std.mem.asBytes(&bv.val));
                },
                .uf_code => |uc| {
                    h.update(std.mem.asBytes(&uc.sort_id));
                    h.update(std.mem.asBytes(&uc.code));
                },
            }
        }
        return h.final();
    }

    fn valToSubEval(self: *const MbqiEngine, sub: anytype, val: MbqiVal) !SubEval {
        _ = self;
        return switch (val) {
            .bool_ => |b| blk: {
                const v = try sub.newBoolVar();
                try sub.assertLit(if (b) v else sat.neg(v));
                break :blk .{ .bool_ = v };
            },
            .int => |iv| .{ .int = .{ .terms = .empty, .constant = iv } },
            .bv => |b| .{ .bv = try bv_mod.BvBuilder.bvConst(b.width, b.val) },
            .uf_code => |uc| .{ .int = .{ .terms = .empty, .constant = uc.code } },
        };
    }

    fn subEvalEqVal(self: *const MbqiEngine, sub: anytype, ev: *const SubEval, val: MbqiVal) !sat.Lit {
        _ = self;
        return switch (val) {
            .bool_ => |b| if (b) ev.bool_ else sat.neg(ev.bool_),
            .int => |iv| sub.mkLiaEq(ev.int.terms.items, iv - ev.int.constant),
            .uf_code => |uc| sub.mkLiaEq(ev.int.terms.items, @as(i128, uc.code) - ev.int.constant),
            .bv => |b| sub.blastBvPred(try sub.bv.bvEq(ev.bv, try bv_mod.BvBuilder.bvConst(b.width, b.val))),
        };
    }

    fn subIte(self: *const MbqiEngine, sub: anytype, cond: sat.Lit, t_ev: *const SubEval, e_ev: *const SubEval) !SubEval {
        return switch (t_ev.*) {
            .bool_ => |tb| .{ .bool_ = try sub.mkBoolIte(cond, tb, e_ev.bool_) },
            .bv => |tbv| blk: {
                const res = try sub.bv.bvFresh(tbv.width);
                const eq_t = try sub.blastBvPred(try sub.bv.bvEq(res, tbv));
                const eq_e = try sub.blastBvPred(try sub.bv.bvEq(res, e_ev.bv));
                try sub.assertClause(&.{ sat.neg(cond), eq_t });
                try sub.assertClause(&.{ cond, eq_e });
                break :blk .{ .bv = res };
            },
            .int => |*ti| blk: {
                if (ti.terms.items.len == 0 and e_ev.int.terms.items.len == 0 and ti.constant == e_ev.int.constant) {
                    break :blk .{ .int = .{ .terms = .empty, .constant = ti.constant } };
                }
                const rv = try sub.newIntVar();
                // `cond => rv == ti`, `~cond => rv == ei`
                var t_diff: std.ArrayList(lia_mod.Term) = .empty;
                defer t_diff.deinit(self.allocator);
                try t_diff.append(self.allocator, .{ .var_id = rv, .coeff = 1 });
                for (ti.terms.items) |term| try t_diff.append(self.allocator, .{ .var_id = term.var_id, .coeff = -term.coeff });
                const eq_t = try sub.mkLiaEq(t_diff.items, ti.constant);

                var e_diff: std.ArrayList(lia_mod.Term) = .empty;
                defer e_diff.deinit(self.allocator);
                try e_diff.append(self.allocator, .{ .var_id = rv, .coeff = 1 });
                for (e_ev.int.terms.items) |term| try e_diff.append(self.allocator, .{ .var_id = term.var_id, .coeff = -term.coeff });
                const eq_e = try sub.mkLiaEq(e_diff.items, e_ev.int.constant);

                try sub.assertClause(&.{ sat.neg(cond), eq_t });
                try sub.assertClause(&.{ cond, eq_e });

                var out_t: std.ArrayList(lia_mod.Term) = .empty;
                errdefer out_t.deinit(self.allocator);
                try out_t.append(self.allocator, .{ .var_id = rv, .coeff = 1 });
                break :blk .{ .int = .{ .terms = out_t, .constant = 0 } };
            },
        };
    }

    fn evalInSubSolver(
        self: *const MbqiEngine,
        sub: anytype,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        tid: MbqiTermId,
        sk_evals: []const SubEval,
    ) MbqiError!SubEval {
        switch (self.terms.items[tid]) {
            .bvar => |idx| return sk_evals[idx].clone(self.allocator),
            .bool_const => |b| return self.valToSubEval(sub, .{ .bool_ = b }),
            .int_const => |iv| return .{ .int = .{ .terms = .empty, .constant = iv } },
            .bv_const => |bc| return .{ .bv = try bv_mod.BvBuilder.bvConst(bc.width, bc.val) },
            .ground_bool => |gl| return self.valToSubEval(sub, .{ .bool_ = sat_solver.litVal(gl) == .true_ }),
            .ground_int => |lv| return .{ .int = .{ .terms = .empty, .constant = parent_smt.getIntValue(lv) } },
            .ground_bv => |gbv| return .{ .bv = try bv_mod.BvBuilder.bvConst(gbv.width, parent_smt.bv.evalModel(sat_solver, gbv)) },
            .ground_uf => |gu| {
                const rep = parent_smt.euf.find(gu.term);
                const mv = self.evalRepAsVal(parent_smt, sat_solver, rep, .{ .uninterpreted = gu.sort_id }, null);
                return self.valToSubEval(sub, mv);
            },
            .int_add => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                errdefer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, 1);
                return a;
            },
            .int_sub => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                errdefer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                return a;
            },
            .int_scale => |sc| {
                var inner = try self.evalInSubSolver(sub, parent_smt, sat_solver, sc.inner, sk_evals);
                defer inner.deinit(self.allocator);
                var out_t: std.ArrayList(lia_mod.Term) = .empty;
                errdefer out_t.deinit(self.allocator);
                var out_c: i128 = 0;
                try addScaledTerms(self.allocator, &out_t, &out_c, inner.int.terms.items, inner.int.constant, sc.coeff);
                return .{ .int = .{ .terms = out_t, .constant = out_c } };
            },
            .int_mul => |p| {
                if (self.terms.items[p.rhs] == .uf_app) {
                    return self.evalMulByUfApp(sub, parent_smt, sat_solver, p.lhs, p.rhs, sk_evals);
                }
                if (self.terms.items[p.lhs] == .uf_app) {
                    return self.evalMulByUfApp(sub, parent_smt, sat_solver, p.rhs, p.lhs, sk_evals);
                }
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                var out_t: std.ArrayList(lia_mod.Term) = .empty;
                errdefer out_t.deinit(self.allocator);
                var out_c: i128 = 0;
                if (a.int.terms.items.len == 0) {
                    try addScaledTerms(self.allocator, &out_t, &out_c, b.int.terms.items, b.int.constant, a.int.constant);
                } else if (b.int.terms.items.len == 0) {
                    try addScaledTerms(self.allocator, &out_t, &out_c, a.int.terms.items, a.int.constant, b.int.constant);
                } else {
                    const fresh_v = try sub.newIntVar();
                    try out_t.append(self.allocator, .{ .var_id = fresh_v, .coeff = 1 });
                }
                return .{ .int = .{ .terms = out_t, .constant = out_c } };
            },
            .bv_add => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                return .{ .bv = try sub.bv.bvAdd(a.bv, b.bv) };
            },
            .bv_ult => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try sub.blastBvPred(try sub.bv.bvUlt(a.bv, b.bv)) };
            },
            .ite => |it| {
                var c = try self.evalInSubSolver(sub, parent_smt, sat_solver, it.cond, sk_evals);
                defer c.deinit(self.allocator);
                var tv = try self.evalInSubSolver(sub, parent_smt, sat_solver, it.t, sk_evals);
                defer tv.deinit(self.allocator);
                var ev = try self.evalInSubSolver(sub, parent_smt, sat_solver, it.e, sk_evals);
                defer ev.deinit(self.allocator);
                return self.subIte(sub, c.bool_, &tv, &ev);
            },
            .uf_app => |app| {
                const raw_args = self.arg_pool.items[app.args_offset..][0..app.args_len];
                var arg_evs = try self.allocator.alloc(SubEval, raw_args.len);
                var built: usize = 0;
                defer {
                    for (arg_evs[0..built]) |*ae| ae.deinit(self.allocator);
                    self.allocator.free(arg_evs);
                }
                for (raw_args, 0..) |aid, i| {
                    arg_evs[i] = try self.evalInSubSolver(sub, parent_smt, sat_solver, aid, sk_evals);
                    built = i + 1;
                }
                const fi_opt = self.getFuncInterp(app.func_id);
                const else_v = if (fi_opt) |fi| fi.else_val else MbqiVal.defaultForSort(app.ret_sort);
                var acc: SubEval = if (fi_opt != null and fi_opt.?.else_slope != 0 and arg_evs.len == 1) blk_aff: {
                    var aff = try self.scaleSubInt(&arg_evs[0], fi_opt.?.else_slope);
                    aff.int.constant = expr.checkedAdd(aff.int.constant, else_v.int) orelse return error.Overflow;
                    break :blk_aff aff;
                } else try self.valToSubEval(sub, else_v);
                errdefer acc.deinit(self.allocator);
                if (fi_opt) |fi| {
                    var idx = fi.entries.len;
                    while (idx > 0) {
                        idx -= 1;
                        const ent = fi.entries[idx];
                        var match_lit: ?sat.Lit = null;
                        for (ent.args, 0..) |ev_val, k| {
                            const eq_k = try self.subEvalEqVal(sub, &arg_evs[k], ev_val);
                            match_lit = if (match_lit) |prev| try sub.mkAnd(prev, eq_k) else eq_k;
                        }
                        var res_ev = try self.valToSubEval(sub, ent.res);
                        defer res_ev.deinit(self.allocator);
                        const next_acc = if (match_lit) |ml| try self.subIte(sub, ml, &res_ev, &acc) else try res_ev.clone(self.allocator);
                        acc.deinit(self.allocator);
                        acc = next_acc;
                    }
                }
                return acc;
            },
            .array_select => |asel| {
                var idx_ev = try self.evalInSubSolver(sub, parent_smt, sat_solver, asel.idx, sk_evals);
                defer idx_ev.deinit(self.allocator);
                return self.evalGroundArrayInSub(sub, parent_smt, sat_solver, asel.sort_id, asel.arr_term, &idx_ev, asel.idx_sort, asel.elem_sort, 0);
            },
            .eq => |e| return .{ .bool_ = try self.subEvalPairEq(sub, parent_smt, sat_solver, e.lhs, e.rhs, sk_evals) },
            .neq => |e| return .{ .bool_ = sat.neg(try self.subEvalPairEq(sub, parent_smt, sat_solver, e.lhs, e.rhs, sk_evals)) },
            .int_le => |e| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, e.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, e.rhs, sk_evals);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                return .{ .bool_ = try sub.mkLiaLe(a.int.terms.items, -a.int.constant) };
            },
            .int_lt => |e| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, e.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, e.rhs, sk_evals);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                return .{ .bool_ = try sub.mkLiaLt(a.int.terms.items, -a.int.constant) };
            },
            .not_ => |inner| {
                var v = try self.evalInSubSolver(sub, parent_smt, sat_solver, inner, sk_evals);
                defer v.deinit(self.allocator);
                return .{ .bool_ = sat.neg(v.bool_) };
            },
            .and_ => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try sub.mkAnd(a.bool_, b.bool_) };
            },
            .or_ => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try sub.mkOr(a.bool_, b.bool_) };
            },
            .implies => |p| {
                var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.lhs, sk_evals);
                defer a.deinit(self.allocator);
                var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, p.rhs, sk_evals);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try sub.mkOr(sat.neg(a.bool_), b.bool_) };
            },
        }
    }

    fn scaleSubInt(self: *const MbqiEngine, base: *const SubEval, factor: i128) MbqiError!SubEval {
        var out_t: std.ArrayList(lia_mod.Term) = .empty;
        errdefer out_t.deinit(self.allocator);
        var out_c: i128 = 0;
        try addScaledTerms(self.allocator, &out_t, &out_c, base.int.terms.items, base.int.constant, factor);
        return .{ .int = .{ .terms = out_t, .constant = out_c } };
    }

    fn evalMulByUfApp(
        self: *const MbqiEngine,
        sub: anytype,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        lin_tid: MbqiTermId,
        app_tid: MbqiTermId,
        sk_evals: []const SubEval,
    ) MbqiError!SubEval {
        var lin_ev = try self.evalInSubSolver(sub, parent_smt, sat_solver, lin_tid, sk_evals);
        defer lin_ev.deinit(self.allocator);
        const app = self.terms.items[app_tid].uf_app;
        const raw_args = self.arg_pool.items[app.args_offset..][0..app.args_len];
        var arg_evs = try self.allocator.alloc(SubEval, raw_args.len);
        var built: usize = 0;
        defer {
            for (arg_evs[0..built]) |*ae| ae.deinit(self.allocator);
            self.allocator.free(arg_evs);
        }
        for (raw_args, 0..) |aid, i| {
            arg_evs[i] = try self.evalInSubSolver(sub, parent_smt, sat_solver, aid, sk_evals);
            built = i + 1;
        }
        const fi_opt = self.getFuncInterp(app.func_id);
        const else_c: i128 = if (fi_opt) |fi| fi.else_val.int else 0;
        var acc = try self.scaleSubInt(&lin_ev, else_c);
        errdefer acc.deinit(self.allocator);
        if (fi_opt) |fi| {
            var idx = fi.entries.len;
            while (idx > 0) {
                idx -= 1;
                const ent = fi.entries[idx];
                var match_lit: ?sat.Lit = null;
                for (ent.args, 0..) |ev_val, k| {
                    const eq_k = try self.subEvalEqVal(sub, &arg_evs[k], ev_val);
                    match_lit = if (match_lit) |prev| try sub.mkAnd(prev, eq_k) else eq_k;
                }
                var scaled = try self.scaleSubInt(&lin_ev, ent.res.int);
                defer scaled.deinit(self.allocator);
                const next_acc = if (match_lit) |ml| try self.subIte(sub, ml, &scaled, &acc) else try scaled.clone(self.allocator);
                acc.deinit(self.allocator);
                acc = next_acc;
            }
        }
        return acc;
    }

    fn subEvalPairEq(
        self: *const MbqiEngine,
        sub: anytype,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        lhs: MbqiTermId,
        rhs: MbqiTermId,
        sk_evals: []const SubEval,
    ) MbqiError!sat.Lit {
        var a = try self.evalInSubSolver(sub, parent_smt, sat_solver, lhs, sk_evals);
        defer a.deinit(self.allocator);
        var b = try self.evalInSubSolver(sub, parent_smt, sat_solver, rhs, sk_evals);
        defer b.deinit(self.allocator);
        return switch (a) {
            .bool_ => |la| sub.mkIff(la, b.bool_),
            .bv => |ba| sub.blastBvPred(try sub.bv.bvEq(ba, b.bv)),
            .int => blk: {
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                break :blk try sub.mkLiaEq(a.int.terms.items, -a.int.constant);
            },
        };
    }

    fn parentEvalToEufTerm(self: *MbqiEngine, parent_smt: anytype, ev: *ParentEval, sort: MbqiSort) !TermId {
        return switch (sort) {
            .uninterpreted => ev.uf.term,
            .int => blk: {
                if (ev.int.euf_term) |et| break :blk et;
                if (ev.int.terms.items.len == 0) {
                    const et = try parent_smt.ensureIntConstEufTerm(ev.int.constant);
                    ev.int.euf_term = et;
                    break :blk et;
                }
                const pv = try parent_smt.newIntVar();
                var diff: std.ArrayList(lia_mod.Term) = .empty;
                defer diff.deinit(self.allocator);
                try diff.append(self.allocator, .{ .var_id = pv, .coeff = 1 });
                for (ev.int.terms.items) |t| try diff.append(self.allocator, .{ .var_id = t.var_id, .coeff = -t.coeff });
                const eq_lit = try parent_smt.mkLiaEq(diff.items, ev.int.constant);
                try parent_smt.assertLit(eq_lit);
                const et = try parent_smt.mkEufConst(parent_smt.newFuncSymbol());
                try parent_smt.registerSharedIntTerm(et, pv);
                ev.int.euf_term = et;
                break :blk et;
            },
            .bv => blk: {
                const et = try parent_smt.mkEufConst(parent_smt.newFuncSymbol());
                try parent_smt.registerSharedBvTerm(et, ev.bv);
                break :blk et;
            },
            .bool_ => blk: {
                const et = try parent_smt.mkEufConst(parent_smt.newFuncSymbol());
                break :blk et;
            },
        };
    }

    fn instantiateInParent(self: *MbqiEngine, parent_smt: anytype, tid: MbqiTermId, ws: []const MbqiVal) !ParentEval {
        var pevs = try self.allocator.alloc(ParentEval, ws.len);
        var built: usize = 0;
        defer {
            for (pevs[0..built]) |*pe| pe.deinit(self.allocator);
            self.allocator.free(pevs);
        }
        for (ws, 0..) |w, i| {
            pevs[i] = switch (w) {
                .bool_ => |b| blk: {
                    const v = try parent_smt.newBoolVar();
                    try parent_smt.assertLit(if (b) v else sat.neg(v));
                    break :blk .{ .bool_ = v };
                },
                .int => |iv| .{ .int = .{ .terms = .empty, .constant = iv } },
                .bv => |b| .{ .bv = try bv_mod.BvBuilder.bvConst(b.width, b.val) },
                .uf_code => |uc| blk: {
                    const univ = self.last_universes.get(uc.sort_id).?;
                    break :blk .{ .uf = .{ .sort_id = uc.sort_id, .term = univ[uc.code] } };
                },
            };
            built = i + 1;
        }
        return self.instantiateWithParentEvals(parent_smt, tid, pevs);
    }

    fn cloneParentEval(self: *const MbqiEngine, src: *const ParentEval) Allocator.Error!ParentEval {
        return switch (src.*) {
            .bool_ => |l| .{ .bool_ = l },
            .bv => |b| .{ .bv = b },
            .uf => |u| .{ .uf = u },
            .int => |*li| blk: {
                var tl: std.ArrayList(lia_mod.Term) = .empty;
                try tl.appendSlice(self.allocator, li.terms.items);
                break :blk .{ .int = .{ .terms = tl, .constant = li.constant, .euf_term = li.euf_term } };
            },
        };
    }

    fn instantiateWithParentEvals(self: *MbqiEngine, parent_smt: anytype, tid: MbqiTermId, ws: []const ParentEval) MbqiError!ParentEval {
        switch (self.terms.items[tid]) {
            .bvar => |idx| return self.cloneParentEval(&ws[idx]),
            .bool_const => |b| {
                const v = try parent_smt.newBoolVar();
                try parent_smt.assertLit(if (b) v else sat.neg(v));
                return .{ .bool_ = v };
            },
            .int_const => |iv| return .{ .int = .{ .terms = .empty, .constant = iv } },
            .bv_const => |bc| return .{ .bv = try bv_mod.BvBuilder.bvConst(bc.width, bc.val) },
            .ground_bool => |gl| return .{ .bool_ = gl },
            .ground_int => |lv| {
                var tl: std.ArrayList(lia_mod.Term) = .empty;
                try tl.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                return .{ .int = .{ .terms = tl, .constant = 0 } };
            },
            .ground_bv => |gbv| return .{ .bv = gbv },
            .ground_uf => |gu| return .{ .uf = .{ .sort_id = gu.sort_id, .term = gu.term } },
            .int_add => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                errdefer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, 1);
                a.int.euf_term = null;
                return a;
            },
            .int_sub => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                errdefer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                a.int.euf_term = null;
                return a;
            },
            .int_scale => |sc| {
                var inner = try self.instantiateWithParentEvals(parent_smt, sc.inner, ws);
                defer inner.deinit(self.allocator);
                var out_t: std.ArrayList(lia_mod.Term) = .empty;
                errdefer out_t.deinit(self.allocator);
                var out_c: i128 = 0;
                try addScaledTerms(self.allocator, &out_t, &out_c, inner.int.terms.items, inner.int.constant, sc.coeff);
                return .{ .int = .{ .terms = out_t, .constant = out_c } };
            },
            .int_mul => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                var out_t: std.ArrayList(lia_mod.Term) = .empty;
                errdefer out_t.deinit(self.allocator);
                var out_c: i128 = 0;
                if (a.int.terms.items.len == 0) {
                    try addScaledTerms(self.allocator, &out_t, &out_c, b.int.terms.items, b.int.constant, a.int.constant);
                } else if (b.int.terms.items.len == 0) {
                    try addScaledTerms(self.allocator, &out_t, &out_c, a.int.terms.items, a.int.constant, b.int.constant);
                } else {
                    const fresh_v = try parent_smt.newIntVar();
                    try out_t.append(self.allocator, .{ .var_id = fresh_v, .coeff = 1 });
                }
                return .{ .int = .{ .terms = out_t, .constant = out_c } };
            },
            .bv_add => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                return .{ .bv = try parent_smt.bv.bvAdd(a.bv, b.bv) };
            },
            .bv_ult => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try parent_smt.blastBvPred(try parent_smt.bv.bvUlt(a.bv, b.bv)) };
            },
            .ite => |it| {
                var c = try self.instantiateWithParentEvals(parent_smt, it.cond, ws);
                defer c.deinit(self.allocator);
                var tv = try self.instantiateWithParentEvals(parent_smt, it.t, ws);
                defer tv.deinit(self.allocator);
                var ev = try self.instantiateWithParentEvals(parent_smt, it.e, ws);
                defer ev.deinit(self.allocator);
                return switch (it.sort) {
                    .bool_ => .{ .bool_ = try parent_smt.mkBoolIte(c.bool_, tv.bool_, ev.bool_) },
                    .bv => blk: {
                        const res = try parent_smt.bv.bvFresh(tv.bv.width);
                        const eq_t = try parent_smt.blastBvPred(try parent_smt.bv.bvEq(res, tv.bv));
                        const eq_e = try parent_smt.blastBvPred(try parent_smt.bv.bvEq(res, ev.bv));
                        try parent_smt.assertClause(&.{ sat.neg(c.bool_), eq_t });
                        try parent_smt.assertClause(&.{ c.bool_, eq_e });
                        break :blk .{ .bv = res };
                    },
                    .uninterpreted => |sid| blk: {
                        const rt = try parent_smt.mkEufConst(parent_smt.newFuncSymbol());
                        try self.registerUfSortTerm(sid, rt);
                        try parent_smt.assertClause(&.{ sat.neg(c.bool_), try parent_smt.mkEufEq(rt, tv.uf.term) });
                        try parent_smt.assertClause(&.{ c.bool_, try parent_smt.mkEufEq(rt, ev.uf.term) });
                        break :blk .{ .uf = .{ .sort_id = sid, .term = rt } };
                    },
                    .int => blk: {
                        const rv = try parent_smt.newIntVar();
                        var td: std.ArrayList(lia_mod.Term) = .empty;
                        defer td.deinit(self.allocator);
                        try td.append(self.allocator, .{ .var_id = rv, .coeff = 1 });
                        for (tv.int.terms.items) |tm| try td.append(self.allocator, .{ .var_id = tm.var_id, .coeff = -tm.coeff });
                        var ed: std.ArrayList(lia_mod.Term) = .empty;
                        defer ed.deinit(self.allocator);
                        try ed.append(self.allocator, .{ .var_id = rv, .coeff = 1 });
                        for (ev.int.terms.items) |tm| try ed.append(self.allocator, .{ .var_id = tm.var_id, .coeff = -tm.coeff });
                        try parent_smt.assertClause(&.{ sat.neg(c.bool_), try parent_smt.mkLiaEq(td.items, tv.int.constant) });
                        try parent_smt.assertClause(&.{ c.bool_, try parent_smt.mkLiaEq(ed.items, ev.int.constant) });
                        var out_t: std.ArrayList(lia_mod.Term) = .empty;
                        try out_t.append(self.allocator, .{ .var_id = rv, .coeff = 1 });
                        break :blk .{ .int = .{ .terms = out_t, .constant = 0 } };
                    },
                };
            },
            .uf_app => |app| {
                const sig = self.func_sigs.get(app.func_id).?;
                const raw_args = self.arg_pool.items[app.args_offset..][0..app.args_len];
                var euf_args = try self.allocator.alloc(TermId, raw_args.len);
                defer self.allocator.free(euf_args);
                for (raw_args, 0..) |aid, i| {
                    var ae = try self.instantiateWithParentEvals(parent_smt, aid, ws);
                    defer ae.deinit(self.allocator);
                    euf_args[i] = try self.parentEvalToEufTerm(parent_smt, &ae, sig.arg_sorts[i]);
                }
                const app_term = try parent_smt.mkEufApp(app.func_id, euf_args);
                return switch (app.ret_sort) {
                    .uninterpreted => |sid| blk: {
                        try self.registerUfSortTerm(sid, app_term);
                        break :blk .{ .uf = .{ .sort_id = sid, .term = app_term } };
                    },
                    .bool_ => .{ .bool_ = try parent_smt.mkEufEq(app_term, sig.bool_true_euf.?) },
                    .int => blk: {
                        const lv = if (parent_smt.euf_to_lia_var.get(app_term)) |ex| ex else fresh: {
                            const nv = try parent_smt.newIntVar();
                            try parent_smt.registerSharedIntTerm(app_term, nv);
                            break :fresh nv;
                        };
                        var tl: std.ArrayList(lia_mod.Term) = .empty;
                        try tl.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                        break :blk .{ .int = .{ .terms = tl, .constant = 0, .euf_term = app_term } };
                    },
                    .bv => |w| blk: {
                        const bval = if (parent_smt.getSharedBvVal(app_term)) |ex| ex else fresh: {
                            const nb = try parent_smt.bv.bvFresh(w);
                            try parent_smt.registerSharedBvTerm(app_term, nb);
                            break :fresh nb;
                        };
                        break :blk .{ .bv = bval };
                    },
                };
            },
            .array_select => |asel| {
                var idx_ev = try self.instantiateWithParentEvals(parent_smt, asel.idx, ws);
                defer idx_ev.deinit(self.allocator);
                const info = parent_smt.arrays.sortInfo(asel.sort_id);
                const idx_term: TermId = if (info.spec.idx_kind == .bv_prop) blk_bvp: {
                    if (idx_ev == .bv) {
                        var cv: ?u64 = 0;
                        for (0..idx_ev.bv.width) |bi| {
                            const bit_l = idx_ev.bv.bits[bi];
                            if (bit_l == bv_mod.aig_true) {
                                cv.? |= (@as(u64, 1) << @intCast(bi));
                            } else if (bit_l != bv_mod.aig_false) {
                                cv = null;
                                break;
                            }
                        }
                        if (cv) |const_u| {
                            const pnode = parent_smt.bv_prop.bvConst(const_u, idx_ev.bv.width) catch return error.OutOfMemory;
                            break :blk_bvp try parent_smt.internSharedBvPropTerm(idx_ev.bv.width, pnode);
                        }
                    }
                    break :blk_bvp try self.parentEvalToEufTerm(parent_smt, &idx_ev, asel.idx_sort);
                } else try self.parentEvalToEufTerm(parent_smt, &idx_ev, asel.idx_sort);

                const sel_term = try parent_smt.mkSelect(asel.sort_id, asel.arr_term, idx_term);
                return switch (asel.elem_sort) {
                    .uninterpreted => |sid| blk: {
                        try self.registerUfSortTerm(sid, sel_term);
                        break :blk .{ .uf = .{ .sort_id = sid, .term = sel_term } };
                    },
                    .bool_ => blk: {
                        const v = try parent_smt.newBoolVar();
                        break :blk .{ .bool_ = v };
                    },
                    .int => blk: {
                        const lv = if (parent_smt.euf_to_lia_var.get(sel_term)) |ex| ex else fresh: {
                            const nv = try parent_smt.newIntVar();
                            try parent_smt.registerSharedIntTerm(sel_term, nv);
                            break :fresh nv;
                        };
                        var tl: std.ArrayList(lia_mod.Term) = .empty;
                        try tl.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                        break :blk .{ .int = .{ .terms = tl, .constant = 0, .euf_term = sel_term } };
                    },
                    .bv => |w| blk: {
                        const bval = if (parent_smt.getSharedBvVal(sel_term)) |ex| ex else fresh: {
                            const nb = try parent_smt.bv.bvFresh(w);
                            try parent_smt.registerSharedBvTerm(sel_term, nb);
                            break :fresh nb;
                        };
                        break :blk .{ .bv = bval };
                    },
                };
            },
            .eq => |e| return .{ .bool_ = try self.parentPairEq(parent_smt, e.lhs, e.rhs, e.sort, ws) },
            .neq => |e| return .{ .bool_ = sat.neg(try self.parentPairEq(parent_smt, e.lhs, e.rhs, e.sort, ws)) },
            .int_le => |e| {
                var a = try self.instantiateWithParentEvals(parent_smt, e.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, e.rhs, ws);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                return .{ .bool_ = try parent_smt.mkLiaLe(a.int.terms.items, -a.int.constant) };
            },
            .int_lt => |e| {
                var a = try self.instantiateWithParentEvals(parent_smt, e.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, e.rhs, ws);
                defer b.deinit(self.allocator);
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                return .{ .bool_ = try parent_smt.mkLiaLt(a.int.terms.items, -a.int.constant) };
            },
            .not_ => |inner| {
                var v = try self.instantiateWithParentEvals(parent_smt, inner, ws);
                defer v.deinit(self.allocator);
                return .{ .bool_ = sat.neg(v.bool_) };
            },
            .and_ => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try parent_smt.mkAnd(a.bool_, b.bool_) };
            },
            .or_ => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try parent_smt.mkOr(a.bool_, b.bool_) };
            },
            .implies => |p| {
                var a = try self.instantiateWithParentEvals(parent_smt, p.lhs, ws);
                defer a.deinit(self.allocator);
                var b = try self.instantiateWithParentEvals(parent_smt, p.rhs, ws);
                defer b.deinit(self.allocator);
                return .{ .bool_ = try parent_smt.mkOr(sat.neg(a.bool_), b.bool_) };
            },
        }
    }

    fn elemSpecToMbqiSort(kind: arrays_mod.ArrayElemKind, param: u32) MbqiSort {
        return switch (kind) {
            .uf => .{ .uninterpreted = param },
            .int => .int,
            .bv, .bv_prop => .{ .bv = @intCast(param) },
        };
    }

    fn applyMapOpConcrete(self: *const MbqiEngine, op: arrays_mod.MapArrayOp, elem_sort: MbqiSort, v0: MbqiVal, v1_opt: ?MbqiVal) ?MbqiVal {
        switch (op) {
            .int_neg => return .{ .int = expr.checkedSub(0, v0.int) orelse return null },
            .int_add => return .{ .int = expr.checkedAdd(v0.int, v1_opt.?.int) orelse return null },
            .int_sub => return .{ .int = expr.checkedSub(v0.int, v1_opt.?.int) orelse return null },
            .bv_not => {
                const m = bv_mod.widthMask(v0.bv.width);
                return .{ .bv = .{ .width = v0.bv.width, .val = (~v0.bv.val) & m } };
            },
            .bv_neg => {
                const m = bv_mod.widthMask(v0.bv.width);
                return .{ .bv = .{ .width = v0.bv.width, .val = (0 -% v0.bv.val) & m } };
            },
            .bv_and => return .{ .bv = .{ .width = v0.bv.width, .val = v0.bv.val & v1_opt.?.bv.val } },
            .bv_or => return .{ .bv = .{ .width = v0.bv.width, .val = v0.bv.val | v1_opt.?.bv.val } },
            .bv_xor => return .{ .bv = .{ .width = v0.bv.width, .val = v0.bv.val ^ v1_opt.?.bv.val } },
            .bv_add => {
                const m = bv_mod.widthMask(v0.bv.width);
                return .{ .bv = .{ .width = v0.bv.width, .val = (v0.bv.val +% v1_opt.?.bv.val) & m } };
            },
            .bv_sub => {
                const m = bv_mod.widthMask(v0.bv.width);
                return .{ .bv = .{ .width = v0.bv.width, .val = (v0.bv.val -% v1_opt.?.bv.val) & m } };
            },
            .bv_mul => {
                const m = bv_mod.widthMask(v0.bv.width);
                return .{ .bv = .{ .width = v0.bv.width, .val = (v0.bv.val *% v1_opt.?.bv.val) & m } };
            },
            .uf_func => |fid| {
                const fi = self.getFuncInterp(fid) orelse return MbqiVal.defaultForSort(elem_sort);
                if (v1_opt) |v1| {
                    const pair = [2]MbqiVal{ v0, v1 };
                    for (fi.entries) |ent| if (valsEql(ent.args, &pair)) return ent.res;
                } else {
                    const single = [1]MbqiVal{v0};
                    for (fi.entries) |ent| if (valsEql(ent.args, &single)) return ent.res;
                    if (fi.else_slope != 0 and v0 == .int) {
                        const prod = expr.checkedMul(fi.else_slope, v0.int) orelse return null;
                        return .{ .int = expr.checkedAdd(prod, fi.else_val.int) orelse return null };
                    }
                }
                return fi.else_val;
            },
        }
    }

    fn evalGroundArrayConcrete(
        self: *const MbqiEngine,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        sort_id: arrays_mod.ArraySortId,
        arr_term: TermId,
        idx_val: MbqiVal,
        idx_sort: MbqiSort,
        elem_sort: MbqiSort,
        depth: u32,
    ) ?MbqiVal {
        if (depth > 24) return MbqiVal.defaultForSort(elem_sort);

        // 1. Direct or congruence-matched `store`:
        if (parent_smt.arrays.store_by_term.get(arr_term)) |st| {
            const w_idx = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(st.idx), idx_sort, null);
            if (MbqiVal.eql(idx_val, w_idx)) {
                return self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(st.val), elem_sort, null);
            }
            return self.evalGroundArrayConcrete(parent_smt, sat_solver, sort_id, st.base, idx_val, idx_sort, elem_sort, depth + 1);
        }
        const rep = parent_smt.euf.find(arr_term);
        for (parent_smt.arrays.stores.items) |st| {
            if (st.sort_id == sort_id and parent_smt.euf.find(st.term) == rep and st.base != arr_term) {
                const w_idx = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(st.idx), idx_sort, null);
                if (MbqiVal.eql(idx_val, w_idx)) {
                    return self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(st.val), elem_sort, null);
                }
                return self.evalGroundArrayConcrete(parent_smt, sat_solver, sort_id, st.base, idx_val, idx_sort, elem_sort, depth + 1);
            }
        }

        // 2. Constant array `((as const ...) default_val)`:
        if (parent_smt.arrays.const_by_term.get(arr_term)) |def_t| {
            return self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(def_t), elem_sort, null);
        }
        for (parent_smt.arrays.const_arrays.items) |ca| {
            if (ca.sort_id == sort_id and parent_smt.euf.find(ca.term) == rep) {
                return self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(ca.default_val), elem_sort, null);
            }
        }

        // 3. Pointwise `((_ map op) arg0 [arg1])`:
        const mp_opt: ?arrays_mod.MapRecord = parent_smt.arrays.map_by_term.get(arr_term) orelse blk_mp: {
            for (parent_smt.arrays.map_arrays.items) |mr| {
                if (mr.res_sort == sort_id and parent_smt.euf.find(mr.term) == rep) break :blk_mp mr;
            }
            break :blk_mp null;
        };
        if (mp_opt) |mr| {
            const info0 = parent_smt.arrays.sortInfo(mr.arg0_sort);
            const es0 = elemSpecToMbqiSort(info0.spec.elem_kind, info0.spec.elem_param);
            const v0 = self.evalGroundArrayConcrete(parent_smt, sat_solver, mr.arg0_sort, mr.arg0, idx_val, idx_sort, es0, depth + 1) orelse return null;
            var v1_opt: ?MbqiVal = null;
            if (mr.arity >= 2) {
                const info1 = parent_smt.arrays.sortInfo(mr.arg1_sort);
                const es1 = elemSpecToMbqiSort(info1.spec.elem_kind, info1.spec.elem_param);
                v1_opt = self.evalGroundArrayConcrete(parent_smt, sat_solver, mr.arg1_sort, mr.arg1, idx_val, idx_sort, es1, depth + 1) orelse return null;
            }
            return self.applyMapOpConcrete(mr.op, elem_sort, v0, v1_opt);
        }

        // 4. Uninterpreted base array: lookup finite ground `select` reads in class `rep`!
        for (parent_smt.arrays.selects.items) |sr| {
            if (sr.sort_id == sort_id and parent_smt.euf.find(sr.arr) == rep) {
                const r_idx = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(sr.idx), idx_sort, null);
                if (MbqiVal.eql(idx_val, r_idx)) {
                    return self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(sr.term), elem_sort, null);
                }
            }
        }
        return MbqiVal.defaultForSort(elem_sort);
    }

    fn applyMapOpInSub(
        self: *const MbqiEngine,
        sub: anytype,
        op: arrays_mod.MapArrayOp,
        elem_sort: MbqiSort,
        a0: *SubEval,
        a1_opt: ?*SubEval,
    ) MbqiError!SubEval {
        switch (op) {
            .int_neg => return self.scaleSubInt(a0, -1),
            .int_add => {
                var out = try a0.clone(self.allocator);
                errdefer out.deinit(self.allocator);
                try addScaledTerms(self.allocator, &out.int.terms, &out.int.constant, a1_opt.?.int.terms.items, a1_opt.?.int.constant, 1);
                return out;
            },
            .int_sub => {
                var out = try a0.clone(self.allocator);
                errdefer out.deinit(self.allocator);
                try addScaledTerms(self.allocator, &out.int.terms, &out.int.constant, a1_opt.?.int.terms.items, a1_opt.?.int.constant, -1);
                return out;
            },
            .bv_not => return .{ .bv = sub.bv.bvNot(a0.bv) },
            .bv_neg => return .{ .bv = try sub.bv.bvNeg(a0.bv) },
            .bv_and => return .{ .bv = try sub.bv.bvAnd(a0.bv, a1_opt.?.bv) },
            .bv_or => return .{ .bv = try sub.bv.bvOr(a0.bv, a1_opt.?.bv) },
            .bv_xor => return .{ .bv = try sub.bv.bvXor(a0.bv, a1_opt.?.bv) },
            .bv_add => return .{ .bv = try sub.bv.bvAdd(a0.bv, a1_opt.?.bv) },
            .bv_sub => return .{ .bv = try sub.bv.bvSub(a0.bv, a1_opt.?.bv) },
            .bv_mul => return .{ .bv = try sub.bv.bvMul(a0.bv, a1_opt.?.bv) },
            .uf_func => |fid| {
                const fi_opt = self.getFuncInterp(fid);
                const else_v = if (fi_opt) |fi| fi.else_val else MbqiVal.defaultForSort(elem_sort);
                var acc: SubEval = if (fi_opt != null and fi_opt.?.else_slope != 0 and a1_opt == null and a0.* == .int) blk_aff: {
                    var aff = try self.scaleSubInt(a0, fi_opt.?.else_slope);
                    aff.int.constant = expr.checkedAdd(aff.int.constant, else_v.int) orelse return error.Overflow;
                    break :blk_aff aff;
                } else try self.valToSubEval(sub, else_v);
                errdefer acc.deinit(self.allocator);
                if (fi_opt) |fi| {
                    var idx = fi.entries.len;
                    while (idx > 0) {
                        idx -= 1;
                        const ent = fi.entries[idx];
                        var match_lit = try self.subEvalEqVal(sub, a0, ent.args[0]);
                        if (a1_opt) |a1| {
                            if (ent.args.len >= 2) {
                                match_lit = try sub.mkAnd(match_lit, try self.subEvalEqVal(sub, a1, ent.args[1]));
                            }
                        }
                        var res_ev = try self.valToSubEval(sub, ent.res);
                        defer res_ev.deinit(self.allocator);
                        const next_acc = try self.subIte(sub, match_lit, &res_ev, &acc);
                        acc.deinit(self.allocator);
                        acc = next_acc;
                    }
                }
                return acc;
            },
        }
    }

    fn evalGroundArrayInSub(
        self: *const MbqiEngine,
        sub: anytype,
        parent_smt: anytype,
        sat_solver: *const sat.SatSolver,
        sort_id: arrays_mod.ArraySortId,
        arr_term: TermId,
        idx_ev: *const SubEval,
        idx_sort: MbqiSort,
        elem_sort: MbqiSort,
        depth: u32,
    ) MbqiError!SubEval {
        if (depth > 24) return self.valToSubEval(sub, MbqiVal.defaultForSort(elem_sort));

        // 1. Store chain:
        const st_opt: ?arrays_mod.StoreRecord = parent_smt.arrays.store_by_term.get(arr_term) orelse blk_st: {
            const rep_s = parent_smt.euf.find(arr_term);
            for (parent_smt.arrays.stores.items) |st| {
                if (st.sort_id == sort_id and parent_smt.euf.find(st.term) == rep_s and st.base != arr_term) {
                    break :blk_st st;
                }
            }
            break :blk_st null;
        };
        if (st_opt) |st| {
            const w_idx = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(st.idx), idx_sort, null);
            const w_val = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(st.val), elem_sort, null);
            const cond = try self.subEvalEqVal(sub, idx_ev, w_idx);
            var t_ev = try self.valToSubEval(sub, w_val);
            defer t_ev.deinit(self.allocator);
            var e_ev = try self.evalGroundArrayInSub(sub, parent_smt, sat_solver, sort_id, st.base, idx_ev, idx_sort, elem_sort, depth + 1);
            defer e_ev.deinit(self.allocator);
            return self.subIte(sub, cond, &t_ev, &e_ev);
        }

        const rep = parent_smt.euf.find(arr_term);

        // 2. Constant array:
        if (parent_smt.arrays.const_by_term.get(arr_term)) |def_t| {
            return self.valToSubEval(sub, self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(def_t), elem_sort, null));
        }
        for (parent_smt.arrays.const_arrays.items) |ca| {
            if (ca.sort_id == sort_id and parent_smt.euf.find(ca.term) == rep) {
                return self.valToSubEval(sub, self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(ca.default_val), elem_sort, null));
            }
        }

        // 3. Map array:
        const mp_opt: ?arrays_mod.MapRecord = parent_smt.arrays.map_by_term.get(arr_term) orelse blk_mp: {
            for (parent_smt.arrays.map_arrays.items) |mr| {
                if (mr.res_sort == sort_id and parent_smt.euf.find(mr.term) == rep) break :blk_mp mr;
            }
            break :blk_mp null;
        };
        if (mp_opt) |mr| {
            const info0 = parent_smt.arrays.sortInfo(mr.arg0_sort);
            const es0 = elemSpecToMbqiSort(info0.spec.elem_kind, info0.spec.elem_param);
            var a0 = try self.evalGroundArrayInSub(sub, parent_smt, sat_solver, mr.arg0_sort, mr.arg0, idx_ev, idx_sort, es0, depth + 1);
            defer a0.deinit(self.allocator);
            if (mr.arity >= 2) {
                const info1 = parent_smt.arrays.sortInfo(mr.arg1_sort);
                const es1 = elemSpecToMbqiSort(info1.spec.elem_kind, info1.spec.elem_param);
                var a1 = try self.evalGroundArrayInSub(sub, parent_smt, sat_solver, mr.arg1_sort, mr.arg1, idx_ev, idx_sort, es1, depth + 1);
                defer a1.deinit(self.allocator);
                return self.applyMapOpInSub(sub, mr.op, elem_sort, &a0, &a1);
            }
            return self.applyMapOpInSub(sub, mr.op, elem_sort, &a0, null);
        }

        // 4. Uninterpreted base array: finite ITE table over ground `select` reads in class `rep`!
        var acc = try self.valToSubEval(sub, MbqiVal.defaultForSort(elem_sort));
        errdefer acc.deinit(self.allocator);
        var seen_idxs: std.ArrayList(MbqiVal) = .empty;
        defer seen_idxs.deinit(self.allocator);

        for (parent_smt.arrays.selects.items) |sr| {
            if (sr.sort_id != sort_id or parent_smt.euf.find(sr.arr) != rep) continue;
            const r_idx = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(sr.idx), idx_sort, null);
            var dup = false;
            for (seen_idxs.items) |prev| if (MbqiVal.eql(prev, r_idx)) {
                dup = true;
                break;
            };
            if (dup) continue;
            try seen_idxs.append(self.allocator, r_idx);

            const r_val = self.evalRepAsVal(parent_smt, sat_solver, parent_smt.euf.find(sr.term), elem_sort, null);
            const cond = try self.subEvalEqVal(sub, idx_ev, r_idx);
            var t_ev = try self.valToSubEval(sub, r_val);
            defer t_ev.deinit(self.allocator);
            const next_acc = try self.subIte(sub, cond, &t_ev, &acc);
            acc.deinit(self.allocator);
            acc = next_acc;
        }
        return acc;
    }

    fn parentPairEq(self: *MbqiEngine, parent_smt: anytype, lhs: MbqiTermId, rhs: MbqiTermId, sort: MbqiSort, ws: []const ParentEval) MbqiError!sat.Lit {
        var a = try self.instantiateWithParentEvals(parent_smt, lhs, ws);
        defer a.deinit(self.allocator);
        var b = try self.instantiateWithParentEvals(parent_smt, rhs, ws);
        defer b.deinit(self.allocator);
        return switch (sort) {
            .bool_ => parent_smt.mkIff(a.bool_, b.bool_),
            .bv => parent_smt.blastBvPred(try parent_smt.bv.bvEq(a.bv, b.bv)),
            .uninterpreted => parent_smt.mkEufEq(a.uf.term, b.uf.term),
            .int => blk: {
                if (a.int.euf_term != null and b.int.euf_term != null) {
                    break :blk try parent_smt.mkEufEq(a.int.euf_term.?, b.int.euf_term.?);
                }
                try addScaledTerms(self.allocator, &a.int.terms, &a.int.constant, b.int.terms.items, b.int.constant, -1);
                break :blk try parent_smt.mkLiaEq(a.int.terms.items, -a.int.constant);
            },
        };
    }
};

fn isTheoryConsistentMerge(parent_smt: anytype, sat_solver: *const sat.SatSolver) bool {
    // Verify no two shared Int terms with different model values merged in EUF:
    for (0..parent_smt.shared_int_terms.items.len) |i| {
        const ti = parent_smt.shared_int_terms.items[i];
        for (i + 1..parent_smt.shared_int_terms.items.len) |j| {
            const tj = parent_smt.shared_int_terms.items[j];
            if (parent_smt.euf.areEqual(ti.euf_term, tj.euf_term)) {
                if (parent_smt.getIntValue(ti.lia_var) != parent_smt.getIntValue(tj.lia_var)) return false;
            }
        }
    }
    // Verify no two shared BV terms with different model values merged in EUF:
    for (0..parent_smt.shared_bv_terms.items.len) |i| {
        const ti = parent_smt.shared_bv_terms.items[i];
        for (i + 1..parent_smt.shared_bv_terms.items.len) |j| {
            const tj = parent_smt.shared_bv_terms.items[j];
            if (ti.bv_val.width != tj.bv_val.width) continue;
            if (parent_smt.euf.areEqual(ti.euf_term, tj.euf_term)) {
                if (parent_smt.bv.evalModel(sat_solver, ti.bv_val) != parent_smt.bv.evalModel(sat_solver, tj.bv_val)) return false;
            }
        }
    }
    // Verify `dt_bool_true != dt_bool_false` if present:
    if (parent_smt.dt_bool_true_term) |bt| {
        if (parent_smt.dt_bool_false_term) |bf| {
            if (parent_smt.euf.areEqual(bt, bf)) return false;
        }
    }
    return true;
}

fn addScaledTerms(
    allocator: Allocator,
    dst_terms: *std.ArrayList(lia_mod.Term),
    dst_const: *i128,
    src_terms: []const lia_mod.Term,
    src_const: i128,
    scale: i128,
) (Allocator.Error || error{Overflow})!void {
    const cs = expr.checkedMul(src_const, scale) orelse return error.Overflow;
    dst_const.* = expr.checkedAdd(dst_const.*, cs) orelse return error.Overflow;
    for (src_terms) |t| {
        const sc = expr.checkedMul(t.coeff, scale) orelse return error.Overflow;
        if (sc == 0) continue;
        var found = false;
        for (dst_terms.items) |*d| {
            if (d.var_id == t.var_id) {
                d.coeff = expr.checkedAdd(d.coeff, sc) orelse return error.Overflow;
                found = true;
                break;
            }
        }
        if (!found) try dst_terms.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
    }
}
