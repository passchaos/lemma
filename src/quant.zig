const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");

pub const PatTermId = u32;
pub const PatFormulaId = u32;
pub const TermId = euf_mod.TermId;

pub const PatTerm = union(enum) {
    bvar: u32,
    ground: TermId,
    app: struct {
        func_id: u32,
        args_offset: u32,
        args_len: u32,
    },
};

pub const PatFormula = union(enum) {
    bool_const: bool,
    eq: struct { lhs: PatTermId, rhs: PatTermId },
    neq: struct { lhs: PatTermId, rhs: PatTermId },
    not_: PatFormulaId,
    and_: struct { lhs: PatFormulaId, rhs: PatFormulaId },
    or_: struct { lhs: PatFormulaId, rhs: PatFormulaId },
    implies: struct { lhs: PatFormulaId, rhs: PatFormulaId },
};

pub const QuantAxiom = struct {
    guard_lit: sat.Lit,
    num_vars: u32,
    triggers: []PatTermId,
    body: PatFormulaId,
};

pub const MatchBinding = struct {
    axiom_idx: u32,
    subst: []TermId, // length == axiom.num_vars (canonical EUF representatives)
};

/// Trigger-based E-Matching Quantifier Instantiation Engine operating modulo
/// `EufSolver` equivalence classes, with automatic trigger extraction and
/// canonical deduplication.
pub const QuantEngine = struct {
    allocator: Allocator,
    pat_terms: std.ArrayList(PatTerm) = .empty,
    pat_args: std.ArrayList(PatTermId) = .empty,
    pat_formulas: std.ArrayList(PatFormula) = .empty,
    axioms: std.ArrayList(QuantAxiom) = .empty,

    // Deduplication table of already-instantiated `(axiom_idx, canonical_subst)` tuples.
    seen_hashes: std.AutoHashMapUnmanaged(u64, void) = .empty,
    total_instances: usize = 0,
    max_instances: usize = 512,
    max_rounds: u32 = 8,

    pub fn init(allocator: Allocator) QuantEngine {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *QuantEngine) void {
        for (self.axioms.items) |ax| self.allocator.free(ax.triggers);
        self.axioms.deinit(self.allocator);
        self.pat_terms.deinit(self.allocator);
        self.pat_args.deinit(self.allocator);
        self.pat_formulas.deinit(self.allocator);
        self.seen_hashes.deinit(self.allocator);
    }

    pub fn hasAxioms(self: *const QuantEngine) bool {
        return self.axioms.items.len > 0;
    }

    pub fn resetDeduplication(self: *QuantEngine) void {
        self.seen_hashes.clearRetainingCapacity();
        self.total_instances = 0;
    }

    // --- Pattern AST Builders ---

    pub fn mkBVar(self: *QuantEngine, idx: u32) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .bvar = idx });
        return id;
    }

    pub fn mkGround(self: *QuantEngine, t: TermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .ground = t });
        return id;
    }

    pub fn mkPatApp(self: *QuantEngine, func_id: u32, args: []const PatTermId) Allocator.Error!PatTermId {
        const off: u32 = @intCast(self.pat_args.items.len);
        try self.pat_args.appendSlice(self.allocator, args);
        errdefer self.pat_args.shrinkRetainingCapacity(off);
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .app = .{
            .func_id = func_id,
            .args_offset = off,
            .args_len = @intCast(args.len),
        } });
        return id;
    }

    pub fn mkFConst(self: *QuantEngine, val: bool) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .bool_const = val });
        return id;
    }

    pub fn mkFEq(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .eq = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFNeq(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .neq = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFNot(self: *QuantEngine, inner: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .not_ = inner });
        return id;
    }

    pub fn mkFAnd(self: *QuantEngine, lhs: PatFormulaId, rhs: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .and_ = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFOr(self: *QuantEngine, lhs: PatFormulaId, rhs: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .or_ = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFImplies(self: *QuantEngine, lhs: PatFormulaId, rhs: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .implies = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    /// Registers a quantified axiom. If `explicit_triggers` is empty, automatically extracts
    /// minimal covering trigger(s) from the body's `app` subterms!
    pub fn addAxiom(
        self: *QuantEngine,
        guard_lit: sat.Lit,
        num_vars: u32,
        explicit_triggers: []const PatTermId,
        body: PatFormulaId,
    ) Allocator.Error!void {
        const triggers = if (explicit_triggers.len > 0)
            try self.allocator.dupe(PatTermId, explicit_triggers)
        else
            try self.autoSelectTriggers(num_vars, body);
        errdefer self.allocator.free(triggers);

        try self.axioms.append(self.allocator, .{
            .guard_lit = guard_lit,
            .num_vars = num_vars,
            .triggers = triggers,
            .body = body,
        });
    }

    fn autoSelectTriggers(self: *const QuantEngine, num_vars: u32, body: PatFormulaId) Allocator.Error![]PatTermId {
        var candidates: std.ArrayList(PatTermId) = .empty;
        defer candidates.deinit(self.allocator);
        try self.collectAppPatternsInFormula(body, &candidates);

        if (num_vars == 0 or num_vars > 64) {
            return self.allocator.alloc(PatTermId, 0);
        }
        const all_mask: u64 = if (num_vars == 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(num_vars)) - 1;

        // First look for a single trigger covering all bound variables (preferring deepest/most specific!).
        var best_single: ?PatTermId = null;
        var best_size: usize = 0;
        for (candidates.items) |cand| {
            const mask = self.patternVarMask(cand);
            if ((mask & all_mask) == all_mask) {
                const sz = self.patternSize(cand);
                if (best_single == null or sz > best_size) {
                    best_single = cand;
                    best_size = sz;
                }
            }
        }
        if (best_single) |t| {
            const out = try self.allocator.alloc(PatTermId, 1);
            out[0] = t;
            return out;
        }

        // Otherwise greedily select a minimal multi-trigger set covering all bound variables.
        var chosen: std.ArrayList(PatTermId) = .empty;
        errdefer chosen.deinit(self.allocator);
        var covered: u64 = 0;
        while ((covered & all_mask) != all_mask) {
            var best_cand: ?PatTermId = null;
            var best_gain: u32 = 0;
            for (candidates.items) |cand| {
                const m = self.patternVarMask(cand);
                const gain = @popCount((m & ~covered) & all_mask);
                if (gain > best_gain) {
                    best_gain = gain;
                    best_cand = cand;
                }
            }
            const pick = best_cand orelse break;
            try chosen.append(self.allocator, pick);
            covered |= self.patternVarMask(pick);
        }
        return chosen.toOwnedSlice(self.allocator);
    }

    fn collectAppPatternsInFormula(self: *const QuantEngine, fid: PatFormulaId, out: *std.ArrayList(PatTermId)) Allocator.Error!void {
        switch (self.pat_formulas.items[fid]) {
            .bool_const => {},
            .eq => |e| {
                try self.collectAppPatternsInTerm(e.lhs, out);
                try self.collectAppPatternsInTerm(e.rhs, out);
            },
            .neq => |e| {
                try self.collectAppPatternsInTerm(e.lhs, out);
                try self.collectAppPatternsInTerm(e.rhs, out);
            },
            .not_ => |inner| try self.collectAppPatternsInFormula(inner, out),
            .and_ => |b| {
                try self.collectAppPatternsInFormula(b.lhs, out);
                try self.collectAppPatternsInFormula(b.rhs, out);
            },
            .or_ => |b| {
                try self.collectAppPatternsInFormula(b.lhs, out);
                try self.collectAppPatternsInFormula(b.rhs, out);
            },
            .implies => |b| {
                try self.collectAppPatternsInFormula(b.lhs, out);
                try self.collectAppPatternsInFormula(b.rhs, out);
            },
        }
    }

    fn collectAppPatternsInTerm(self: *const QuantEngine, tid: PatTermId, out: *std.ArrayList(PatTermId)) Allocator.Error!void {
        switch (self.pat_terms.items[tid]) {
            .bvar, .ground => {},
            .app => |a| {
                if (self.patternVarMask(tid) != 0) try out.append(self.allocator, tid);
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    try self.collectAppPatternsInTerm(arg, out);
                }
            },
        }
    }

    fn patternVarMask(self: *const QuantEngine, tid: PatTermId) u64 {
        return switch (self.pat_terms.items[tid]) {
            .bvar => |idx| if (idx < 64) (@as(u64, 1) << @intCast(idx)) else 0,
            .ground => 0,
            .app => |a| blk: {
                var m: u64 = 0;
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    m |= self.patternVarMask(arg);
                }
                break :blk m;
            },
        };
    }

    fn patternSize(self: *const QuantEngine, tid: PatTermId) usize {
        return switch (self.pat_terms.items[tid]) {
            .bvar, .ground => 1,
            .app => |a| blk: {
                var s: usize = 1;
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    s += self.patternSize(arg);
                }
                break :blk s;
            },
        };
    }

    // --- E-Matching Modulo EUF Congruence Classes ---

    /// Runs one E-matching round across all currently active axioms (`sat_solver.litVal(ax.guard_lit) == .true_`).
    /// Appends new canonical `MatchBinding`s to `out_bindings` (caller frees each `subst` slice).
    pub fn findNewMatches(
        self: *QuantEngine,
        sat_solver: *const sat.SatSolver,
        euf: *const euf_mod.EufSolver,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;

        // Group ground app terms by canonical EUF representative for O(class_size) congruence E-matching.
        var class_apps: std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)) = .empty;
        defer {
            var it = class_apps.valueIterator();
            while (it.next()) |list| list.deinit(self.allocator);
            class_apps.deinit(self.allocator);
        }
        for (euf.app_terms.items) |app| {
            const rep = euf.find(app);
            const gop = try class_apps.getOrPut(self.allocator, rep);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(self.allocator, app);
        }

        for (self.axioms.items, 0..) |ax, ax_idx| {
            if (self.total_instances >= self.max_instances) break;
            if (sat_solver.litVal(ax.guard_lit) != .true_) continue;
            if (ax.triggers.len == 0 or ax.num_vars == 0) continue;

            const subst = try self.allocator.alloc(TermId, ax.num_vars);
            defer self.allocator.free(subst);
            @memset(subst, euf_mod.invalid_term);

            try self.matchTriggerList(
                @intCast(ax_idx),
                ax.triggers,
                0,
                subst,
                euf,
                &class_apps,
                out_bindings,
            );
        }
    }

    fn matchTriggerList(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        class_apps: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)),
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (trig_pos == triggers.len) {
            // Ensure every bound variable is bound.
            for (subst) |s| if (s == euf_mod.invalid_term) return;

            const h = hashBinding(ax_idx, subst);
            if (self.seen_hashes.contains(h)) return;
            try self.seen_hashes.put(self.allocator, h, {});
            const copy = try self.allocator.dupe(TermId, subst);
            errdefer self.allocator.free(copy);
            try out_bindings.append(self.allocator, .{ .axiom_idx = ax_idx, .subst = copy });
            self.total_instances += 1;
            return;
        }

        const trig = triggers[trig_pos];
        const pt = self.pat_terms.items[trig];
        if (pt != .app) return;

        for (euf.app_terms.items) |cand| {
            if (self.total_instances >= self.max_instances) return;
            const cn = euf.nodes.items[cand];
            if (cn.func_id != pt.app.func_id or cn.args_len != pt.app.args_len) continue;
            try self.matchTerm(ax_idx, triggers, trig_pos, trig, cand, subst, euf, class_apps, out_bindings);
        }
    }

    fn matchTerm(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        pat_id: PatTermId,
        ground_term: TermId,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        class_apps: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)),
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        const rep = euf.find(ground_term);
        switch (self.pat_terms.items[pat_id]) {
            .bvar => |bidx| {
                if (subst[bidx] == euf_mod.invalid_term) {
                    subst[bidx] = rep;
                    defer subst[bidx] = euf_mod.invalid_term;
                    try self.matchTriggerList(ax_idx, triggers, trig_pos + 1, subst, euf, class_apps, out_bindings);
                } else if (subst[bidx] == rep) {
                    try self.matchTriggerList(ax_idx, triggers, trig_pos + 1, subst, euf, class_apps, out_bindings);
                }
            },
            .ground => |gt| {
                if (euf.find(gt) == rep) {
                    try self.matchTriggerList(ax_idx, triggers, trig_pos + 1, subst, euf, class_apps, out_bindings);
                }
            },
            .app => |pa| {
                const apps_list = class_apps.get(rep) orelse return;
                const pat_arg_slice = self.pat_args.items[pa.args_offset..][0..pa.args_len];
                for (apps_list.items) |cand| {
                    if (self.total_instances >= self.max_instances) return;
                    const cn = euf.nodes.items[cand];
                    if (cn.func_id != pa.func_id or cn.args_len != pa.args_len) continue;
                    const ground_args = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
                    try self.matchArgList(ax_idx, triggers, trig_pos, pat_arg_slice, ground_args, 0, subst, euf, class_apps, out_bindings);
                }
            },
        }
    }

    fn matchArgList(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        pat_args: []const PatTermId,
        ground_args: []const TermId,
        arg_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        class_apps: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)),
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (arg_pos == pat_args.len) {
            try self.matchTriggerList(ax_idx, triggers, trig_pos + 1, subst, euf, class_apps, out_bindings);
            return;
        }
        const pat_id = pat_args[arg_pos];
        const rep = euf.find(ground_args[arg_pos]);
        switch (self.pat_terms.items[pat_id]) {
            .bvar => |bidx| {
                if (subst[bidx] == euf_mod.invalid_term) {
                    subst[bidx] = rep;
                    defer subst[bidx] = euf_mod.invalid_term;
                    try self.matchArgList(ax_idx, triggers, trig_pos, pat_args, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                } else if (subst[bidx] == rep) {
                    try self.matchArgList(ax_idx, triggers, trig_pos, pat_args, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                }
            },
            .ground => |gt| {
                if (euf.find(gt) == rep) {
                    try self.matchArgList(ax_idx, triggers, trig_pos, pat_args, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                }
            },
            .app => |pa| {
                const apps_list = class_apps.get(rep) orelse return;
                const nested_pat_args = self.pat_args.items[pa.args_offset..][0..pa.args_len];
                for (apps_list.items) |cand| {
                    if (self.total_instances >= self.max_instances) return;
                    const cn = euf.nodes.items[cand];
                    if (cn.func_id != pa.func_id or cn.args_len != pa.args_len) continue;
                    const nested_ground_args = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
                    // Match nested args, then continue outer arg_pos + 1.
                    try self.matchNestedArgs(
                        ax_idx,
                        triggers,
                        trig_pos,
                        nested_pat_args,
                        nested_ground_args,
                        0,
                        pat_args,
                        ground_args,
                        arg_pos + 1,
                        subst,
                        euf,
                        class_apps,
                        out_bindings,
                    );
                }
            },
        }
    }

    fn matchNestedArgs(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        inner_pat: []const PatTermId,
        inner_ground: []const TermId,
        inner_pos: usize,
        outer_pat: []const PatTermId,
        outer_ground: []const TermId,
        outer_next_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        class_apps: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)),
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (inner_pos == inner_pat.len) {
            try self.matchArgList(ax_idx, triggers, trig_pos, outer_pat, outer_ground, outer_next_pos, subst, euf, class_apps, out_bindings);
            return;
        }
        const pid = inner_pat[inner_pos];
        const rep = euf.find(inner_ground[inner_pos]);
        switch (self.pat_terms.items[pid]) {
            .bvar => |bidx| {
                if (subst[bidx] == euf_mod.invalid_term) {
                    subst[bidx] = rep;
                    defer subst[bidx] = euf_mod.invalid_term;
                    try self.matchNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, class_apps, out_bindings);
                } else if (subst[bidx] == rep) {
                    try self.matchNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, class_apps, out_bindings);
                }
            },
            .ground => |gt| {
                if (euf.find(gt) == rep) {
                    try self.matchNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, class_apps, out_bindings);
                }
            },
            .app => |pa| {
                const apps_list = class_apps.get(rep) orelse return;
                const sub_pat = self.pat_args.items[pa.args_offset..][0..pa.args_len];
                for (apps_list.items) |cand| {
                    if (self.total_instances >= self.max_instances) return;
                    const cn = euf.nodes.items[cand];
                    if (cn.func_id != pa.func_id or cn.args_len != pa.args_len) continue;
                    // For depth >= 3 nested triggers, check simple flat bvar/ground binding directly.
                    const sub_ground = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
                    var saved_vars: [16]u32 = undefined;
                    var n_saved: usize = 0;
                    var ok = true;
                    for (sub_pat, sub_ground) |sp, sg| {
                        const srep = euf.find(sg);
                        switch (self.pat_terms.items[sp]) {
                            .bvar => |bidx| {
                                if (subst[bidx] == euf_mod.invalid_term) {
                                    if (n_saved < saved_vars.len) {
                                        subst[bidx] = srep;
                                        saved_vars[n_saved] = bidx;
                                        n_saved += 1;
                                    } else ok = false;
                                } else if (subst[bidx] != srep) ok = false;
                            },
                            .ground => |gt| if (euf.find(gt) != srep) {
                                ok = false;
                            },
                            .app => ok = false,
                        }
                        if (!ok) break;
                    }
                    defer for (saved_vars[0..n_saved]) |bv_i| {
                        subst[bv_i] = euf_mod.invalid_term;
                    };
                    if (ok) {
                        try self.matchNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, class_apps, out_bindings);
                    }
                }
            },
        }
    }
};

fn hashBinding(axiom_idx: u32, subst: []const TermId) u64 {
    var h = std.hash.Wyhash.init(0x9e3779b97f4a7c15);
    h.update(std.mem.asBytes(&axiom_idx));
    for (subst) |t| h.update(std.mem.asBytes(&t));
    return h.final();
}
