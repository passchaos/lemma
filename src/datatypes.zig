const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");

pub const TermId = euf_mod.TermId;
pub const DatatypeId = u32;

pub const FieldKind = enum(u8) {
    uf,
    int,
    bv,
    bool_,
    array,
    datatype,
};

pub const FieldSpec = struct {
    selector_func_id: u32,
    kind: FieldKind,
    param: u32, // sort_id for uf/array/datatype, bit-width for bv, 0 for int/bool
};

pub const CtorSpec = struct {
    func_id: u32,
    fields: []const FieldSpec,
};

pub const CtorInfo = struct {
    dt_id: DatatypeId,
    ctor_idx: u32,
    func_id: u32,
    tag_term: TermId,
    nullary_term: ?TermId,
    fields: []FieldSpec,
};

pub const DatatypeInfo = struct {
    tag_func_id: u32,
    ctors: []CtorInfo,
    all_nullary: bool,
};

pub const CtorAppRecord = struct {
    term: TermId,
    dt_id: DatatypeId,
    ctor_idx: u32,
    args: []TermId,
};

pub const SelAppRecord = struct {
    term: TermId,
    arg: TermId,
    dt_id: DatatypeId,
    ctor_idx: u32,
    field_idx: u32,
};

pub const TrackedDtTerm = struct {
    term: TermId,
    dt_id: DatatypeId,
    depth: u8,
};

pub const CycleEdge = struct {
    ctor_term: TermId,
    child_term: TermId,
};

pub const PendingDtAction = union(enum) {
    exhaustiveness: struct {
        term: TermId,
        dt_id: DatatypeId,
    },
    eta_expand: struct {
        term: TermId,
        dt_id: DatatypeId,
        ctor_idx: u32,
        next_depth: u8,
    },
};

/// Dedicated CDCL(T) Theory of Algebraic Datatypes (`QF_DT` / `QF_UFDT` / `QF_DTLIA` / `QF_DTBV`).
///
/// - Eager O(1) constructor disjointness via EUF discriminator tags `tag_D(C_k(...)) == tau_k`
///   with permanent pairwise disequalities `tau_i != tau_j`.
/// - Eager O(1) constructor injectivity & selector projection via `sel_{k,r}(C_k(u_0,...)) == u_r`.
/// - Exact occurs-check / acyclicity cycle detection with minimal EUF LCA conflict explanations.
/// - Lazy exhaustiveness and selector/disequality-driven eta-expansion.
pub const DatatypeSolver = struct {
    allocator: Allocator,
    datatypes: std.ArrayList(DatatypeInfo) = .empty,
    dt_terms: std.ArrayList(TrackedDtTerm) = .empty,
    term_dt: std.AutoHashMapUnmanaged(TermId, DatatypeId) = .empty,
    term_depth: std.AutoHashMapUnmanaged(TermId, u8) = .empty,

    ctor_apps: std.ArrayList(CtorAppRecord) = .empty,
    ctor_seen: std.AutoHashMapUnmanaged(TermId, void) = .empty,
    sel_apps: std.ArrayList(SelAppRecord) = .empty,
    sel_seen: std.AutoHashMapUnmanaged(TermId, void) = .empty,

    exhaust_emitted: std.AutoHashMapUnmanaged(TermId, void) = .empty,
    eta_emitted: std.AutoHashMapUnmanaged(u64, void) = .empty,

    max_eta_depth: u8 = 6,

    pub fn init(allocator: Allocator) DatatypeSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *DatatypeSolver) void {
        for (self.datatypes.items) |dt| {
            for (dt.ctors) |c| self.allocator.free(c.fields);
            self.allocator.free(dt.ctors);
        }
        self.datatypes.deinit(self.allocator);
        self.dt_terms.deinit(self.allocator);
        self.term_dt.deinit(self.allocator);
        self.term_depth.deinit(self.allocator);
        for (self.ctor_apps.items) |ca| self.allocator.free(ca.args);
        self.ctor_apps.deinit(self.allocator);
        self.ctor_seen.deinit(self.allocator);
        self.sel_apps.deinit(self.allocator);
        self.sel_seen.deinit(self.allocator);
        self.exhaust_emitted.deinit(self.allocator);
        self.eta_emitted.deinit(self.allocator);
    }

    pub fn hasDatatypes(self: *const DatatypeSolver) bool {
        return self.datatypes.items.len > 0;
    }

    /// Pre-allocates a `DatatypeId` slot so mutually recursive datatypes can reference each other's IDs.
    pub fn reserveDatatype(self: *DatatypeSolver, tag_func_id: u32) Allocator.Error!DatatypeId {
        const id: DatatypeId = @intCast(self.datatypes.items.len);
        try self.datatypes.append(self.allocator, .{
            .tag_func_id = tag_func_id,
            .ctors = &.{},
            .all_nullary = true,
        });
        return id;
    }

    pub fn populateDatatype(
        self: *DatatypeSolver,
        dt_id: DatatypeId,
        specs: []const CtorSpec,
        tag_terms: []const TermId,
        nullary_terms: []const ?TermId,
    ) Allocator.Error!void {
        std.debug.assert(specs.len == tag_terms.len and specs.len == nullary_terms.len);
        std.debug.assert(self.datatypes.items[dt_id].ctors.len == 0);
        const ctors = try self.allocator.alloc(CtorInfo, specs.len);
        var built: usize = 0;
        errdefer {
            for (ctors[0..built]) |c| self.allocator.free(c.fields);
            self.allocator.free(ctors);
        }
        var all_null = true;
        for (specs, 0..) |sp, idx| {
            if (sp.fields.len > 0) all_null = false;
            const fcopy = try self.allocator.dupe(FieldSpec, sp.fields);
            ctors[idx] = .{
                .dt_id = dt_id,
                .ctor_idx = @intCast(idx),
                .func_id = sp.func_id,
                .tag_term = tag_terms[idx],
                .nullary_term = nullary_terms[idx],
                .fields = fcopy,
            };
            built = idx + 1;
        }
        self.datatypes.items[dt_id].ctors = ctors;
        self.datatypes.items[dt_id].all_nullary = all_null;
    }

    pub fn datatypeInfo(self: *const DatatypeSolver, dt_id: DatatypeId) DatatypeInfo {
        return self.datatypes.items[dt_id];
    }

    pub fn registerDtTerm(self: *DatatypeSolver, term: TermId, dt_id: DatatypeId, depth: u8) Allocator.Error!void {
        const gop = try self.term_dt.getOrPut(self.allocator, term);
        if (!gop.found_existing) {
            errdefer _ = self.term_dt.remove(term);
            gop.value_ptr.* = dt_id;
            try self.term_depth.put(self.allocator, term, depth);
            errdefer _ = self.term_depth.remove(term);
            try self.dt_terms.append(self.allocator, .{ .term = term, .dt_id = dt_id, .depth = depth });
        }
    }

    pub fn recordCtorApp(
        self: *DatatypeSolver,
        term: TermId,
        dt_id: DatatypeId,
        ctor_idx: u32,
        args: []const TermId,
        depth: u8,
    ) Allocator.Error!bool {
        try self.registerDtTerm(term, dt_id, depth);
        if (self.ctor_seen.contains(term)) return false;

        const args_copy = try self.allocator.dupe(TermId, args);
        errdefer self.allocator.free(args_copy);
        try self.ctor_seen.put(self.allocator, term, {});
        errdefer _ = self.ctor_seen.remove(term);
        try self.ctor_apps.append(self.allocator, .{
            .term = term,
            .dt_id = dt_id,
            .ctor_idx = ctor_idx,
            .args = args_copy,
        });
        return true;
    }

    pub fn recordSelApp(
        self: *DatatypeSolver,
        term: TermId,
        arg: TermId,
        dt_id: DatatypeId,
        ctor_idx: u32,
        field_idx: u32,
    ) Allocator.Error!void {
        const arg_depth = self.term_depth.get(arg) orelse 0;
        try self.registerDtTerm(arg, dt_id, arg_depth);
        const fspec = self.datatypes.items[dt_id].ctors[ctor_idx].fields[field_idx];
        if (fspec.kind == .datatype) {
            try self.registerDtTerm(term, fspec.param, arg_depth +| 1);
        }
        const gop = try self.sel_seen.getOrPut(self.allocator, term);
        if (!gop.found_existing) {
            errdefer _ = self.sel_seen.remove(term);
            try self.sel_apps.append(self.allocator, .{
                .term = term,
                .arg = arg,
                .dt_id = dt_id,
                .ctor_idx = ctor_idx,
                .field_idx = field_idx,
            });
        }
    }

    /// Exact Occurs-Check / Acyclicity Cycle Detector over active EUF equivalence classes!
    /// If any constructor chain forms a cycle `x = C_1(..., C_2(..., x))`, populates `cycle_out`
    /// with the exact `(ctor_term, child_term)` pairs around the cycle and returns `true`.
    pub fn detectCycle(
        self: *const DatatypeSolver,
        euf: *euf_mod.EufSolver,
        cycle_out: *std.ArrayList(CycleEdge),
    ) Allocator.Error!bool {
        cycle_out.clearRetainingCapacity();
        if (self.ctor_apps.items.len == 0) return false;

        // Collect adjacency list `rep -> list of (target_rep, ctor_term, child_term)`.
        const AdjEdge = struct { dst_rep: TermId, ctor_term: TermId, child_term: TermId };
        var adj: std.AutoHashMapUnmanaged(TermId, std.ArrayList(AdjEdge)) = .empty;
        defer {
            var it = adj.valueIterator();
            while (it.next()) |list| list.deinit(self.allocator);
            adj.deinit(self.allocator);
        }

        var reps: std.ArrayList(TermId) = .empty;
        defer reps.deinit(self.allocator);

        for (self.ctor_apps.items) |ca| {
            const cinfo = self.datatypes.items[ca.dt_id].ctors[ca.ctor_idx];
            if (cinfo.fields.len == 0) continue;
            const src_rep = euf.find(ca.term);

            for (cinfo.fields, ca.args) |fspec, child_t| {
                if (fspec.kind != .datatype) continue;
                const dst_rep = euf.find(child_t);
                // Fast self-loop check (`x == Cons(..., x)`):
                if (src_rep == dst_rep) {
                    try cycle_out.append(self.allocator, .{ .ctor_term = ca.term, .child_term = child_t });
                    return true;
                }
                const gop = try adj.getOrPut(self.allocator, src_rep);
                if (!gop.found_existing) {
                    gop.value_ptr.* = .empty;
                    try reps.append(self.allocator, src_rep);
                }
                try gop.value_ptr.append(self.allocator, .{
                    .dst_rep = dst_rep,
                    .ctor_term = ca.term,
                    .child_term = child_t,
                });
            }
        }

        // Iterative / bounded recursive 3-color DFS (`0 = white, 1 = gray/active, 2 = black/done`).
        var color: std.AutoHashMapUnmanaged(TermId, u8) = .empty;
        defer color.deinit(self.allocator);

        const StackItem = struct { rep: TermId, edge: CycleEdge };
        var path: std.ArrayList(StackItem) = .empty;
        defer path.deinit(self.allocator);

        const Dfs = struct {
            alloc: Allocator,
            adj_map: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(AdjEdge)),
            colors: *std.AutoHashMapUnmanaged(TermId, u8),
            stack: *std.ArrayList(StackItem),
            out: *std.ArrayList(CycleEdge),

            fn visit(ctx: *@This(), u: TermId) Allocator.Error!bool {
                try ctx.colors.put(ctx.alloc, u, 1);
                if (ctx.adj_map.getPtr(u)) |edges| {
                    for (edges.items) |e| {
                        const c = ctx.colors.get(e.dst_rep) orelse 0;
                        if (c == 1) {
                            // Found cycle! Extract suffix starting at `e.dst_rep` plus closing edge `e`.
                            var start_i: usize = ctx.stack.items.len;
                            while (start_i > 0) {
                                if (ctx.stack.items[start_i - 1].rep == e.dst_rep) {
                                    start_i -= 1;
                                    break;
                                }
                                start_i -= 1;
                            }
                            for (ctx.stack.items[start_i..]) |si| {
                                try ctx.out.append(ctx.alloc, si.edge);
                            }
                            try ctx.out.append(ctx.alloc, .{ .ctor_term = e.ctor_term, .child_term = e.child_term });
                            return true;
                        } else if (c == 0) {
                            try ctx.stack.append(ctx.alloc, .{
                                .rep = u,
                                .edge = .{ .ctor_term = e.ctor_term, .child_term = e.child_term },
                            });
                            if (try ctx.visit(e.dst_rep)) return true;
                            _ = ctx.stack.pop();
                        }
                    }
                }
                try ctx.colors.put(ctx.alloc, u, 2);
                return false;
            }
        };

        var dfs: Dfs = .{
            .alloc = self.allocator,
            .adj_map = &adj,
            .colors = &color,
            .stack = &path,
            .out = cycle_out,
        };
        for (reps.items) |r| {
            if ((color.get(r) orelse 0) == 0) {
                if (try dfs.visit(r)) return true;
            }
        }
        return false;
    }

    /// Collects missing Exhaustiveness and Eta-Expansion lemmas for active EUF classes.
    pub fn collectPendingActions(
        self: *DatatypeSolver,
        euf: *euf_mod.EufSolver,
        out: *std.ArrayList(PendingDtAction),
    ) Allocator.Error!void {
        // Mark all EUF equivalence classes that ALREADY contain a constructor application.
        var has_ctor_rep: std.AutoHashMapUnmanaged(TermId, void) = .empty;
        defer has_ctor_rep.deinit(self.allocator);
        for (self.ctor_apps.items) |ca| {
            try has_ctor_rep.put(self.allocator, euf.find(ca.term), {});
        }

        // Mark all EUF equivalence classes that have a selector applied to them (`sel(y)` with `y in [x]`).
        var has_sel_rep: std.AutoHashMapUnmanaged(TermId, void) = .empty;
        defer has_sel_rep.deinit(self.allocator);
        for (self.sel_apps.items) |sa| {
            try has_sel_rep.put(self.allocator, euf.find(sa.arg), {});
        }

        // Mark all EUF equivalence classes participating in an active disequality `a != b`.
        var in_diseq_rep: std.AutoHashMapUnmanaged(TermId, void) = .empty;
        defer in_diseq_rep.deinit(self.allocator);
        for (euf.diseqs.items) |dq| {
            if (self.term_dt.contains(dq.lhs)) try in_diseq_rep.put(self.allocator, euf.find(dq.lhs), {});
            if (self.term_dt.contains(dq.rhs)) try in_diseq_rep.put(self.allocator, euf.find(dq.rhs), {});
        }

        // Snapshot length since `dt_terms` stays fixed during collection.
        for (self.dt_terms.items) |dt_entry| {
            const x = dt_entry.term;
            const rep_x = euf.find(x);
            if (has_ctor_rep.contains(rep_x)) continue;

            const dt = self.datatypes.items[dt_entry.dt_id];

            // 1. Exhaustiveness: `is-C_0(x) | ... | is-C_{m-1}(x)` (only needed once per term `x`).
            if (!self.exhaust_emitted.contains(x)) {
                // Check if a tester is ALREADY satisfied in EUF (`tag_D(x) == tau_k` or `x == nullary_k`).
                var any_satisfied = false;
                for (dt.ctors) |c| {
                    if (c.nullary_term) |nt| {
                        if (euf.areEqual(x, nt)) {
                            any_satisfied = true;
                            break;
                        }
                    }
                }
                if (!any_satisfied) {
                    try self.exhaust_emitted.put(self.allocator, x, {});
                    errdefer _ = self.exhaust_emitted.remove(x);
                    try out.append(self.allocator, .{ .exhaustiveness = .{
                        .term = x,
                        .dt_id = dt_entry.dt_id,
                    } });
                    continue;
                }
            }

            // 2. Eta-Expansion (`is-C_k(x) => x == C_k(sel_{k,0}(x), ...)`):
            //    Needed when `[x]` has no constructor witness yet AND (`[x]` is touched by a selector OR `[x]` is in a disequality)
            //    within `max_eta_depth`.
            if (dt_entry.depth >= self.max_eta_depth) continue;
            if (!has_sel_rep.contains(rep_x) and !in_diseq_rep.contains(rep_x)) continue;

            // Find which non-nullary constructor tag `tau_k` is currently active for `x`!
            const tag_app = try euf.mkApp(dt.tag_func_id, &.{x});
            for (dt.ctors) |c| {
                if (c.fields.len == 0) continue; // Nullary constructors already use `x == nullary_term` directly!
                if (!euf.areEqual(tag_app, c.tag_term)) continue;

                const eta_key: u64 = (@as(u64, x) << 32) | @as(u64, c.ctor_idx);
                if (self.eta_emitted.contains(eta_key)) continue;
                try self.eta_emitted.put(self.allocator, eta_key, {});
                errdefer _ = self.eta_emitted.remove(eta_key);
                try out.append(self.allocator, .{ .eta_expand = .{
                    .term = x,
                    .dt_id = dt_entry.dt_id,
                    .ctor_idx = c.ctor_idx,
                    .next_depth = dt_entry.depth + 1,
                } });
            }
        }
    }
};
