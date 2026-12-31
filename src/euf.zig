const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const proof = @import("proof.zig");

pub const TermId = u32;
pub const invalid_term: TermId = std.math.maxInt(u32);

pub const EufNode = struct {
    func_id: u32,
    args_offset: u32,
    args_len: u32,
};

pub const ProofEdge = union(enum) {
    direct: struct {
        reason_lit: sat.Lit,
        eq_idx: u32, // index into asserted equalities for ProofChecker export
        lhs: TermId,
        rhs: TermId,
    },
    congruence: struct {
        lhs_app: TermId,
        rhs_app: TermId,
    },
};

const PendingMerge = struct {
    a: TermId,
    b: TermId,
    edge: ProofEdge,
};

const UfMergeUndo = struct {
    level: u32,
    child_root: TermId,
    parent_root: TermId,
    prev_use_len: usize,
    // Proof forest undo: `pf_attached` was made child of its new parent after reversing `pf_rev_start..pf_rev_end`.
    pf_attached: TermId,
    pf_rev_start: usize,
    pf_rev_len: usize,
};

const PfRevEntry = struct {
    node: TermId,
    prev_parent: TermId,
    prev_edge: ProofEdge,
};

const DiseqEntry = struct {
    level: u32,
    lhs: TermId,
    rhs: TermId,
    reason_lit: sat.Lit, // literal asserted TRUE representing `lhs != rhs`
};

pub const TrackedEqAtom = struct {
    pos_lit: sat.Lit, // TRUE means `lhs == rhs`, FALSE means `lhs != rhs`
    lhs: TermId,
    rhs: TermId,
};

const SigKey = struct {
    func_id: u32,
    reps: []const TermId,
};

const SigContext = struct {
    nodes: []const EufNode,
    arg_pool: []const TermId,
    uf_parent: []const TermId,

    fn findConst(uf: []const TermId, start: TermId) TermId {
        var cur = start;
        while (uf[cur] != cur) cur = uf[cur];
        return cur;
    }

    pub fn hash(ctx: SigContext, term: TermId) u64 {
        const n = ctx.nodes[term];
        var h = std.hash.Wyhash.init(0x517cc1b727220a95);
        h.update(std.mem.asBytes(&n.func_id));
        h.update(std.mem.asBytes(&n.args_len));
        const args = ctx.arg_pool[n.args_offset..][0..n.args_len];
        for (args) |a| {
            const r = findConst(ctx.uf_parent, a);
            h.update(std.mem.asBytes(&r));
        }
        return h.final();
    }

    pub fn eql(ctx: SigContext, a_term: TermId, b_term: TermId) bool {
        const na = ctx.nodes[a_term];
        const nb = ctx.nodes[b_term];
        if (na.func_id != nb.func_id or na.args_len != nb.args_len) return false;
        const aa = ctx.arg_pool[na.args_offset..][0..na.args_len];
        const ab = ctx.arg_pool[nb.args_offset..][0..nb.args_len];
        for (aa, ab) |x, y| {
            if (findConst(ctx.uf_parent, x) != findConst(ctx.uf_parent, y)) return false;
        }
        return true;
    }
};

const TermInternCtx = struct {
    nodes: []const EufNode,
    arg_pool: []const TermId,

    pub fn hash(ctx: TermInternCtx, term: TermId) u64 {
        const n = ctx.nodes[term];
        var h = std.hash.Wyhash.init(0x9e3779b97f4a7c15);
        h.update(std.mem.asBytes(&n.func_id));
        h.update(std.mem.asBytes(&n.args_len));
        for (ctx.arg_pool[n.args_offset..][0..n.args_len]) |a| {
            h.update(std.mem.asBytes(&a));
        }
        return h.final();
    }

    pub fn eql(ctx: TermInternCtx, a: TermId, b: TermId) bool {
        if (a == b) return true;
        const na = ctx.nodes[a];
        const nb = ctx.nodes[b];
        if (na.func_id != nb.func_id or na.args_len != nb.args_len) return false;
        return std.mem.eql(
            TermId,
            ctx.arg_pool[na.args_offset..][0..na.args_len],
            ctx.arg_pool[nb.args_offset..][0..nb.args_len],
        );
    }
};

const TermLookupAdapter = struct {
    nodes: []const EufNode,
    arg_pool: []const TermId,

    pub fn hash(_: TermLookupAdapter, key: SigKey) u64 {
        var h = std.hash.Wyhash.init(0x9e3779b97f4a7c15);
        h.update(std.mem.asBytes(&key.func_id));
        const len_u32: u32 = @intCast(key.reps.len);
        h.update(std.mem.asBytes(&len_u32));
        for (key.reps) |a| h.update(std.mem.asBytes(&a));
        return h.final();
    }

    pub fn eql(ctx: TermLookupAdapter, key: SigKey, existing: TermId) bool {
        const n = ctx.nodes[existing];
        if (n.func_id != key.func_id or n.args_len != key.reps.len) return false;
        return std.mem.eql(TermId, key.reps, ctx.arg_pool[n.args_offset..][0..n.args_len]);
    }
};

/// Incremental Equality + Uninterpreted Functions (EUF) Theory Solver.
/// Implements backtrackable union-by-size Congruence Closure + Nieuwenhuis-Oliveras
/// O(log N) LCA proof forest for minimal theory conflict explanations and `ProofChecker` export.
pub const EufSolver = struct {
    allocator: Allocator,

    // Hashconsed term table
    nodes: std.ArrayList(EufNode) = .empty,
    arg_pool: std.ArrayList(TermId) = .empty,
    app_terms: std.ArrayList(TermId) = .empty,
    term_intern: std.HashMapUnmanaged(TermId, void, TermInternCtx, 80) = .empty,

    // Backtrackable Union-Find (union-by-size, no path compression)
    uf_parent: std.ArrayList(TermId) = .empty,
    uf_size: std.ArrayList(u32) = .empty,
    use_lists: std.ArrayList(std.ArrayList(TermId)) = .empty,
    sig_table: std.HashMapUnmanaged(TermId, TermId, SigContext, 80) = .empty,

    // Nieuwenhuis-Oliveras Proof Forest
    pf_parent: std.ArrayList(TermId) = .empty,
    pf_edge: std.ArrayList(ProofEdge) = .empty,

    // Backtracking undo trails
    merge_undo: std.ArrayList(UfMergeUndo) = .empty,
    pf_rev_undo: std.ArrayList(PfRevEntry) = .empty,
    diseqs: std.ArrayList(DiseqEntry) = .empty,

    // Tracked equality atoms for theory propagation
    eq_atoms: std.ArrayList(TrackedEqAtom) = .empty,

    // Reusable scratch for worklist & LCA explanations
    worklist: std.ArrayList(PendingMerge) = .empty,
    lca_marks: std.ArrayList(u32) = .empty,
    lca_gen: u32 = 0,
    conflict_buf: std.ArrayList(sat.Lit) = .empty,
    direct_eq_count: u32 = 0,

    pub fn init(allocator: Allocator) EufSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *EufSolver) void {
        self.nodes.deinit(self.allocator);
        self.arg_pool.deinit(self.allocator);
        self.app_terms.deinit(self.allocator);
        self.term_intern.deinit(self.allocator);
        self.uf_parent.deinit(self.allocator);
        self.uf_size.deinit(self.allocator);
        for (self.use_lists.items) |*ul| ul.deinit(self.allocator);
        self.use_lists.deinit(self.allocator);
        self.sig_table.deinit(self.allocator);
        self.pf_parent.deinit(self.allocator);
        self.pf_edge.deinit(self.allocator);
        self.merge_undo.deinit(self.allocator);
        self.pf_rev_undo.deinit(self.allocator);
        self.diseqs.deinit(self.allocator);
        self.eq_atoms.deinit(self.allocator);
        self.worklist.deinit(self.allocator);
        self.lca_marks.deinit(self.allocator);
        self.conflict_buf.deinit(self.allocator);
    }

    pub fn termCount(self: *const EufSolver) usize {
        return self.nodes.items.len;
    }

    pub fn mkConst(self: *EufSolver, sym_id: u32) Allocator.Error!TermId {
        return self.mkApp(sym_id, &.{});
    }

    pub fn mkApp(self: *EufSolver, func_id: u32, args: []const TermId) Allocator.Error!TermId {
        const adapter: TermLookupAdapter = .{
            .nodes = self.nodes.items,
            .arg_pool = self.arg_pool.items,
        };
        if (self.term_intern.getKeyAdapted(SigKey{ .func_id = func_id, .reps = args }, adapter)) |existing| {
            return existing;
        }

        const tid: TermId = @intCast(self.nodes.items.len);
        const old_pool = self.arg_pool.items.len;
        const old_nodes = self.nodes.items.len;
        const old_apps = self.app_terms.items.len;
        const old_uses = self.use_lists.items.len;
        errdefer {
            self.arg_pool.shrinkRetainingCapacity(old_pool);
            self.nodes.shrinkRetainingCapacity(old_nodes);
            self.app_terms.shrinkRetainingCapacity(old_apps);
            self.uf_parent.shrinkRetainingCapacity(old_nodes);
            self.uf_size.shrinkRetainingCapacity(old_nodes);
            self.pf_parent.shrinkRetainingCapacity(old_nodes);
            self.pf_edge.shrinkRetainingCapacity(old_nodes);
            self.lca_marks.shrinkRetainingCapacity(old_nodes);
            while (self.use_lists.items.len > old_uses) {
                var ul = self.use_lists.pop().?;
                ul.deinit(self.allocator);
            }
        }

        const args_offset: u32 = @intCast(self.arg_pool.items.len);
        try self.arg_pool.appendSlice(self.allocator, args);
        try self.nodes.append(self.allocator, .{
            .func_id = func_id,
            .args_offset = args_offset,
            .args_len = @intCast(args.len),
        });
        try self.uf_parent.append(self.allocator, tid);
        try self.uf_size.append(self.allocator, 1);
        try self.use_lists.append(self.allocator, .empty);
        try self.pf_parent.append(self.allocator, invalid_term);
        try self.pf_edge.append(self.allocator, .{ .congruence = .{ .lhs_app = tid, .rhs_app = tid } });
        try self.lca_marks.append(self.allocator, 0);

        const ictx: TermInternCtx = .{ .nodes = self.nodes.items, .arg_pool = self.arg_pool.items };
        try self.term_intern.putContext(self.allocator, tid, {}, ictx);

        if (args.len > 0) {
            try self.app_terms.append(self.allocator, tid);
            // Register this app in each argument's current equivalence class use-list & signature table.
            for (args) |a| {
                const r = self.find(a);
                try self.use_lists.items[r].append(self.allocator, tid);
            }
            const sctx = self.sigCtx();
            const gop = try self.sig_table.getOrPutContext(self.allocator, tid, sctx);
            if (!gop.found_existing) {
                gop.value_ptr.* = tid;
            }
        }
        return tid;
    }

    pub fn trackEqAtom(self: *EufSolver, pos_lit: sat.Lit, lhs: TermId, rhs: TermId) Allocator.Error!void {
        try self.eq_atoms.append(self.allocator, .{ .pos_lit = pos_lit, .lhs = lhs, .rhs = rhs });
    }

    pub fn find(self: *const EufSolver, start: TermId) TermId {
        var cur = start;
        while (self.uf_parent.items[cur] != cur) {
            cur = self.uf_parent.items[cur];
        }
        return cur;
    }

    pub fn areEqual(self: *const EufSolver, a: TermId, b: TermId) bool {
        return self.find(a) == self.find(b);
    }

    pub fn hasActiveDiseqBetween(self: *const EufSolver, a: TermId, b: TermId) bool {
        const ra = self.find(a);
        const rb = self.find(b);
        for (self.diseqs.items) |d| {
            const dl = self.find(d.lhs);
            const dr = self.find(d.rhs);
            if ((dl == ra and dr == rb) or (dl == rb and dr == ra)) return true;
        }
        return false;
    }

    fn sigCtx(self: *const EufSolver) SigContext {
        return .{
            .nodes = self.nodes.items,
            .arg_pool = self.arg_pool.items,
            .uf_parent = self.uf_parent.items,
        };
    }

    /// Asserts `lhs == rhs` at decision `level` justified by SAT literal `reason_lit`.
    /// Propagates congruence closure and checks active disequalities for conflicts.
    /// Returns a conflict clause slice (owned by `self.conflict_buf`) if inconsistent, else `null`.
    pub fn assertEq(self: *EufSolver, lhs: TermId, rhs: TermId, reason_lit: sat.Lit, level: u32) Allocator.Error!?[]const sat.Lit {
        const eq_idx = self.direct_eq_count;
        self.direct_eq_count += 1;

        self.worklist.clearRetainingCapacity();
        try self.worklist.append(self.allocator, .{
            .a = lhs,
            .b = rhs,
            .edge = .{ .direct = .{ .reason_lit = reason_lit, .eq_idx = eq_idx, .lhs = lhs, .rhs = rhs } },
        });

        while (self.worklist.items.len > 0) {
            const item = self.worklist.pop().?;
            const ra = self.find(item.a);
            const rb = self.find(item.b);
            if (ra == rb) continue;

            // Union-by-size: attach smaller class `small_r` under `large_r`.
            var from = item.a;
            var to = item.b;
            var small_r = ra;
            var large_r = rb;
            var edge = item.edge;
            if (self.uf_size.items[ra] > self.uf_size.items[rb]) {
                from = item.b;
                to = item.a;
                small_r = rb;
                large_r = ra;
                edge = flipEdge(edge);
            }

            // Re-root `from`'s proof tree so `from` is root, recording undo entries.
            const rev_start = self.pf_rev_undo.items.len;
            try self.rerootProofTree(from);
            const rev_len = self.pf_rev_undo.items.len - rev_start;

            self.pf_parent.items[from] = to;
            self.pf_edge.items[from] = edge;

            // Remove every app in `small_r`'s use-list from `sig_table` BEFORE mutating `uf_parent`,
            // preserving HashMap key/hash immutability during any subsequent grow/rehash!
            const small_uses = self.use_lists.items[small_r].items;
            const old_sctx = self.sigCtx();
            for (small_uses) |app| {
                if (self.sig_table.getContext(app, old_sctx)) |owner| {
                    if (owner == app) _ = self.sig_table.removeContext(app, old_sctx);
                }
            }

            // Merge Union-Find classes.
            const prev_use_len = self.use_lists.items[large_r].items.len;
            self.uf_parent.items[small_r] = large_r;
            self.uf_size.items[large_r] += self.uf_size.items[small_r];

            try self.merge_undo.append(self.allocator, .{
                .level = level,
                .child_root = small_r,
                .parent_root = large_r,
                .prev_use_len = prev_use_len,
                .pf_attached = from,
                .pf_rev_start = rev_start,
                .pf_rev_len = rev_len,
            });

            // Re-insert every app in `small_r`'s use-list under the updated representative `large_r`.
            const new_sctx = self.sigCtx();
            for (small_uses) |app| {
                const gop = try self.sig_table.getOrPutContext(self.allocator, app, new_sctx);
                if (gop.found_existing) {
                    const other = gop.value_ptr.*;
                    if (self.find(app) != self.find(other)) {
                        try self.worklist.append(self.allocator, .{
                            .a = app,
                            .b = other,
                            .edge = .{ .congruence = .{ .lhs_app = app, .rhs_app = other } },
                        });
                    }
                } else {
                    gop.value_ptr.* = app;
                }
                try self.use_lists.items[large_r].append(self.allocator, app);
            }
        }

        // Check whether any active disequality is now violated.
        for (self.diseqs.items) |deq| {
            if (self.find(deq.lhs) == self.find(deq.rhs)) {
                return try self.buildConflictClause(deq.lhs, deq.rhs, deq.reason_lit);
            }
        }
        return null;
    }

    /// Asserts `lhs != rhs` at decision `level` justified by SAT literal `reason_lit`.
    /// Returns a conflict clause slice if `lhs` and `rhs` are already congruent.
    pub fn assertNeq(self: *EufSolver, lhs: TermId, rhs: TermId, reason_lit: sat.Lit, level: u32) Allocator.Error!?[]const sat.Lit {
        try self.diseqs.append(self.allocator, .{
            .level = level,
            .lhs = lhs,
            .rhs = rhs,
            .reason_lit = reason_lit,
        });
        if (self.find(lhs) == self.find(rhs)) {
            return try self.buildConflictClause(lhs, rhs, reason_lit);
        }
        return null;
    }

    /// Backtracks all EUF merges and disequalities made strictly above `target_level`.
    pub fn backtrack(self: *EufSolver, target_level: u32) void {
        while (self.diseqs.items.len > 0 and self.diseqs.items[self.diseqs.items.len - 1].level > target_level) {
            _ = self.diseqs.pop();
        }

        var did_undo = false;
        while (self.merge_undo.items.len > 0 and self.merge_undo.items[self.merge_undo.items.len - 1].level > target_level) {
            did_undo = true;
            const u = self.merge_undo.pop().?;

            // Undo Union-Find merge.
            self.uf_parent.items[u.child_root] = u.child_root;
            self.uf_size.items[u.parent_root] -= self.uf_size.items[u.child_root];
            self.use_lists.items[u.parent_root].shrinkRetainingCapacity(u.prev_use_len);

            // Undo proof forest attachment & edge reversals in reverse order.
            self.pf_parent.items[u.pf_attached] = invalid_term;
            var rev_idx: usize = u.pf_rev_start + u.pf_rev_len;
            while (rev_idx > u.pf_rev_start) {
                rev_idx -= 1;
                const re = self.pf_rev_undo.items[rev_idx];
                self.pf_parent.items[re.node] = re.prev_parent;
                self.pf_edge.items[re.node] = re.prev_edge;
            }
            self.pf_rev_undo.shrinkRetainingCapacity(u.pf_rev_start);
        }

        if (did_undo) {
            // Re-index active app signatures cleanly after UF restore.
            self.sig_table.clearRetainingCapacity();
            const sctx = self.sigCtx();
            for (self.app_terms.items) |app| {
                // Capacity is already sufficient from prior insertions.
                const gop = self.sig_table.getOrPutContext(self.allocator, app, sctx) catch unreachable;
                if (!gop.found_existing) {
                    gop.value_ptr.* = app;
                }
            }
        }
    }

    /// Computes minimal set of asserted equality literals explaining `a == b`
    /// using Nieuwenhuis-Oliveras O(log N) LCA over the proof forest.
    pub fn explainEqual(self: *EufSolver, a: TermId, b: TermId, out_reason_lits: *std.ArrayList(sat.Lit)) Allocator.Error!void {
        if (a == b) return;
        std.debug.assert(self.find(a) == self.find(b));

        var pending: std.ArrayList(struct { x: TermId, y: TermId }) = .empty;
        defer pending.deinit(self.allocator);
        var seen_lits: std.AutoHashMapUnmanaged(sat.Lit, void) = .empty;
        defer seen_lits.deinit(self.allocator);

        try pending.append(self.allocator, .{ .x = a, .y = b });

        while (pending.items.len > 0) {
            const pair = pending.pop().?;
            if (pair.x == pair.y) continue;
            const lca = self.findLca(pair.x, pair.y);

            const endpoints = [_]TermId{ pair.x, pair.y };
            for (endpoints) |start| {
                var cur = start;
                while (cur != lca) {
                    const edge = self.pf_edge.items[cur];
                    switch (edge) {
                        .direct => |d| {
                            const gop = try seen_lits.getOrPut(self.allocator, d.reason_lit);
                            if (!gop.found_existing) {
                                try out_reason_lits.append(self.allocator, d.reason_lit);
                            }
                        },
                        .congruence => |cg| {
                            const na = self.nodes.items[cg.lhs_app];
                            const nb = self.nodes.items[cg.rhs_app];
                            const aa = self.arg_pool.items[na.args_offset..][0..na.args_len];
                            const ab = self.arg_pool.items[nb.args_offset..][0..nb.args_len];
                            for (aa, ab) |ax, ay| {
                                if (ax != ay) try pending.append(self.allocator, .{ .x = ax, .y = ay });
                            }
                        },
                    }
                    cur = self.pf_parent.items[cur];
                }
            }
        }
    }

    /// Exports an independent `ProofCertificate.congruence` proving `a == b`,
    /// directly verifiable by `ProofChecker.verify`!
    pub fn buildCongruenceCert(
        self: *EufSolver,
        allocator: Allocator,
        a: TermId,
        b: TermId,
        eq_idx_map: *const std.AutoHashMapUnmanaged(sat.Lit, u32),
    ) Allocator.Error!proof.ProofCertificate {
        var steps: std.ArrayList(proof.CongruenceStep) = .empty;
        errdefer {
            for (steps.items) |st| if (st == .cong) allocator.free(st.cong.arg_steps);
            steps.deinit(allocator);
        }
        _ = try self.emitProofPath(allocator, a, b, eq_idx_map, &steps);
        return .{ .congruence = .{ .steps = try steps.toOwnedSlice(allocator) } };
    }

    fn emitProofPath(
        self: *EufSolver,
        allocator: Allocator,
        a: TermId,
        b: TermId,
        eq_idx_map: *const std.AutoHashMapUnmanaged(sat.Lit, u32),
        steps: *std.ArrayList(proof.CongruenceStep),
    ) Allocator.Error!u32 {
        if (a == b) {
            const idx: u32 = @intCast(steps.items.len);
            try steps.append(allocator, .{ .refl = a });
            return idx;
        }
        const lca = self.findLca(a, b);

        // Collect path a -> ... -> lca (forward) and b -> ... -> lca (reversed to lca -> ... -> b).
        var left_edges: std.ArrayList(struct { from: TermId, to: TermId, edge: ProofEdge }) = .empty;
        defer left_edges.deinit(allocator);
        var cur = a;
        while (cur != lca) {
            const p = self.pf_parent.items[cur];
            try left_edges.append(allocator, .{ .from = cur, .to = p, .edge = self.pf_edge.items[cur] });
            cur = p;
        }

        var right_edges: std.ArrayList(struct { from: TermId, to: TermId, edge: ProofEdge }) = .empty;
        defer right_edges.deinit(allocator);
        cur = b;
        while (cur != lca) {
            const p = self.pf_parent.items[cur];
            try right_edges.append(allocator, .{ .from = p, .to = cur, .edge = flipEdge(self.pf_edge.items[cur]) });
            cur = p;
        }

        var chain_step: ?u32 = null;
        for (left_edges.items) |e| {
            const s = try self.emitSingleEdge(allocator, e.from, e.to, e.edge, eq_idx_map, steps);
            if (chain_step) |prev| {
                const t_idx: u32 = @intCast(steps.items.len);
                try steps.append(allocator, .{ .trans = .{ .left_step = prev, .right_step = s } });
                chain_step = t_idx;
            } else {
                chain_step = s;
            }
        }
        var r_idx: usize = right_edges.items.len;
        while (r_idx > 0) {
            r_idx -= 1;
            const e = right_edges.items[r_idx];
            const s = try self.emitSingleEdge(allocator, e.from, e.to, e.edge, eq_idx_map, steps);
            if (chain_step) |prev| {
                const t_idx: u32 = @intCast(steps.items.len);
                try steps.append(allocator, .{ .trans = .{ .left_step = prev, .right_step = s } });
                chain_step = t_idx;
            } else {
                chain_step = s;
            }
        }
        return chain_step.?;
    }

    fn emitSingleEdge(
        self: *EufSolver,
        allocator: Allocator,
        from: TermId,
        to: TermId,
        edge: ProofEdge,
        eq_idx_map: *const std.AutoHashMapUnmanaged(sat.Lit, u32),
        steps: *std.ArrayList(proof.CongruenceStep),
    ) Allocator.Error!u32 {
        switch (edge) {
            .direct => |d| {
                const assume_idx: u32 = @intCast(steps.items.len);
                const problem_idx = eq_idx_map.get(d.reason_lit) orelse d.eq_idx;
                try steps.append(allocator, .{ .assume_eq = problem_idx });
                if (d.lhs == from and d.rhs == to) return assume_idx;
                const sym_idx: u32 = @intCast(steps.items.len);
                try steps.append(allocator, .{ .symm = assume_idx });
                return sym_idx;
            },
            .congruence => |cg| {
                const na = self.nodes.items[from];
                const nb = self.nodes.items[to];
                const aa = self.arg_pool.items[na.args_offset..][0..na.args_len];
                const ab = self.arg_pool.items[nb.args_offset..][0..nb.args_len];
                const arg_steps = try allocator.alloc(u32, aa.len);
                errdefer allocator.free(arg_steps);
                for (aa, ab, 0..) |ax, ay, idx| {
                    arg_steps[idx] = try self.emitProofPath(allocator, ax, ay, eq_idx_map, steps);
                }
                _ = cg;
                const c_idx: u32 = @intCast(steps.items.len);
                try steps.append(allocator, .{ .cong = .{ .lhs_node = from, .rhs_node = to, .arg_steps = arg_steps } });
                return c_idx;
            },
        }
    }

    /// Builds a `proof.AppNode` array matching `self.nodes` for `ProofChecker.verify`.
    pub fn snapshotAppNodes(self: *const EufSolver, allocator: Allocator) Allocator.Error![]proof.AppNode {
        const out = try allocator.alloc(proof.AppNode, self.nodes.items.len);
        for (self.nodes.items, 0..) |n, idx| {
            out[idx] = .{
                .func_id = n.func_id,
                .args = self.arg_pool.items[n.args_offset..][0..n.args_len],
            };
        }
        return out;
    }

    fn buildConflictClause(self: *EufSolver, lhs: TermId, rhs: TermId, diseq_lit: sat.Lit) Allocator.Error![]const sat.Lit {
        self.conflict_buf.clearRetainingCapacity();
        // `diseq_lit` was asserted TRUE (representing `lhs != rhs`), so its negation is FALSE in the conflict clause.
        try self.conflict_buf.append(self.allocator, sat.neg(diseq_lit));
        var reasons: std.ArrayList(sat.Lit) = .empty;
        defer reasons.deinit(self.allocator);
        try self.explainEqual(lhs, rhs, &reasons);
        for (reasons.items) |r| {
            try self.conflict_buf.append(self.allocator, sat.neg(r));
        }
        return self.conflict_buf.items;
    }

    fn rerootProofTree(self: *EufSolver, node: TermId) Allocator.Error!void {
        if (self.pf_parent.items[node] == invalid_term) return;

        // Collect path from `node` up to its proof-tree root.
        var path: std.ArrayList(TermId) = .empty;
        defer path.deinit(self.allocator);
        var cur = node;
        while (cur != invalid_term) {
            try path.append(self.allocator, cur);
            cur = self.pf_parent.items[cur];
        }

        // Save original parents/edges for exact O(path_len) undo.
        for (path.items) |n| {
            try self.pf_rev_undo.append(self.allocator, .{
                .node = n,
                .prev_parent = self.pf_parent.items[n],
                .prev_edge = self.pf_edge.items[n],
            });
        }

        // Reverse pointers from root down to `node`.
        var idx: usize = path.items.len - 1;
        while (idx > 0) : (idx -= 1) {
            const child = path.items[idx - 1];
            const parent = path.items[idx];
            self.pf_parent.items[parent] = child;
            self.pf_edge.items[parent] = flipEdge(self.pf_edge.items[child]);
        }
        self.pf_parent.items[node] = invalid_term;
    }

    fn findLca(self: *EufSolver, a: TermId, b: TermId) TermId {
        self.lca_gen +%= 1;
        if (self.lca_gen == 0) {
            @memset(self.lca_marks.items, 0);
            self.lca_gen = 1;
        }
        var cur = a;
        while (cur != invalid_term) {
            self.lca_marks.items[cur] = self.lca_gen;
            cur = self.pf_parent.items[cur];
        }
        cur = b;
        while (cur != invalid_term) {
            if (self.lca_marks.items[cur] == self.lca_gen) return cur;
            cur = self.pf_parent.items[cur];
        }
        unreachable; // `a` and `b` are guaranteed in the same equivalence class
    }
};

fn flipEdge(edge: ProofEdge) ProofEdge {
    return switch (edge) {
        .direct => |d| .{
            .direct = .{
                .reason_lit = d.reason_lit,
                .eq_idx = d.eq_idx,
                .lhs = d.lhs, // keep original orientation so `emitSingleEdge` knows whether to emit `.symm`
                .rhs = d.rhs,
            },
        },
        .congruence => |cg| .{ .congruence = .{
            .lhs_app = cg.rhs_app,
            .rhs_app = cg.lhs_app,
        } },
    };
}
