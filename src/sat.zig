const std = @import("std");
const Allocator = std.mem.Allocator;
const proof = @import("proof.zig");
const inprocess = @import("inprocess.zig");

pub const Var = u32;
pub const Lit = u32;
pub const ClauseRef = u32;

pub const invalid_clause: ClauseRef = std.math.maxInt(u32);
pub const theory_reason_tag: ClauseRef = std.math.maxInt(u32) - 1;
const binary_watch_bit: u32 = 0x8000_0000;
const cref_mask: u32 = 0x7FFF_FFFF;

pub const LBool = enum(u8) {
    unassigned = 0,
    true_ = 1,
    false_ = 2,
};

pub inline fn posLit(v: Var) Lit {
    return v << 1;
}

pub inline fn negLit(v: Var) Lit {
    return (v << 1) | 1;
}

pub inline fn litFromSign(v: Var, negated: bool) Lit {
    return (v << 1) | @as(u32, @intFromBool(negated));
}

pub inline fn neg(l: Lit) Lit {
    return l ^ 1;
}

pub inline fn varOf(l: Lit) Var {
    return l >> 1;
}

pub inline fn isNeg(l: Lit) bool {
    return (l & 1) != 0;
}

pub const SolveResult = enum {
    sat,
    unsat,
    unknown,
};

pub const TheoryAction = union(enum) {
    ok,
    recheck,
    conflict: []const Lit,
};

pub const Error = Allocator.Error || error{
    InvalidVar,
};

const Watch = struct {
    blocker: Lit,
    tag_cref: u32,
};

pub const ClauseFlags = packed struct(u16) {
    learned: bool = false,
    deleted: bool = false,
    used: bool = false,
    vivifying: bool = false,
    tier: u2 = 0, // 0: original/core (lbd<=2), 1: tier2 (3..6), 2: local (>6)
    _pad: u10 = 0,
};

pub const ClauseHeader = struct {
    offset: u32,
    len: u32,
    lbd: u16,
    flags: ClauseFlags,
};

pub const BveEntry = struct {
    v: Var,
    pos_clauses: [][]Lit,
    neg_clauses: [][]Lit,

    pub fn deinit(self: *const BveEntry, allocator: Allocator) void {
        for (self.pos_clauses) |c| allocator.free(c);
        allocator.free(self.pos_clauses);
        for (self.neg_clauses) |c| allocator.free(c);
        allocator.free(self.neg_clauses);
    }
};

pub const InitialPhase = enum(u8) {
    negative,
    positive,
    alternating,
    random,
};

pub const SatConfig = struct {
    var_decay: f64 = 0.95,
    ema_restart_factor: f64 = 0.80, // <= 0 disables EMA restart (uses pure Luby)
    luby_base: u64 = 100,
    initial_phase: InitialPhase = .negative,
    random_seed: u64 = 0x1234_5678_9abc_def0,
    reduce_init: u64 = 2000,
    enable_clause_minimization: bool = true,
    enable_inprocessing: bool = true,
    enable_rephasing: bool = true,
    first_inprocess_conflicts: u64 = 300,
    rephase_interval: u64 = 4000,
    inprocess_interval: u64 = 3000,
};

/// Thread-safe bounded shared learned-clause exchange bus (units & glue clauses LBD <= 2, len <= 4).
pub const SharedClauseBus = struct {
    pub const max_clause_len = 4;
    pub const Entry = struct {
        sender: u32,
        len: u8,
        lits: [max_clause_len]Lit,
    };

    allocator: Allocator,
    lock: std.atomic.Mutex = .unlocked,
    entries: std.ArrayList(Entry) = .empty,
    max_entries: usize = 4096,

    pub fn init(allocator: Allocator) SharedClauseBus {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *SharedClauseBus) void {
        self.entries.deinit(self.allocator);
    }

    fn acquire(self: *SharedClauseBus) void {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
    }

    pub fn publish(self: *SharedClauseBus, sender: u32, lits: []const Lit) void {
        if (lits.len == 0 or lits.len > max_clause_len) return;
        self.acquire();
        defer self.lock.unlock();
        if (self.entries.items.len >= self.max_entries) return;
        var e: Entry = .{ .sender = sender, .len = @intCast(lits.len), .lits = .{ 0, 0, 0, 0 } };
        @memcpy(e.lits[0..lits.len], lits);
        self.entries.append(self.allocator, e) catch {};
    }

    pub fn snapshotFrom(self: *SharedClauseBus, cursor: *usize, out: *std.ArrayList(Entry), alloc: Allocator) Allocator.Error!void {
        self.acquire();
        defer self.lock.unlock();
        const cur = cursor.*;
        if (cur >= self.entries.items.len) return;
        try out.appendSlice(alloc, self.entries.items[cur..]);
        cursor.* = self.entries.items.len;
    }

    pub fn count(self: *SharedClauseBus) usize {
        self.acquire();
        defer self.lock.unlock();
        return self.entries.items.len;
    }
};

/// Thread-safe monotonic chronological RUP proof log shared across parallel portfolio workers.
/// Because unit propagation is monotone under clause addition and shared bus clauses are logged
/// here BEFORE being published to `SharedClauseBus`, every step appended by any worker is
/// strictly RUP wrt `orig_clauses U SharedRupLog[0..step]`.
pub const SharedRupLog = struct {
    allocator: Allocator,
    lock: std.atomic.Mutex = .unlocked,
    steps: std.ArrayList([]u32) = .empty,
    sealed: bool = false,

    pub fn init(allocator: Allocator) SharedRupLog {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *SharedRupLog) void {
        for (self.steps.items) |c| self.allocator.free(c);
        self.steps.deinit(self.allocator);
    }

    fn acquire(self: *SharedRupLog) void {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
    }

    pub fn appendAdd(self: *SharedRupLog, lits: []const Lit) Allocator.Error!void {
        self.acquire();
        defer self.lock.unlock();
        if (self.sealed) return;
        const copy = try self.allocator.dupe(u32, lits);
        errdefer self.allocator.free(copy);
        try self.steps.append(self.allocator, copy);
        if (lits.len == 0) {
            self.sealed = true;
        }
    }
};

pub const Stats = struct {
    decisions: u64 = 0,
    propagations: u64 = 0,
    conflicts: u64 = 0,
    restarts: u64 = 0,
    learned_clauses: u64 = 0,
    deleted_clauses: u64 = 0,
    theory_propagations: u64 = 0,
    theory_conflicts: u64 = 0,
    subsumed_clauses: u64 = 0,
    ssr_strengthened: u64 = 0,
    vivified_clauses: u64 = 0,
    probed_units: u64 = 0,
    hbr_binaries: u64 = 0,
    eliminated_vars: u64 = 0,
    rephases: u64 = 0,
};

const NoOpTheory = struct {
    pub fn propagate(_: *@This(), _: *SatSolver, _: usize) Error!TheoryAction {
        return .ok;
    }
    pub fn explain(_: *@This(), _: *SatSolver, _: Lit, _: *std.ArrayList(Lit)) Error!void {}
    pub fn finalCheck(_: *@This(), _: *SatSolver) Error!TheoryAction {
        return .ok;
    }
    pub fn backtrack(_: *@This(), _: u32) void {}
};

/// Flat SoA High-Speed CDCL SAT Core with:
/// - 2-Watched Literals + blocking literals + inline binary-clause fast path
/// - EVSIDS binary max-heap activity ordering + phase saving
/// - 1-UIP conflict analysis + recursive self-subsuming clause minimization
/// - LBD tiered clause database (core/tier2/local) + periodic reduction
/// - Glucose EMA + Luby restarts
/// - Incremental `push()`/`pop()` scopes + assumption solving
/// - Optional DRAT/RUP proof logging verifiable by `ProofChecker`
/// - Native CDCL(T) theory propagation/explanation/final-check hook
pub const SatSolver = struct {
    allocator: Allocator,

    // Flat clause arena (SoA)
    clauses: std.ArrayList(ClauseHeader) = .empty,
    clause_lits: std.ArrayList(Lit) = .empty,
    watches: std.ArrayList(std.ArrayList(Watch)) = .empty,

    // SoA per-variable arrays
    assigns: std.ArrayList(u8) = .empty, // 0=unassigned, 1=true, 2=false
    saved_phase: std.ArrayList(u8) = .empty, // 0=neg, 1=pos
    levels: std.ArrayList(u32) = .empty,
    reasons: std.ArrayList(ClauseRef) = .empty,
    activity: std.ArrayList(f64) = .empty,
    seen: std.ArrayList(u8) = .empty,
    heap_pos: std.ArrayList(u32) = .empty,
    order_heap: std.ArrayList(Var) = .empty,

    // Assignment trail
    trail: std.ArrayList(Lit) = .empty,
    trail_lim: std.ArrayList(u32) = .empty,
    qhead: usize = 0,
    theory_qhead: usize = 0,

    // Conflict analysis reusable scratch
    learnt_buf: std.ArrayList(Lit) = .empty,
    explain_buf: std.ArrayList(Lit) = .empty,
    toclear_buf: std.ArrayList(Var) = .empty,
    min_stack: std.ArrayList(Var) = .empty,
    lbd_marks: std.ArrayList(u32) = .empty,
    lbd_gen: u32 = 0,

    // EVSIDS & restart state
    var_inc: f64 = 1.0,
    fast_ema: f64 = 0.0,
    slow_ema: f64 = 0.0,
    conflicts_since_restart: u64 = 0,
    luby_index: u32 = 1,
    luby_limit: u64 = 100,
    next_reduce_conflicts: u64 = 2000,
    reduce_interval: u64 = 2000,

    // Incremental push/pop scope activation literals
    scope_lits: std.ArrayList(Lit) = .empty,
    unsat_at_root: bool = false,
    conflict_budget: u64 = std.math.maxInt(u64),
    stats: Stats = .{},

    // Parallel portfolio configuration, cancellation & clause-exchange hooks
    config: SatConfig = .{},
    cancel_flag: ?*const std.atomic.Value(bool) = null,
    shared_bus: ?*SharedClauseBus = null,
    worker_id: u32 = 0,
    bus_cursor: usize = 0,

    // Minimal UNSAT core (subset of user assumption literals) after `solveWithAssumptions` returns `.unsat`
    unsat_core: std.ArrayList(Lit) = .empty,

    // Phase 5 CaDiCaL-grade inprocessing, BVE reconstruction & target/best rephasing
    best_phase: std.ArrayList(u8) = .empty,
    eliminated: std.ArrayList(u8) = .empty,
    frozen: std.ArrayList(u8) = .empty,
    bve_stack: std.ArrayList(BveEntry) = .empty,
    max_trail_len: usize = 0,
    next_rephase_conflicts: u64 = 4000,
    rephase_count: u32 = 0,
    next_inprocess_conflicts: u64 = 300,
    preprocessed_once: bool = false,

    // Optional DRAT/RUP & unified SMT proof logging + backward-cone RUP trimming (`v1.1.0`)
    enable_proof_log: bool = false,
    enable_proof_trimming: bool = true,
    lock_orig_clauses: bool = false,
    orig_clauses_log: std.ArrayList([]Lit) = .empty,
    rup_steps: std.ArrayList(proof.RupStep) = .empty,
    proof_step_sink: ?*std.ArrayList(proof.SmtStep) = null,
    shared_rup_log: ?*SharedRupLog = null,

    pub fn init(allocator: Allocator) SatSolver {
        return .{ .allocator = allocator };
    }

    pub fn initWithConfig(allocator: Allocator, config: SatConfig) SatSolver {
        return .{
            .allocator = allocator,
            .config = config,
            .luby_limit = config.luby_base,
            .next_reduce_conflicts = config.reduce_init,
            .reduce_interval = config.reduce_init,
            .next_rephase_conflicts = config.rephase_interval,
            .next_inprocess_conflicts = @min(@as(u64, 300), config.inprocess_interval),
        };
    }

    pub fn initWithProofLog(allocator: Allocator) SatSolver {
        return .{ .allocator = allocator, .enable_proof_log = true };
    }

    pub fn deinit(self: *SatSolver) void {
        self.clauses.deinit(self.allocator);
        self.clause_lits.deinit(self.allocator);
        for (self.watches.items) |*wl| wl.deinit(self.allocator);
        self.watches.deinit(self.allocator);

        self.assigns.deinit(self.allocator);
        self.saved_phase.deinit(self.allocator);
        self.levels.deinit(self.allocator);
        self.reasons.deinit(self.allocator);
        self.activity.deinit(self.allocator);
        self.seen.deinit(self.allocator);
        self.heap_pos.deinit(self.allocator);
        self.order_heap.deinit(self.allocator);

        self.trail.deinit(self.allocator);
        self.trail_lim.deinit(self.allocator);

        self.learnt_buf.deinit(self.allocator);
        self.explain_buf.deinit(self.allocator);
        self.toclear_buf.deinit(self.allocator);
        self.min_stack.deinit(self.allocator);
        self.lbd_marks.deinit(self.allocator);
        self.scope_lits.deinit(self.allocator);

        for (self.orig_clauses_log.items) |c| self.allocator.free(c);
        self.orig_clauses_log.deinit(self.allocator);
        for (self.rup_steps.items) |st| switch (st) {
            .add => |l| self.allocator.free(l),
            .delete => |l| self.allocator.free(l),
        };
        self.rup_steps.deinit(self.allocator);
        self.unsat_core.deinit(self.allocator);
        self.best_phase.deinit(self.allocator);
        self.eliminated.deinit(self.allocator);
        self.frozen.deinit(self.allocator);
        for (self.bve_stack.items) |*e| e.deinit(self.allocator);
        self.bve_stack.deinit(self.allocator);
    }

    pub fn freezeVar(self: *SatSolver, v: Var) void {
        if (v < self.frozen.items.len) self.frozen.items[v] = 1;
    }

    /// Returns the minimal UNSAT core (subset of user assumption literals) from the last
    /// `.unsat` call to `solveWithAssumptions` / `solveWithTheory`.
    pub fn unsatCore(self: *const SatSolver) []const Lit {
        return self.unsat_core.items;
    }

    pub fn varCount(self: *const SatSolver) usize {
        return self.assigns.items.len;
    }

    pub fn currentLevel(self: *const SatSolver) u32 {
        return @intCast(self.trail_lim.items.len);
    }

    pub fn newVar(self: *SatSolver) Allocator.Error!Var {
        const v: Var = @intCast(self.assigns.items.len);
        const old_len = self.assigns.items.len;
        const old_wlen = self.watches.items.len;
        const old_hlen = self.order_heap.items.len;
        errdefer {
            self.assigns.shrinkRetainingCapacity(old_len);
            self.saved_phase.shrinkRetainingCapacity(old_len);
            self.best_phase.shrinkRetainingCapacity(old_len);
            self.eliminated.shrinkRetainingCapacity(old_len);
            self.frozen.shrinkRetainingCapacity(old_len);
            self.levels.shrinkRetainingCapacity(old_len);
            self.reasons.shrinkRetainingCapacity(old_len);
            self.activity.shrinkRetainingCapacity(old_len);
            self.seen.shrinkRetainingCapacity(old_len);
            self.heap_pos.shrinkRetainingCapacity(old_len);
            while (self.watches.items.len > old_wlen) {
                var wl = self.watches.pop().?;
                wl.deinit(self.allocator);
            }
            self.order_heap.shrinkRetainingCapacity(old_hlen);
        }

        const init_phase: u8 = switch (self.config.initial_phase) {
            .negative => 0,
            .positive => 1,
            .alternating => @intCast(v & 1),
            .random => @intCast(((@as(u64, v) *% 0x9e3779b97f4a7c15 ^ self.config.random_seed) >> 32) & 1),
        };
        try self.assigns.append(self.allocator, 0);
        try self.saved_phase.append(self.allocator, init_phase);
        try self.best_phase.append(self.allocator, init_phase);
        try self.eliminated.append(self.allocator, 0);
        try self.frozen.append(self.allocator, 0);
        try self.levels.append(self.allocator, 0);
        try self.reasons.append(self.allocator, invalid_clause);
        try self.activity.append(self.allocator, 0.0);
        try self.seen.append(self.allocator, 0);
        try self.heap_pos.append(self.allocator, std.math.maxInt(u32));
        try self.watches.append(self.allocator, .empty);
        try self.watches.append(self.allocator, .empty);
        try self.trail.ensureTotalCapacity(self.allocator, self.assigns.items.len);
        try self.order_heap.ensureTotalCapacity(self.allocator, self.assigns.items.len);
        try self.heapInsert(v);
        return v;
    }

    pub fn ensureVar(self: *SatSolver, v: Var) Allocator.Error!void {
        while (self.assigns.items.len <= v) {
            _ = try self.newVar();
        }
    }

    pub inline fn litVal(self: *const SatSolver, l: Lit) LBool {
        const av = self.assigns.items[varOf(l)];
        if (av == 0) return .unassigned;
        const is_pos_true = (av == 1);
        return if (is_pos_true != isNeg(l)) .true_ else .false_;
    }

    pub inline fn varVal(self: *const SatSolver, v: Var) LBool {
        return @enumFromInt(self.assigns.items[v]);
    }

    pub fn modelValue(self: *const SatSolver, v: Var) bool {
        return self.assigns.items[v] == 1;
    }

    /// Incremental scope push using a fresh activation literal.
    pub fn push(self: *SatSolver) Allocator.Error!void {
        self.backtrack(0);
        if (self.bve_stack.items.len > 0) try self.reactivateAllEliminated();
        const act_var = try self.newVar();
        self.frozen.items[act_var] = 1;
        try self.scope_lits.append(self.allocator, posLit(act_var));
    }

    /// Incremental scope pop: permanently disables all clauses added in the top scope.
    pub fn pop(self: *SatSolver) Error!void {
        const act_lit = self.scope_lits.pop() orelse return;
        self.backtrack(0);
        if (!self.lock_orig_clauses and self.enable_proof_log) {
            const unit_deact = try self.allocator.alloc(Lit, 1);
            unit_deact[0] = neg(act_lit);
            errdefer self.allocator.free(unit_deact);
            try self.orig_clauses_log.append(self.allocator, unit_deact);
        }
        if (!self.unsat_at_root) {
            if (self.litVal(neg(act_lit)) == .false_) {
                self.unsat_at_root = true;
            } else if (self.litVal(neg(act_lit)) == .unassigned) {
                try self.enqueue(neg(act_lit), invalid_clause);
                if ((try self.propagate()) != null) self.unsat_at_root = true;
            }
        }
    }

    /// Adds a clause to the database (scoped under the current `push()` level if active).
    pub fn addClause(self: *SatSolver, raw_lits: []const Lit) Error!void {
        // Ensure we are at decision level 0 for permanent/scoped user clause addition.
        if (self.currentLevel() > 0) self.backtrack(0);
        if (self.bve_stack.items.len > 0) {
            for (raw_lits) |l| {
                const v = varOf(l);
                if (v < self.eliminated.items.len and self.eliminated.items[v] != 0) {
                    try self.reactivateAllEliminated();
                    break;
                }
            }
        }

        if (!self.lock_orig_clauses and self.enable_proof_log) {
            const has_sc = self.scope_lits.items.len > 0;
            const copy = try self.allocator.alloc(Lit, raw_lits.len + @as(usize, if (has_sc) 1 else 0));
            errdefer self.allocator.free(copy);
            @memcpy(copy[0..raw_lits.len], raw_lits);
            if (has_sc) {
                copy[raw_lits.len] = neg(self.scope_lits.items[self.scope_lits.items.len - 1]);
            }
            try self.orig_clauses_log.append(self.allocator, copy);
        }

        if (self.unsat_at_root) return;

        var buf: std.ArrayList(Lit) = .empty;
        defer buf.deinit(self.allocator);
        try buf.ensureTotalCapacity(self.allocator, raw_lits.len + 1);
        for (raw_lits) |l| {
            try self.ensureVar(varOf(l));
            buf.appendAssumeCapacity(l);
        }
        if (self.scope_lits.items.len > 0) {
            buf.appendAssumeCapacity(neg(self.scope_lits.items[self.scope_lits.items.len - 1]));
        }

        std.mem.sort(Lit, buf.items, {}, std.sort.asc(Lit));

        // Deduplicate, check tautology, and strip level-0 falsified literals.
        var write_idx: usize = 0;
        var prev: ?Lit = null;
        for (buf.items) |l| {
            if (prev) |p| {
                if (l == p) continue;
                if (l == neg(p)) return; // Tautology
            }
            prev = l;
            switch (self.litVal(l)) {
                .true_ => return, // Already satisfied at level 0
                .false_ => continue, // Falsified at level 0
                .unassigned => {
                    buf.items[write_idx] = l;
                    write_idx += 1;
                },
            }
        }
        const cleaned = buf.items[0..write_idx];

        if (cleaned.len == 0) {
            self.unsat_at_root = true;
            try self.logRupAdd(&.{});
            return;
        }
        if (cleaned.len == 1) {
            try self.enqueue(cleaned[0], invalid_clause);
            if ((try self.propagate()) != null) {
                self.unsat_at_root = true;
                try self.logRupAdd(&.{});
            }
            return;
        }
        _ = try self.attachClause(cleaned, false, 0);
    }

    pub fn addUnit(self: *SatSolver, a: Lit) Error!void {
        try self.addClause(&.{a});
    }

    pub fn addBinary(self: *SatSolver, a: Lit, b: Lit) Error!void {
        try self.addClause(&.{ a, b });
    }

    pub fn addTernary(self: *SatSolver, a: Lit, b: Lit, c: Lit) Error!void {
        try self.addClause(&.{ a, b, c });
    }

    /// Enqueues a theory-propagated literal during CDCL(T) `theory.propagate`.
    /// Returns `false` if the literal is already falsified (caller should emit conflict).
    pub fn enqueueTheoryLit(self: *SatSolver, l: Lit) Allocator.Error!bool {
        switch (self.litVal(l)) {
            .true_ => return true,
            .false_ => return false,
            .unassigned => {
                self.stats.theory_propagations += 1;
                try self.enqueue(l, theory_reason_tag);
                return true;
            },
        }
    }

    pub fn solve(self: *SatSolver) Error!SolveResult {
        var noop: NoOpTheory = .{};
        return self.solveWithTheory(&.{}, &noop);
    }

    pub fn solveWithAssumptions(self: *SatSolver, assumptions: []const Lit) Error!SolveResult {
        var noop: NoOpTheory = .{};
        return self.solveWithTheory(assumptions, &noop);
    }

    /// Main CDCL(T) search loop with optional assumptions and theory solver hook.
    pub fn solveWithTheory(self: *SatSolver, extra_assumptions: []const Lit, theory: anytype) !SolveResult {
        self.unsat_core.clearRetainingCapacity();
        if (self.unsat_at_root) return .unsat;

        // Backtrack to level 0 before starting a fresh incremental call & clear BVE witness values.
        self.backtrackWithTheory(0, theory);
        for (self.bve_stack.items) |e| self.assigns.items[e.v] = 0;
        if (extra_assumptions.len > 0 and self.bve_stack.items.len > 0) {
            for (extra_assumptions) |a| {
                const v = varOf(a);
                if (v < self.eliminated.items.len and self.eliminated.items[v] != 0) {
                    try self.reactivateAllEliminated();
                    break;
                }
            }
        }

        var all_assumptions: std.ArrayList(Lit) = .empty;
        defer all_assumptions.deinit(self.allocator);
        try all_assumptions.ensureTotalCapacity(self.allocator, self.scope_lits.items.len + extra_assumptions.len);
        all_assumptions.appendSliceAssumeCapacity(self.scope_lits.items);
        for (extra_assumptions) |a| {
            try self.ensureVar(varOf(a));
            all_assumptions.appendAssumeCapacity(a);
        }

        const has_assumptions = all_assumptions.items.len > 0;
        const is_pure_sat = (@TypeOf(theory) == *NoOpTheory) and !has_assumptions;
        const log_rup = (@TypeOf(theory) == *NoOpTheory and self.enable_proof_log) or self.proof_step_sink != null or self.shared_rup_log != null;

        // Initial level-0 propagation.
        if ((try self.propagate()) != null) {
            self.unsat_at_root = true;
            if (log_rup) try self.logRupAdd(&.{});
            return .unsat;
        }

        // Arm first CaDiCaL inprocessing pass for `first_inprocess_conflicts` so <150-conflict
        // microsecond queries pay zero preprocessing overhead while hard SAT/BV/FP queries get full BVE+vivify!
        if (!self.preprocessed_once) {
            self.next_inprocess_conflicts = self.stats.conflicts + self.config.first_inprocess_conflicts;
        }

        var local_conflicts: u64 = 0;

        while (true) {
            // 1. SAT BCP + Theory propagation fixpoint.
            var conflict_cref: ?ClauseRef = null;
            var theory_conflict: ?[]const Lit = null;

            while (true) {
                if (try self.propagate()) |cref| {
                    conflict_cref = cref;
                    break;
                }
                if (self.theory_qhead < self.trail.items.len) {
                    const start_idx = self.theory_qhead;
                    self.theory_qhead = self.trail.items.len;
                    switch (try theory.propagate(self, start_idx)) {
                        .ok, .recheck => {},
                        .conflict => |clits| {
                            self.stats.theory_conflicts += 1;
                            theory_conflict = clits;
                            break;
                        },
                    }
                    if (self.qhead < self.trail.items.len) continue;
                }
                break;
            }

            // Track longest conflict-free trail (`best_phase`) for CaDiCaL target/best rephasing.
            if (conflict_cref == null and theory_conflict == null and self.trail.items.len > self.max_trail_len) {
                self.max_trail_len = self.trail.items.len;
                for (self.trail.items) |tl| {
                    self.best_phase.items[varOf(tl)] = if (isNeg(tl)) 0 else 1;
                }
            }

            // 2. Conflict handling (SAT or Theory conflict -> 1-UIP learning & non-chronological backjump).
            if (conflict_cref != null or theory_conflict != null) {
                self.stats.conflicts += 1;
                local_conflicts += 1;
                self.conflicts_since_restart += 1;
                if (local_conflicts > self.conflict_budget) {
                    self.backtrackWithTheory(0, theory);
                    return .unknown;
                }
                if ((local_conflicts & 63) == 0) {
                    if (self.cancel_flag) |cf| {
                        if (cf.load(.acquire)) {
                            self.backtrackWithTheory(0, theory);
                            return .unknown;
                        }
                    }
                }

                // For a theory conflict whose literals are all below currentLevel, backjump to max_lvl first.
                if (theory_conflict) |clits| {
                    var max_lvl: u32 = 0;
                    for (clits) |l| {
                        const lvl = self.levels.items[varOf(l)];
                        if (lvl > max_lvl) max_lvl = lvl;
                    }
                    if (max_lvl == 0) {
                        if (!has_assumptions) {
                            self.unsat_at_root = true;
                            if (log_rup) try self.logRupAdd(&.{});
                        }
                        self.backtrackWithTheory(0, theory);
                        return .unsat;
                    }
                    if (max_lvl < self.currentLevel()) {
                        self.backtrackWithTheory(max_lvl, theory);
                    }
                }

                if (self.currentLevel() == 0) {
                    if (!has_assumptions) {
                        self.unsat_at_root = true;
                        if (log_rup) try self.logRupAdd(&.{});
                    }
                    self.backtrackWithTheory(0, theory);
                    return .unsat;
                }

                const analysis = try self.analyzeConflict(conflict_cref, theory_conflict, theory);
                self.updateEma(analysis.lbd);

                self.backtrackWithTheory(analysis.bt_level, theory);

                if (self.learnt_buf.items.len == 1) {
                    if (log_rup) try self.logRupAdd(self.learnt_buf.items);
                    try self.enqueue(self.learnt_buf.items[0], invalid_clause);
                } else {
                    const cref = try self.attachClause(self.learnt_buf.items, true, analysis.lbd);
                    self.stats.learned_clauses += 1;
                    if (log_rup) try self.logRupAdd(self.learnt_buf.items);
                    try self.enqueue(self.learnt_buf.items[0], cref);
                }

                // Publish unit & glue clauses (LBD <= 2, len <= 4) to portfolio bus AFTER `logRupAdd`!
                if (is_pure_sat and self.shared_bus != null) {
                    if (self.learnt_buf.items.len == 1 or (analysis.lbd <= 2 and self.learnt_buf.items.len <= SharedClauseBus.max_clause_len)) {
                        self.shared_bus.?.publish(self.worker_id, self.learnt_buf.items);
                    }
                }

                self.decayVarActivity();

                // Periodic tiered LBD clause database reduction.
                if (self.stats.conflicts >= self.next_reduce_conflicts) {
                    try self.reduceClauseDb(log_rup);
                    self.reduce_interval += 300;
                    self.next_reduce_conflicts = self.stats.conflicts + self.reduce_interval;
                }
                continue;
            }

            // 3. Glucose EMA / Luby restart check (never undoing active assumptions).
            const should_ema_restart = self.config.ema_restart_factor > 0.0 and
                self.conflicts_since_restart >= 50 and
                self.stats.conflicts >= 100 and
                self.fast_ema * self.config.ema_restart_factor > self.slow_ema;
            const should_luby_restart = self.conflicts_since_restart >= self.luby_limit;
            if (self.currentLevel() > 0 and (should_ema_restart or should_luby_restart)) {
                self.stats.restarts += 1;
                self.conflicts_since_restart = 0;
                if (should_luby_restart) {
                    self.luby_index += 1;
                    self.luby_limit = @as(u64, luby(self.luby_index)) * self.config.luby_base;
                }
                self.backtrackWithTheory(0, theory);
                // CaDiCaL-style periodic phase rephasing (`positive` -> `best` -> `inverted` -> `negative`).
                if (self.config.enable_rephasing and self.stats.conflicts >= self.next_rephase_conflicts) {
                    self.rephase();
                    self.next_rephase_conflicts = self.stats.conflicts + self.config.rephase_interval * (@as(u64, self.rephase_count) + 1);
                }
                // CaDiCaL-grade inprocessing: full BVE + SSR + Probing + Vivify on first trigger, then periodic rounds.
                if (is_pure_sat and self.config.enable_inprocessing and self.scope_lits.items.len == 0 and
                    self.stats.conflicts >= self.next_inprocess_conflicts)
                {
                    if (!self.preprocessed_once) {
                        self.preprocessed_once = true;
                        try inprocess.preprocess(self, true);
                    } else {
                        try inprocess.inprocessRound(self, true);
                    }
                    self.next_inprocess_conflicts = self.stats.conflicts + self.config.inprocess_interval + (self.stats.conflicts >> 1);
                    if (self.unsat_at_root) return .unsat;
                }
                // Import sibling-learned unit & glue clauses cleanly at level 0.
                if (is_pure_sat and self.shared_bus != null) {
                    if (!(try self.importSharedClauses())) {
                        self.unsat_at_root = true;
                        return .unsat;
                    }
                }
                continue;
            }

            // 4. Enforce pending assumptions first (one per decision level).
            var next_decision: ?Lit = null;
            while (self.currentLevel() < all_assumptions.items.len) {
                const a_lit = all_assumptions.items[self.currentLevel()];
                switch (self.litVal(a_lit)) {
                    .true_ => {
                        // Already satisfied; push a dummy level to keep level aligned with assumption index.
                        try self.trail_lim.append(self.allocator, @intCast(self.trail.items.len));
                    },
                    .false_ => {
                        // Assumption contradicted! Extract minimal UNSAT core of user assumptions.
                        const scope_count = self.scope_lits.items.len;
                        try self.analyzeFinal(a_lit, scope_count, theory);
                        self.backtrackWithTheory(0, theory);
                        return .unsat;
                    },
                    .unassigned => {
                        next_decision = a_lit;
                        break;
                    },
                }
            }

            // 5. Pick next EVSIDS branching literal if no assumption pending.
            if (next_decision == null) {
                if (self.pickBranchVar()) |v| {
                    const phase = self.saved_phase.items[v];
                    next_decision = if (phase == 1) posLit(v) else negLit(v);
                }
            }

            if (next_decision) |dec_lit| {
                self.stats.decisions += 1;
                try self.trail_lim.append(self.allocator, @intCast(self.trail.items.len));
                try self.enqueue(dec_lit, invalid_clause);
                continue;
            }

            // 6. All boolean variables assigned -> run CDCL(T) final theory check!
            switch (try theory.finalCheck(self)) {
                .ok => {
                    if (self.bve_stack.items.len > 0) self.reconstructModel();
                    return .sat;
                },
                .recheck => {
                    if (self.unsat_at_root) return .unsat;
                    continue;
                },
                .conflict => |clits| {
                    self.stats.theory_conflicts += 1;
                    self.stats.conflicts += 1;
                    local_conflicts += 1;
                    if (local_conflicts > self.conflict_budget) {
                        self.backtrackWithTheory(0, theory);
                        return .unknown;
                    }
                    var max_lvl: u32 = 0;
                    for (clits) |l| {
                        const lvl = self.levels.items[varOf(l)];
                        if (lvl > max_lvl) max_lvl = lvl;
                    }
                    if (max_lvl == 0) {
                        if (!has_assumptions) {
                            self.unsat_at_root = true;
                            if (log_rup) try self.logRupAdd(&.{});
                        }
                        self.backtrackWithTheory(0, theory);
                        return .unsat;
                    }
                    if (max_lvl < self.currentLevel()) {
                        self.backtrackWithTheory(max_lvl, theory);
                    }
                    const analysis = try self.analyzeConflict(null, clits, theory);
                    self.backtrackWithTheory(analysis.bt_level, theory);
                    if (self.learnt_buf.items.len == 1) {
                        if (log_rup) try self.logRupAdd(self.learnt_buf.items);
                        try self.enqueue(self.learnt_buf.items[0], invalid_clause);
                    } else {
                        const cref = try self.attachClause(self.learnt_buf.items, true, analysis.lbd);
                        self.stats.learned_clauses += 1;
                        if (log_rup) try self.logRupAdd(self.learnt_buf.items);
                        try self.enqueue(self.learnt_buf.items[0], cref);
                    }
                    self.decayVarActivity();
                },
            }
        }
    }

    /// Exports the recorded RUP/DRAT proof certificate without backward-cone trimming.
    pub fn buildRupProofUntrimmed(self: *const SatSolver, allocator: Allocator) Allocator.Error!proof.ProofCertificate {
        const steps = try allocator.alloc(proof.RupStep, self.rup_steps.items.len);
        var built: usize = 0;
        errdefer {
            for (steps[0..built]) |st| switch (st) {
                .add => |l| allocator.free(l),
                .delete => |l| allocator.free(l),
            };
            allocator.free(steps);
        }
        for (self.rup_steps.items, 0..) |st, idx| {
            steps[idx] = switch (st) {
                .add => |l| .{ .add = try allocator.dupe(u32, l) },
                .delete => |l| .{ .delete = try allocator.dupe(u32, l) },
            };
            built = idx + 1;
        }
        return .{ .rup = .{ .steps = steps } };
    }

    /// Exports the recorded RUP/DRAT proof certificate (with `v1.1.0` backward-cone RUP trimming
    /// enabled by default when `self.enable_proof_trimming == true`).
    pub fn buildRupProof(self: *const SatSolver, allocator: Allocator) Allocator.Error!proof.ProofCertificate {
        if (!self.enable_proof_trimming or self.rup_steps.items.len == 0) {
            return self.buildRupProofUntrimmed(allocator);
        }
        const orig_views: []const []const u32 = @ptrCast(self.orig_clauses_log.items);
        const trimmed = try @import("proof_io.zig").trimRupSteps(allocator, orig_views, self.rup_steps.items);
        return .{ .rup = .{ .steps = trimmed } };
    }

    /// Builds a self-contained `OwnedProofBundle` (`clauses` + `cert`), pruning both unused original
    /// CNF clauses and dead RUP steps/deletions when `self.enable_proof_trimming == true`!
    pub fn buildProofBundle(self: *const SatSolver, allocator: Allocator) Allocator.Error!@import("proof_io.zig").OwnedProofBundle {
        const pio = @import("proof_io.zig");
        if (!self.enable_proof_trimming or self.rup_steps.items.len == 0) {
            const orig_clauses = try allocator.alloc([]u32, self.orig_clauses_log.items.len);
            var built_orig: usize = 0;
            errdefer {
                for (orig_clauses[0..built_orig]) |c| allocator.free(c);
                allocator.free(orig_clauses);
            }
            for (self.orig_clauses_log.items, 0..) |cl, idx| {
                orig_clauses[idx] = try allocator.dupe(u32, cl);
                built_orig = idx + 1;
            }
            const cert = try self.buildRupProofUntrimmed(allocator);
            return .{ .allocator = allocator, .clauses = orig_clauses, .cert = cert };
        }

        const orig_views: []const []const u32 = @ptrCast(self.orig_clauses_log.items);
        const used_orig = try allocator.alloc(bool, orig_views.len);
        defer allocator.free(used_orig);

        const trimmed_steps = try pio.trimRupStepsEx(allocator, orig_views, self.rup_steps.items, used_orig);
        errdefer {
            for (trimmed_steps) |st| switch (st) {
                .add, .delete => |l| allocator.free(l),
            };
            allocator.free(trimmed_steps);
        }

        var kept_n: usize = 0;
        for (used_orig) |u| {
            if (u) kept_n += 1;
        }
        const orig_clauses = try allocator.alloc([]u32, kept_n);
        var built_orig: usize = 0;
        errdefer {
            for (orig_clauses[0..built_orig]) |c| allocator.free(c);
            allocator.free(orig_clauses);
        }
        for (orig_views, 0..) |cl, idx| {
            if (!used_orig[idx]) continue;
            orig_clauses[built_orig] = try allocator.dupe(u32, cl);
            built_orig += 1;
        }
        return .{
            .allocator = allocator,
            .clauses = orig_clauses,
            .cert = .{ .rup = .{ .steps = trimmed_steps } },
        };
    }

    /// Returns a `proof.Problem` view over original logged CNF clauses for `ProofChecker.verify`.
    pub fn rupProblem(self: *const SatSolver) proof.Problem {
        return .{ .clauses = self.orig_clauses_log.items };
    }

    // --- Internal BCP, 1-UIP Conflict Analysis, Clause DB & EVSIDS Heap ---

    pub fn clauseSlice(self: *const SatSolver, cref: ClauseRef) []const Lit {
        const h = self.clauses.items[cref];
        return self.clause_lits.items[h.offset..][0..h.len];
    }

    pub fn clauseSliceMut(self: *SatSolver, cref: ClauseRef) []Lit {
        const h = self.clauses.items[cref];
        return self.clause_lits.items[h.offset..][0..h.len];
    }

    pub fn attachClause(self: *SatSolver, lits: []const Lit, learned: bool, lbd: u16) Allocator.Error!ClauseRef {
        std.debug.assert(lits.len >= 2);
        const offset: u32 = @intCast(self.clause_lits.items.len);
        const cref: ClauseRef = @intCast(self.clauses.items.len);

        const old_lits_len = self.clause_lits.items.len;
        const old_clauses_len = self.clauses.items.len;
        const w0_idx = neg(lits[0]);
        const w1_idx = neg(lits[1]);
        const old_w0_len = self.watches.items[w0_idx].items.len;
        const old_w1_len = self.watches.items[w1_idx].items.len;
        errdefer {
            self.clause_lits.shrinkRetainingCapacity(old_lits_len);
            self.clauses.shrinkRetainingCapacity(old_clauses_len);
            self.watches.items[w0_idx].shrinkRetainingCapacity(old_w0_len);
            self.watches.items[w1_idx].shrinkRetainingCapacity(old_w1_len);
        }

        try self.clause_lits.appendSlice(self.allocator, lits);
        const tier: u2 = if (!learned or lbd <= 2) 0 else if (lbd <= 6) 1 else 2;
        try self.clauses.append(self.allocator, .{
            .offset = offset,
            .len = @intCast(lits.len),
            .lbd = lbd,
            .flags = .{ .learned = learned, .tier = tier },
        });

        const tag_cref = if (lits.len == 2) (cref | binary_watch_bit) else cref;
        try self.watches.items[w0_idx].append(self.allocator, .{ .blocker = lits[1], .tag_cref = tag_cref });
        try self.watches.items[w1_idx].append(self.allocator, .{ .blocker = lits[0], .tag_cref = tag_cref });
        return cref;
    }

    pub fn enqueue(self: *SatSolver, l: Lit, reason: ClauseRef) Allocator.Error!void {
        const v = varOf(l);
        std.debug.assert(self.assigns.items[v] == 0);
        try self.trail.append(self.allocator, l);
        self.assigns.items[v] = if (isNeg(l)) 2 else 1;
        self.saved_phase.items[v] = if (isNeg(l)) 0 else 1;
        self.levels.items[v] = self.currentLevel();
        self.reasons.items[v] = reason;
    }

    /// High-speed 2-Watched-Literal BCP with blocking literals and inline binary fast path.
    pub fn propagate(self: *SatSolver) Allocator.Error!?ClauseRef {
        while (self.qhead < self.trail.items.len) {
            const p = self.trail.items[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;

            const ws = &self.watches.items[p];
            var read_idx: usize = 0;
            var write_idx: usize = 0;

            while (read_idx < ws.items.len) {
                const w = ws.items[read_idx];
                read_idx += 1;

                // 1. Blocking literal fast-skip (cache hit without touching clause_lits!).
                if (self.litVal(w.blocker) == .true_) {
                    ws.items[write_idx] = w;
                    write_idx += 1;
                    continue;
                }

                const cref = w.tag_cref & cref_mask;
                const cflags = self.clauses.items[cref].flags;
                if (cflags.deleted) continue;
                if (cflags.vivifying) {
                    ws.items[write_idx] = w;
                    write_idx += 1;
                    continue;
                }

                // 2. Inline binary-clause fast path (zero clause_lits access!).
                if ((w.tag_cref & binary_watch_bit) != 0) {
                    ws.items[write_idx] = w;
                    write_idx += 1;
                    switch (self.litVal(w.blocker)) {
                        .true_ => {},
                        .false_ => {
                            while (read_idx < ws.items.len) : (read_idx += 1) {
                                ws.items[write_idx] = ws.items[read_idx];
                                write_idx += 1;
                            }
                            ws.shrinkRetainingCapacity(write_idx);
                            self.qhead = self.trail.items.len;
                            return cref;
                        },
                        .unassigned => {
                            // `trail` has capacity <= varCount once warmed; appendAssumeCapacity-safe fallback:
                            self.enqueuePropagated(w.blocker, cref);
                        },
                    }
                    continue;
                }

                // 3. General clause (len >= 3).
                const lits = self.clauseSliceMut(cref);
                const false_lit = neg(p);
                if (lits[0] == false_lit) {
                    lits[0] = lits[1];
                    lits[1] = false_lit;
                }

                const first = lits[0];
                if (first != w.blocker and self.litVal(first) == .true_) {
                    ws.items[write_idx] = .{ .blocker = first, .tag_cref = cref };
                    write_idx += 1;
                    continue;
                }

                // Search for replacement watch in lits[2..].
                var found_replacement = false;
                var k: usize = 2;
                while (k < lits.len) : (k += 1) {
                    if (self.litVal(lits[k]) != .false_) {
                        lits[1] = lits[k];
                        lits[k] = false_lit;
                        try self.watches.items[neg(lits[1])].append(self.allocator, .{
                            .blocker = first,
                            .tag_cref = cref,
                        });
                        found_replacement = true;
                        break;
                    }
                }
                if (found_replacement) continue;

                // No replacement found: keep watch, either conflict or unit propagate `first`.
                ws.items[write_idx] = .{ .blocker = first, .tag_cref = cref };
                write_idx += 1;

                if (self.litVal(first) == .false_) {
                    while (read_idx < ws.items.len) : (read_idx += 1) {
                        ws.items[write_idx] = ws.items[read_idx];
                        write_idx += 1;
                    }
                    ws.shrinkRetainingCapacity(write_idx);
                    self.qhead = self.trail.items.len;
                    return cref;
                } else {
                    self.enqueuePropagated(first, cref);
                }
            }
            ws.shrinkRetainingCapacity(write_idx);
        }
        return null;
    }

    fn enqueuePropagated(self: *SatSolver, l: Lit, reason: ClauseRef) void {
        const v = varOf(l);
        self.trail.appendAssumeCapacity(l);
        self.assigns.items[v] = if (isNeg(l)) 2 else 1;
        self.saved_phase.items[v] = if (isNeg(l)) 0 else 1;
        self.levels.items[v] = self.currentLevel();
        self.reasons.items[v] = reason;
    }

    const AnalysisResult = struct {
        bt_level: u32,
        lbd: u16,
    };

    /// MiniSat-style `analyzeFinal` generalized to CDCL(T) theory propagations.
    /// Populates `self.unsat_core` with the minimal subset of user assumption literals
    /// (those at decision level > `scope_count`) responsible for contradicting `failing_assumption`.
    fn analyzeFinal(self: *SatSolver, failing_assumption: Lit, scope_count: usize, theory: anytype) !void {
        self.unsat_core.clearRetainingCapacity();
        const cur_level = self.currentLevel();
        if (cur_level >= scope_count) {
            try self.unsat_core.append(self.allocator, failing_assumption);
        }
        if (cur_level == 0) return;

        var to_clear: std.ArrayList(Var) = .empty;
        defer {
            for (to_clear.items) |v| self.seen.items[v] = 0;
            to_clear.deinit(self.allocator);
        }
        var exp_buf: std.ArrayList(Lit) = .empty;
        defer exp_buf.deinit(self.allocator);

        const fv = varOf(failing_assumption);
        if (self.levels.items[fv] > 0) {
            self.seen.items[fv] = 1;
            try to_clear.append(self.allocator, fv);
        }

        const stop_idx = self.trail_lim.items[0];
        var idx: usize = self.trail.items.len;
        while (idx > stop_idx) {
            idx -= 1;
            const p = self.trail.items[idx];
            const v = varOf(p);
            if (self.seen.items[v] == 0) continue;
            const r = self.reasons.items[v];
            if (r == invalid_clause) {
                // Decision literal (i.e., an assumption): include in core if it is a user assumption.
                if (self.levels.items[v] > scope_count) {
                    try self.unsat_core.append(self.allocator, p);
                }
            } else if (r == theory_reason_tag) {
                exp_buf.clearRetainingCapacity();
                try theory.explain(self, p, &exp_buf);
                for (exp_buf.items) |q| {
                    const qv = varOf(q);
                    if (qv != v and self.levels.items[qv] > 0 and self.seen.items[qv] == 0) {
                        self.seen.items[qv] = 1;
                        try to_clear.append(self.allocator, qv);
                    }
                }
            } else {
                const cl = self.clauseSlice(r);
                for (cl) |q| {
                    const qv = varOf(q);
                    if (qv != v and self.levels.items[qv] > 0 and self.seen.items[qv] == 0) {
                        self.seen.items[qv] = 1;
                        try to_clear.append(self.allocator, qv);
                    }
                }
            }
        }
    }

    fn analyzeConflict(
        self: *SatSolver,
        conflict_cref_opt: ?ClauseRef,
        theory_conflict_opt: ?[]const Lit,
        theory: anytype,
    ) !AnalysisResult {
        const cur_level = self.currentLevel();
        self.learnt_buf.clearRetainingCapacity();
        self.toclear_buf.clearRetainingCapacity();
        try self.learnt_buf.append(self.allocator, 0); // slot 0 reserved for asserting 1-UIP literal

        var path_c: u32 = 0;
        var p_opt: ?Lit = null;
        var trail_idx: usize = self.trail.items.len;

        var cur_cref = conflict_cref_opt;
        var cur_slice = theory_conflict_opt;

        while (true) {
            if (cur_cref) |cref| {
                if (self.clauses.items[cref].flags.learned) {
                    self.clauses.items[cref].flags.used = true;
                    const new_lbd = try self.computeLbd(self.clauseSlice(cref));
                    if (new_lbd < self.clauses.items[cref].lbd) {
                        self.clauses.items[cref].lbd = new_lbd;
                        if (new_lbd <= 2) self.clauses.items[cref].flags.tier = 0;
                    }
                }
            }

            const lits = if (cur_cref) |cref| self.clauseSlice(cref) else cur_slice.?;
            for (lits) |q| {
                const v = varOf(q);
                if (p_opt != null and v == varOf(p_opt.?)) continue;
                if (self.seen.items[v] != 0) continue;
                const lvl = self.levels.items[v];
                if (lvl == 0) continue;
                self.seen.items[v] = 1;
                try self.toclear_buf.append(self.allocator, v);
                self.bumpVarActivity(v);
                if (lvl >= cur_level) {
                    path_c += 1;
                } else {
                    try self.learnt_buf.append(self.allocator, q);
                }
            }

            // Walk trail backwards to next seen literal at current decision level.
            while (true) {
                trail_idx -= 1;
                const t_lit = self.trail.items[trail_idx];
                if (self.seen.items[varOf(t_lit)] != 0) {
                    p_opt = t_lit;
                    break;
                }
            }

            const p = p_opt.?;
            const pv = varOf(p);
            self.seen.items[pv] = 0;
            path_c -= 1;
            if (path_c == 0) {
                self.learnt_buf.items[0] = neg(p);
                break;
            }

            const reason = self.reasons.items[pv];
            if (reason == theory_reason_tag) {
                self.explain_buf.clearRetainingCapacity();
                try theory.explain(self, p, &self.explain_buf);
                cur_cref = null;
                cur_slice = self.explain_buf.items;
            } else {
                cur_cref = reason;
                cur_slice = null;
            }
        }

        // Recursive self-subsuming clause minimization (Sorensson & Biere).
        var abstract_levels: u64 = 0;
        for (self.learnt_buf.items[1..]) |l| {
            abstract_levels |= @as(u64, 1) << @intCast(self.levels.items[varOf(l)] & 63);
        }

        var write_idx: usize = 1;
        for (self.learnt_buf.items[1..]) |l| {
            const v = varOf(l);
            const r = self.reasons.items[v];
            if (r == invalid_clause or r == theory_reason_tag or !(try self.litRedundant(v, abstract_levels))) {
                self.learnt_buf.items[write_idx] = l;
                write_idx += 1;
            }
        }
        self.learnt_buf.shrinkRetainingCapacity(write_idx);

        // Clear all `seen` marks.
        for (self.toclear_buf.items) |v| self.seen.items[v] = 0;
        self.toclear_buf.clearRetainingCapacity();

        // Compute LBD and backtrack level (and place max-level lit at learnt[1] for 2-WL).
        const lbd = try self.computeLbd(self.learnt_buf.items);
        var bt_level: u32 = 0;
        if (self.learnt_buf.items.len > 1) {
            var max_idx: usize = 1;
            bt_level = self.levels.items[varOf(self.learnt_buf.items[1])];
            var idx: usize = 2;
            while (idx < self.learnt_buf.items.len) : (idx += 1) {
                const lvl = self.levels.items[varOf(self.learnt_buf.items[idx])];
                if (lvl > bt_level) {
                    bt_level = lvl;
                    max_idx = idx;
                }
            }
            const tmp = self.learnt_buf.items[1];
            self.learnt_buf.items[1] = self.learnt_buf.items[max_idx];
            self.learnt_buf.items[max_idx] = tmp;
        }

        return .{ .bt_level = bt_level, .lbd = lbd };
    }

    fn litRedundant(self: *SatSolver, start_v: Var, abstract_levels: u64) Allocator.Error!bool {
        self.min_stack.clearRetainingCapacity();
        try self.min_stack.append(self.allocator, start_v);
        const top = self.toclear_buf.items.len;

        while (self.min_stack.items.len > 0) {
            const v = self.min_stack.pop().?;
            const r = self.reasons.items[v];
            if (r == invalid_clause or r == theory_reason_tag) {
                for (self.toclear_buf.items[top..]) |cv| self.seen.items[cv] = 0;
                self.toclear_buf.shrinkRetainingCapacity(top);
                return false;
            }
            for (self.clauseSlice(r)) |l| {
                const lv = varOf(l);
                if (lv == v or self.seen.items[lv] != 0) continue;
                const lvl = self.levels.items[lv];
                if (lvl == 0) continue;
                const mask = @as(u64, 1) << @intCast(lvl & 63);
                if ((abstract_levels & mask) == 0 or
                    self.reasons.items[lv] == invalid_clause or
                    self.reasons.items[lv] == theory_reason_tag)
                {
                    for (self.toclear_buf.items[top..]) |cv| self.seen.items[cv] = 0;
                    self.toclear_buf.shrinkRetainingCapacity(top);
                    return false;
                }
                self.seen.items[lv] = 1;
                try self.toclear_buf.append(self.allocator, lv);
                try self.min_stack.append(self.allocator, lv);
            }
        }
        return true;
    }

    fn computeLbd(self: *SatSolver, lits: []const Lit) Allocator.Error!u16 {
        const needed = @as(usize, self.currentLevel()) + 2;
        if (self.lbd_marks.items.len < needed) {
            const old = self.lbd_marks.items.len;
            try self.lbd_marks.resize(self.allocator, needed);
            @memset(self.lbd_marks.items[old..needed], 0);
        }
        self.lbd_gen +%= 1;
        if (self.lbd_gen == 0) {
            @memset(self.lbd_marks.items, 0);
            self.lbd_gen = 1;
        }
        var count: u16 = 0;
        for (lits) |l| {
            const lvl = self.levels.items[varOf(l)];
            if (lvl == 0) continue;
            if (self.lbd_marks.items[lvl] != self.lbd_gen) {
                self.lbd_marks.items[lvl] = self.lbd_gen;
                count +|= 1;
            }
        }
        return count;
    }

    fn updateEma(self: *SatSolver, lbd: u16) void {
        const f_lbd: f64 = @floatFromInt(lbd);
        if (self.stats.conflicts == 1) {
            self.fast_ema = f_lbd;
            self.slow_ema = f_lbd;
        } else {
            self.fast_ema += (f_lbd - self.fast_ema) * (1.0 / 32.0);
            self.slow_ema += (f_lbd - self.slow_ema) * (1.0 / 1024.0);
        }
    }

    fn reduceClauseDb(self: *SatSolver, log_del: bool) Allocator.Error!void {
        // Identify locked clauses currently serving as reasons on the trail.
        var locked = try self.allocator.alloc(bool, self.clauses.items.len);
        defer self.allocator.free(locked);
        @memset(locked, false);
        for (self.trail.items) |l| {
            const r = self.reasons.items[varOf(l)];
            if (r < self.clauses.items.len) locked[r] = true;
        }

        var cands: std.ArrayList(ClauseRef) = .empty;
        defer cands.deinit(self.allocator);

        for (self.clauses.items, 0..) |*h, idx| {
            if (!h.flags.learned or h.flags.deleted or locked[idx]) continue;
            if (h.flags.tier == 0) continue; // Core clauses (LBD <= 2) are permanent!
            if (h.flags.tier == 1) {
                if (h.flags.used) {
                    h.flags.used = false;
                    continue;
                }
                h.flags.tier = 2; // Demote unused tier-2 clause to local.
            }
            try cands.append(self.allocator, @intCast(idx));
        }

        if (cands.items.len < 64) return;

        const SortCtx = struct {
            clauses: []const ClauseHeader,
            fn lessThan(ctx: @This(), a: ClauseRef, b: ClauseRef) bool {
                const ha = ctx.clauses[a];
                const hb = ctx.clauses[b];
                if (ha.lbd != hb.lbd) return ha.lbd > hb.lbd; // worst LBD first
                return ha.len > hb.len;
            }
        };
        std.mem.sort(ClauseRef, cands.items, SortCtx{ .clauses = self.clauses.items }, SortCtx.lessThan);

        const to_delete = cands.items.len / 2;
        for (cands.items[0..to_delete]) |cref| {
            self.clauses.items[cref].flags.deleted = true;
            self.stats.deleted_clauses += 1;
            if (log_del) try self.logRupDelete(self.clauseSlice(cref));
        }
    }

    pub fn backtrack(self: *SatSolver, target_level: u32) void {
        var noop: NoOpTheory = .{};
        self.backtrackWithTheory(target_level, &noop);
    }

    fn backtrackWithTheory(self: *SatSolver, target_level: u32, theory: anytype) void {
        if (self.currentLevel() <= target_level) return;
        const limit = self.trail_lim.items[target_level];
        while (self.trail.items.len > limit) {
            const l = self.trail.pop().?;
            const v = varOf(l);
            self.assigns.items[v] = 0;
            self.reasons.items[v] = invalid_clause;
            self.levels.items[v] = 0;
            if (self.heap_pos.items[v] == std.math.maxInt(u32)) {
                self.heapInsertAssumeCap(v);
            }
        }
        self.trail_lim.shrinkRetainingCapacity(target_level);
        if (self.qhead > self.trail.items.len) self.qhead = self.trail.items.len;
        if (self.theory_qhead > self.trail.items.len) self.theory_qhead = self.trail.items.len;
        theory.backtrack(target_level);
    }

    pub fn logRupAdd(self: *SatSolver, lits: []const Lit) Allocator.Error!void {
        if (self.shared_rup_log) |slog| {
            try slog.appendAdd(lits);
            return;
        }
        if (self.proof_step_sink) |sink| {
            const copy = try self.allocator.dupe(u32, lits);
            errdefer self.allocator.free(copy);
            try sink.append(self.allocator, .{ .rup_add = copy });
            return;
        }
        if (!self.enable_proof_log) return;
        const copy = try self.allocator.dupe(u32, lits);
        errdefer self.allocator.free(copy);
        try self.rup_steps.append(self.allocator, .{ .add = copy });
    }

    pub fn logRupDelete(self: *SatSolver, lits: []const Lit) Allocator.Error!void {
        if (self.shared_rup_log != null) {
            // Monotonic parallel RUP log: omit global deletions so sibling threads' antecedents remain live.
            return;
        }
        if (self.proof_step_sink) |sink| {
            const copy = try self.allocator.dupe(u32, lits);
            errdefer self.allocator.free(copy);
            try sink.append(self.allocator, .{ .rup_del = copy });
            return;
        }
        if (!self.enable_proof_log) return;
        const copy = try self.allocator.dupe(u32, lits);
        errdefer self.allocator.free(copy);
        try self.rup_steps.append(self.allocator, .{ .delete = copy });
    }

    pub fn deleteClauseRef(self: *SatSolver, cref: ClauseRef) Allocator.Error!void {
        if (self.clauses.items[cref].flags.deleted) return;
        self.clauses.items[cref].flags.deleted = true;
        self.stats.deleted_clauses += 1;
        try self.logRupDelete(self.clauseSlice(cref));
    }

    pub fn compactWatches(self: *SatSolver) void {
        for (self.watches.items) |*ws| {
            var w: usize = 0;
            for (ws.items) |entry| {
                const cref = entry.tag_cref & cref_mask;
                if (!self.clauses.items[cref].flags.deleted) {
                    ws.items[w] = entry;
                    w += 1;
                }
            }
            ws.shrinkRetainingCapacity(w);
        }
    }

    pub fn pushBveEntry(self: *SatSolver, v: Var, pos_crefs: []const ClauseRef, neg_crefs: []const ClauseRef) Allocator.Error!void {
        const pos_cls = try self.allocator.alloc([]Lit, pos_crefs.len);
        var p_built: usize = 0;
        errdefer {
            for (pos_cls[0..p_built]) |c| self.allocator.free(c);
            self.allocator.free(pos_cls);
        }
        for (pos_crefs, 0..) |cr, i| {
            pos_cls[i] = try self.allocator.dupe(Lit, self.clauseSlice(cr));
            p_built = i + 1;
        }

        const neg_cls = try self.allocator.alloc([]Lit, neg_crefs.len);
        var n_built: usize = 0;
        errdefer {
            for (neg_cls[0..n_built]) |c| self.allocator.free(c);
            self.allocator.free(neg_cls);
        }
        for (neg_crefs, 0..) |cr, i| {
            neg_cls[i] = try self.allocator.dupe(Lit, self.clauseSlice(cr));
            n_built = i + 1;
        }

        try self.bve_stack.append(self.allocator, .{ .v = v, .pos_clauses = pos_cls, .neg_clauses = neg_cls });
    }

    /// Reconstructs exact satisfying assignments for all BVE-eliminated variables in reverse stack order.
    pub fn reconstructModel(self: *SatSolver) void {
        var i: usize = self.bve_stack.items.len;
        while (i > 0) {
            i -= 1;
            const entry = self.bve_stack.items[i];
            // Default `v = false` (satisfies all negative clauses `~v | N_j`).
            self.assigns.items[entry.v] = 2;
            self.saved_phase.items[entry.v] = 0;
            for (entry.pos_clauses) |cl| {
                var sat_cl = false;
                for (cl) |l| {
                    if (self.litVal(l) == .true_) {
                        sat_cl = true;
                        break;
                    }
                }
                if (!sat_cl) {
                    // By BVE soundness (`P_i | N_j` all satisfied), all `N_j` are TRUE -> `v = true` satisfies ALL clauses!
                    self.assigns.items[entry.v] = 1;
                    self.saved_phase.items[entry.v] = 1;
                    break;
                }
            }
        }
    }

    /// Reactivates eliminated variables in reverse order if incremental `push`/`addClause`/`assumptions` touches them.
    pub fn reactivateAllEliminated(self: *SatSolver) Allocator.Error!void {
        self.backtrack(0);
        var tmp: std.ArrayList(Lit) = .empty;
        defer tmp.deinit(self.allocator);
        while (self.bve_stack.pop()) |entry| {
            defer entry.deinit(self.allocator);
            self.eliminated.items[entry.v] = 0;
            self.assigns.items[entry.v] = 0;
            try self.heapInsert(entry.v);
            for ([_][][]Lit{ entry.pos_clauses, entry.neg_clauses }) |group| {
                for (group) |cl| {
                    if (self.unsat_at_root) continue;
                    tmp.clearRetainingCapacity();
                    var sat_cl = false;
                    for (cl) |l| switch (self.litVal(l)) {
                        .true_ => {
                            sat_cl = true;
                            break;
                        },
                        .false_ => {},
                        .unassigned => try tmp.append(self.allocator, l),
                    };
                    if (sat_cl) continue;
                    if (tmp.items.len == 0) {
                        self.unsat_at_root = true;
                    } else if (tmp.items.len == 1) {
                        try self.enqueue(tmp.items[0], invalid_clause);
                        if ((try self.propagate()) != null) self.unsat_at_root = true;
                    } else {
                        _ = try self.attachClause(tmp.items, false, 0);
                    }
                }
            }
        }
    }

    fn rephase(self: *SatSolver) void {
        const mode = self.rephase_count & 3;
        self.rephase_count +%= 1;
        self.stats.rephases += 1;
        self.max_trail_len = 0;
        for (0..self.saved_phase.items.len) |v| {
            self.saved_phase.items[v] = switch (mode) {
                0 => self.best_phase.items[v], // CaDiCaL target/best phase first!
                1 => 1, // positive phase
                2 => if (self.watches.items[negLit(@intCast(v))].items.len >=
                    self.watches.items[posLit(@intCast(v))].items.len) @as(u8, 1) else @as(u8, 0),
                else => 1 - self.saved_phase.items[v], // inverted phase
            };
        }
    }

    // --- EVSIDS Activity Binary Max-Heap ---

    fn bumpVarActivity(self: *SatSolver, v: Var) void {
        self.activity.items[v] += self.var_inc;
        if (self.activity.items[v] > 1e100) {
            for (self.activity.items) |*a| a.* *= 1e-100;
            self.var_inc *= 1e-100;
        }
        if (self.heap_pos.items[v] != std.math.maxInt(u32)) {
            self.heapSiftUp(self.heap_pos.items[v]);
        }
    }

    fn isLevel0ImmediateRup(self: *SatSolver, lits: []const Lit) Error!bool {
        if (self.currentLevel() != 0 or self.unsat_at_root) return false;
        for (lits) |l| {
            const v = varOf(l);
            if (v >= self.assigns.items.len or self.eliminated.items[v] != 0) return false;
            if (self.litVal(l) == .true_) return false;
        }
        try self.trail_lim.append(self.allocator, @intCast(self.trail.items.len));
        for (lits) |l| {
            const nl = neg(l);
            switch (self.litVal(nl)) {
                .true_ => {},
                .false_ => {
                    self.backtrack(0);
                    return true;
                },
                .unassigned => try self.enqueue(nl, invalid_clause),
            }
        }
        const confl = try self.propagate();
        self.backtrack(0);
        return confl != null;
    }

    fn importSharedClauses(self: *SatSolver) Error!bool {
        const bus = self.shared_bus orelse return true;
        var batch: std.ArrayList(SharedClauseBus.Entry) = .empty;
        defer batch.deinit(self.allocator);
        try bus.snapshotFrom(&self.bus_cursor, &batch, self.allocator);
        const saved_lock = self.lock_orig_clauses;
        self.lock_orig_clauses = true;
        defer self.lock_orig_clauses = saved_lock;
        for (batch.items) |entry| {
            if (entry.sender == self.worker_id) continue;
            const lits = entry.lits[0..entry.len];
            var ok_lits = true;
            for (lits) |l| if (varOf(l) >= self.assigns.items.len) {
                ok_lits = false;
                break;
            };
            if (!ok_lits) continue;
            if (self.enable_proof_log and self.shared_rup_log == null) {
                if (!(try self.isLevel0ImmediateRup(lits))) continue;
                try self.logRupAdd(lits);
            }
            try self.addClause(lits);
            if (self.unsat_at_root) return false;
        }
        return true;
    }

    fn decayVarActivity(self: *SatSolver) void {
        self.var_inc *= (1.0 / self.config.var_decay);
    }

    fn heapInsert(self: *SatSolver, v: Var) Allocator.Error!void {
        if (self.heap_pos.items[v] != std.math.maxInt(u32)) return;
        const pos: u32 = @intCast(self.order_heap.items.len);
        try self.order_heap.append(self.allocator, v);
        self.heap_pos.items[v] = pos;
        self.heapSiftUp(pos);
    }

    fn heapInsertAssumeCap(self: *SatSolver, v: Var) void {
        if (self.heap_pos.items[v] != std.math.maxInt(u32)) return;
        const pos: u32 = @intCast(self.order_heap.items.len);
        self.order_heap.appendAssumeCapacity(v);
        self.heap_pos.items[v] = pos;
        self.heapSiftUp(pos);
    }

    fn heapPop(self: *SatSolver) ?Var {
        if (self.order_heap.items.len == 0) return null;
        const top = self.order_heap.items[0];
        const last = self.order_heap.pop().?;
        self.heap_pos.items[top] = std.math.maxInt(u32);
        if (self.order_heap.items.len > 0) {
            self.order_heap.items[0] = last;
            self.heap_pos.items[last] = 0;
            self.heapSiftDown(0);
        }
        return top;
    }

    fn heapSiftUp(self: *SatSolver, start_pos: u32) void {
        var pos = start_pos;
        const v = self.order_heap.items[pos];
        const act = self.activity.items[v];
        while (pos > 0) {
            const parent = (pos - 1) >> 1;
            const pv = self.order_heap.items[parent];
            if (act <= self.activity.items[pv]) break;
            self.order_heap.items[pos] = pv;
            self.heap_pos.items[pv] = pos;
            pos = parent;
        }
        self.order_heap.items[pos] = v;
        self.heap_pos.items[v] = pos;
    }

    fn heapSiftDown(self: *SatSolver, start_pos: u32) void {
        var pos = start_pos;
        const n: u32 = @intCast(self.order_heap.items.len);
        const v = self.order_heap.items[pos];
        const act = self.activity.items[v];
        while (true) {
            const left = (pos << 1) + 1;
            if (left >= n) break;
            var best = left;
            const right = left + 1;
            if (right < n and self.activity.items[self.order_heap.items[right]] > self.activity.items[self.order_heap.items[left]]) {
                best = right;
            }
            const bv = self.order_heap.items[best];
            if (act >= self.activity.items[bv]) break;
            self.order_heap.items[pos] = bv;
            self.heap_pos.items[bv] = pos;
            pos = best;
        }
        self.order_heap.items[pos] = v;
        self.heap_pos.items[v] = pos;
    }

    fn pickBranchVar(self: *SatSolver) ?Var {
        while (self.heapPop()) |v| {
            if (self.assigns.items[v] == 0 and self.eliminated.items[v] == 0) return v;
        }
        return null;
    }
};

fn luby(i_in: u32) u32 {
    var size: u32 = 1;
    var seq: u32 = 0;
    while (size < i_in + 1) {
        seq += 1;
        size = 2 * size + 1;
    }
    var i = i_in;
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq -= 1;
        if (i >= size) i -= size;
    }
    return @as(u32, 1) << @intCast(seq);
}
