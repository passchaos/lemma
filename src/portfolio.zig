const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const proof_io = @import("proof_io.zig");

pub const Var = sat.Var;
pub const Lit = sat.Lit;
pub const SolveResult = sat.SolveResult;

/// Flat owned CNF formula suitable for cloning across parallel solver workers.
pub const CnfFormula = struct {
    allocator: Allocator,
    num_vars: u32 = 0,
    lits: std.ArrayList(Lit) = .empty,
    offsets: std.ArrayList(u32) = .empty,
    lengths: std.ArrayList(u32) = .empty,

    pub fn init(allocator: Allocator) CnfFormula {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *CnfFormula) void {
        self.lits.deinit(self.allocator);
        self.offsets.deinit(self.allocator);
        self.lengths.deinit(self.allocator);
    }

    pub fn clauseCount(self: *const CnfFormula) usize {
        return self.lengths.items.len;
    }

    pub fn clauseSlice(self: *const CnfFormula, idx: usize) []const Lit {
        return self.lits.items[self.offsets.items[idx]..][0..self.lengths.items[idx]];
    }

    pub fn addClause(self: *CnfFormula, clause: []const Lit) Allocator.Error!void {
        const off: u32 = @intCast(self.lits.items.len);
        const old_off_len = self.offsets.items.len;
        const old_len_len = self.lengths.items.len;
        errdefer {
            self.lits.shrinkRetainingCapacity(off);
            self.offsets.shrinkRetainingCapacity(old_off_len);
            self.lengths.shrinkRetainingCapacity(old_len_len);
        }
        try self.lits.appendSlice(self.allocator, clause);
        try self.offsets.append(self.allocator, off);
        try self.lengths.append(self.allocator, @intCast(clause.len));
        for (clause) |l| {
            const v = sat.varOf(l);
            if (v + 1 > self.num_vars) self.num_vars = v + 1;
        }
    }

    /// Loads all clauses into a fresh `SatSolver`.
    pub fn loadInto(self: *const CnfFormula, solver: *sat.SatSolver) sat.Error!void {
        if (self.num_vars > 0) try solver.ensureVar(self.num_vars - 1);
        for (0..self.clauseCount()) |idx| {
            try solver.addClause(self.clauseSlice(idx));
        }
    }
};

pub const PortfolioResult = struct {
    allocator: Allocator,
    result: SolveResult,
    winner_thread: u32,
    /// Satisfying assignment indexed by `Var` when `result == .sat`, else empty.
    model: []bool,
    total_conflicts: u64,
    shared_clauses: usize,
    /// Populated when `solveWithProof` proves `.unsat`: complete RUP `OwnedProofBundle`
    /// verified by `<700L` `ProofChecker` (`LMPRF005` / `LEMMA-PROOF-V5` / `Alethe`).
    proof_bundle: ?proof_io.OwnedProofBundle = null,

    pub fn deinit(self: *PortfolioResult) void {
        if (self.model.len > 0) self.allocator.free(self.model);
        if (self.proof_bundle) |*pb| pb.deinit();
    }
};

/// Diverse CDCL search profiles run concurrently across portfolio threads.
pub fn portfolioProfile(worker_idx: u32) sat.SatConfig {
    return switch (worker_idx % 4) {
        0 => .{
            .var_decay = 0.95,
            .ema_restart_factor = 0.80,
            .luby_base = 100,
            .initial_phase = .negative,
            .reduce_init = 2000,
        },
        1 => .{
            .var_decay = 0.92,
            .ema_restart_factor = 0.0, // Pure Luby restarts
            .luby_base = 64,
            .initial_phase = .positive,
            .reduce_init = 1500,
        },
        2 => .{
            .var_decay = 0.98,
            .ema_restart_factor = 0.90, // Deeper search before restart
            .luby_base = 250,
            .initial_phase = .alternating,
            .reduce_init = 3000,
        },
        else => .{
            .var_decay = 0.85,
            .ema_restart_factor = 0.75, // Rapid restarts + random polarity
            .luby_base = 50,
            .initial_phase = .random,
            .random_seed = 0x5eed_1234 ^ (@as(u64, worker_idx) *% 0x9e3779b97f4a7c15),
            .reduce_init = 1200,
        },
    };
}

/// Multi-Threaded Parallel Portfolio CDCL Solver (`std.Thread`, zero external deps).
/// Launches `num_threads` diverse CDCL workers with lock-light unit/glue (`LBD <= 2`)
/// learned-clause exchange, RUP-guarded parallel proof logging, and atomic winner cancellation.
pub const PortfolioSolver = struct {
    const SharedState = struct {
        formula: *const CnfFormula,
        bus: sat.SharedClauseBus,
        cancel: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
        winner_claimed: std.atomic.Value(u32) = std.atomic.Value(u32).init(std.math.maxInt(u32)),
        result: SolveResult = .unknown,
        winning_model: []bool = &.{},
        winning_proof: ?proof_io.OwnedProofBundle = null,
        total_conflicts: std.atomic.Value(u64) = std.atomic.Value(u64).init(0),
        had_oom: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
        emit_proof: bool = false,
        allocator: Allocator,
        alloc_lock: std.atomic.Mutex = .unlocked,

        fn lockAlloc(self: *SharedState) void {
            while (!self.alloc_lock.tryLock()) std.atomic.spinLoopHint();
        }

        fn unlockAlloc(self: *SharedState) void {
            self.alloc_lock.unlock();
        }
    };

    pub fn solve(allocator: Allocator, formula: *const CnfFormula, num_threads_in: usize) (Allocator.Error || sat.Error || std.Thread.SpawnError)!PortfolioResult {
        return solveInternal(allocator, formula, num_threads_in, false);
    }

    /// Runs `num_threads` diverse parallel CDCL workers (with CaDiCaL inprocessing + RUP-guarded
    /// unit/glue clause exchange and zero-contention per-worker RUP logging), returning an
    /// `OwnedProofBundle` from the winning thread verified by `<700L` `ProofChecker`.
    pub fn solveWithProof(allocator: Allocator, formula: *const CnfFormula, num_threads_in: usize) (Allocator.Error || sat.Error || std.Thread.SpawnError)!PortfolioResult {
        return solveInternal(allocator, formula, num_threads_in, true);
    }

    fn exportWorkerProofBundle(allocator: Allocator, solver: *const sat.SatSolver) Allocator.Error!proof_io.OwnedProofBundle {
        return solver.buildProofBundle(allocator);
    }

    fn solveInternal(
        allocator: Allocator,
        formula: *const CnfFormula,
        num_threads_in: usize,
        emit_proof: bool,
    ) (Allocator.Error || sat.Error || std.Thread.SpawnError)!PortfolioResult {
        const n_threads: usize = @max(1, @min(num_threads_in, 16));

        // Fast single-thread path (also avoids thread-spawn overhead when `num_threads == 1`).
        if (n_threads == 1) {
            var s = sat.SatSolver.initWithConfig(allocator, portfolioProfile(0));
            defer s.deinit();
            s.enable_proof_log = emit_proof;
            try formula.loadInto(&s);
            const res = try s.solve();
            var model: []bool = &.{};
            errdefer if (model.len > 0) allocator.free(model);
            if (res == .sat and formula.num_vars > 0) {
                model = try allocator.alloc(bool, formula.num_vars);
                for (0..formula.num_vars) |v| model[v] = s.modelValue(@intCast(v));
            }
            const pbundle: ?proof_io.OwnedProofBundle = if (emit_proof and res == .unsat)
                try exportWorkerProofBundle(allocator, &s)
            else
                null;
            return .{
                .allocator = allocator,
                .result = res,
                .winner_thread = 0,
                .model = model,
                .total_conflicts = s.stats.conflicts,
                .shared_clauses = 0,
                .proof_bundle = pbundle,
            };
        }

        const smp_alloc = std.heap.smp_allocator;
        var shared: SharedState = .{
            .formula = formula,
            .bus = sat.SharedClauseBus.init(smp_alloc),
            .emit_proof = emit_proof,
            .allocator = allocator,
        };
        defer shared.bus.deinit();
        errdefer {
            if (shared.winning_model.len > 0) allocator.free(shared.winning_model);
            if (shared.winning_proof) |*wp| wp.deinit();
        }

        const threads = try allocator.alloc(std.Thread, n_threads);
        defer allocator.free(threads);

        var spawned: usize = 0;
        errdefer {
            shared.cancel.store(true, .release);
            for (threads[0..spawned]) |th| th.join();
        }

        for (0..n_threads) |tid| {
            shared.lockAlloc();
            const th_res = std.Thread.spawn(.{}, workerMain, .{ &shared, @as(u32, @intCast(tid)) });
            shared.unlockAlloc();
            threads[tid] = try th_res;
            spawned = tid + 1;
        }
        for (threads[0..spawned]) |th| th.join();
        spawned = 0;

        if (shared.had_oom.load(.acquire) and (emit_proof or shared.winner_claimed.load(.acquire) == std.math.maxInt(u32) or
            (shared.result == .sat and formula.num_vars > 0 and shared.winning_model.len == 0)))
        {
            if (shared.winning_model.len > 0) {
                allocator.free(shared.winning_model);
                shared.winning_model = &.{};
            }
            if (shared.winning_proof) |*wp| {
                wp.deinit();
                shared.winning_proof = null;
            }
            return error.OutOfMemory;
        }

        return .{
            .allocator = allocator,
            .result = shared.result,
            .winner_thread = shared.winner_claimed.load(.acquire),
            .model = shared.winning_model,
            .total_conflicts = shared.total_conflicts.load(.acquire),
            .shared_clauses = shared.bus.count(),
            .proof_bundle = shared.winning_proof,
        };
    }

    fn workerMain(shared: *SharedState, worker_id: u32) void {
        var solver = sat.SatSolver.initWithConfig(std.heap.smp_allocator, portfolioProfile(worker_id));
        defer solver.deinit();
        solver.cancel_flag = &shared.cancel;
        solver.shared_bus = &shared.bus;
        solver.worker_id = worker_id;
        solver.enable_proof_log = shared.emit_proof;

        shared.formula.loadInto(&solver) catch {
            shared.had_oom.store(true, .release);
            shared.cancel.store(true, .release);
            return;
        };

        const res = solver.solve() catch {
            shared.had_oom.store(true, .release);
            shared.cancel.store(true, .release);
            return;
        };
        _ = shared.total_conflicts.fetchAdd(solver.stats.conflicts, .monotonic);

        if (res == .sat or res == .unsat) {
            if (shared.winner_claimed.cmpxchgStrong(std.math.maxInt(u32), worker_id, .acq_rel, .acquire) == null) {
                if (res == .sat and shared.formula.num_vars > 0) {
                    shared.lockAlloc();
                    defer shared.unlockAlloc();
                    if (shared.allocator.alloc(bool, shared.formula.num_vars)) |mbuf| {
                        for (0..shared.formula.num_vars) |v| mbuf[v] = solver.modelValue(@intCast(v));
                        shared.winning_model = mbuf;
                    } else |_| {
                        shared.had_oom.store(true, .release);
                    }
                } else if (res == .unsat and shared.emit_proof) {
                    shared.lockAlloc();
                    defer shared.unlockAlloc();
                    if (exportWorkerProofBundle(shared.allocator, &solver)) |pb| {
                        shared.winning_proof = pb;
                    } else |_| {
                        shared.had_oom.store(true, .release);
                    }
                }
                shared.result = res;
                shared.cancel.store(true, .release);
            }
        }
    }
};

/// Multi-Threaded Cube-and-Conquer CDCL Solver (`std.Thread`).
/// Splits the search space along the `split_depth` highest-occurrence variables into
/// `2^split_depth` disjoint cubes and dynamically distributes them across worker threads,
/// each reusing incremental learned clauses across cubes!
pub const CubeAndConquerSolver = struct {
    const SharedState = struct {
        formula: *const CnfFormula,
        split_vars: []const Var,
        num_cubes: usize,
        next_cube: std.atomic.Value(usize) = std.atomic.Value(usize).init(0),
        cancel: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
        sat_claimed: std.atomic.Value(u32) = std.atomic.Value(u32).init(std.math.maxInt(u32)),
        unsat_cubes: std.atomic.Value(usize) = std.atomic.Value(usize).init(0),
        total_conflicts: std.atomic.Value(u64) = std.atomic.Value(u64).init(0),
        had_oom: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
        winning_model: []bool = &.{},
        allocator: Allocator,
        alloc_lock: std.atomic.Mutex = .unlocked,

        fn lockAlloc(self: *SharedState) void {
            while (!self.alloc_lock.tryLock()) std.atomic.spinLoopHint();
        }

        fn unlockAlloc(self: *SharedState) void {
            self.alloc_lock.unlock();
        }
    };

    pub fn solve(
        allocator: Allocator,
        formula: *const CnfFormula,
        split_depth_in: u3,
        num_threads_in: usize,
    ) (Allocator.Error || sat.Error || std.Thread.SpawnError)!PortfolioResult {
        const n_threads: usize = @max(1, @min(num_threads_in, 16));
        const depth: usize = @min(@as(usize, split_depth_in), @min(@as(usize, 6), @as(usize, formula.num_vars)));

        if (depth == 0 or n_threads == 1) {
            return PortfolioSolver.solve(allocator, formula, 1);
        }

        // Select top `depth` highest-occurrence variables for balanced cube splitting.
        const occ = try allocator.alloc(u32, formula.num_vars);
        defer allocator.free(occ);
        @memset(occ, 0);
        for (formula.lits.items) |l| occ[sat.varOf(l)] +|= 1;

        const split_vars = try allocator.alloc(Var, depth);
        defer allocator.free(split_vars);
        const picked = try allocator.alloc(bool, formula.num_vars);
        defer allocator.free(picked);
        @memset(picked, false);

        for (0..depth) |k| {
            var best_v: Var = 0;
            var best_occ: u32 = 0;
            var found = false;
            for (0..formula.num_vars) |v| {
                if (picked[v]) continue;
                if (!found or occ[v] > best_occ) {
                    best_v = @intCast(v);
                    best_occ = occ[v];
                    found = true;
                }
            }
            picked[best_v] = true;
            split_vars[k] = best_v;
        }

        const num_cubes: usize = @as(usize, 1) << @intCast(depth);
        var shared: SharedState = .{
            .formula = formula,
            .split_vars = split_vars,
            .num_cubes = num_cubes,
            .allocator = allocator,
        };
        errdefer if (shared.winning_model.len > 0) allocator.free(shared.winning_model);

        const threads = try allocator.alloc(std.Thread, n_threads);
        defer allocator.free(threads);

        var spawned: usize = 0;
        errdefer {
            shared.cancel.store(true, .release);
            for (threads[0..spawned]) |th| th.join();
        }
        for (0..n_threads) |tid| {
            shared.lockAlloc();
            const th_res = std.Thread.spawn(.{}, cncWorker, .{ &shared, @as(u32, @intCast(tid)) });
            shared.unlockAlloc();
            threads[tid] = try th_res;
            spawned = tid + 1;
        }
        for (threads[0..spawned]) |th| th.join();
        spawned = 0;

        if (shared.sat_claimed.load(.acquire) != std.math.maxInt(u32)) {
            if (formula.num_vars > 0 and shared.winning_model.len == 0 and shared.had_oom.load(.acquire)) {
                return error.OutOfMemory;
            }
            return .{
                .allocator = allocator,
                .result = .sat,
                .winner_thread = shared.sat_claimed.load(.acquire),
                .model = shared.winning_model,
                .total_conflicts = shared.total_conflicts.load(.acquire),
                .shared_clauses = 0,
            };
        }
        if (shared.had_oom.load(.acquire)) return error.OutOfMemory;

        const final_res: SolveResult = if (shared.unsat_cubes.load(.acquire) == num_cubes) .unsat else .unknown;
        return .{
            .allocator = allocator,
            .result = final_res,
            .winner_thread = 0,
            .model = &.{},
            .total_conflicts = shared.total_conflicts.load(.acquire),
            .shared_clauses = 0,
        };
    }

    fn cncWorker(shared: *SharedState, worker_id: u32) void {
        var solver = sat.SatSolver.initWithConfig(std.heap.smp_allocator, portfolioProfile(worker_id));
        defer solver.deinit();
        solver.cancel_flag = &shared.cancel;
        solver.worker_id = worker_id;

        shared.formula.loadInto(&solver) catch {
            shared.had_oom.store(true, .release);
            return;
        };

        var cube_lits: [6]Lit = undefined;
        const depth = shared.split_vars.len;

        while (!shared.cancel.load(.acquire)) {
            const cube_idx = shared.next_cube.fetchAdd(1, .monotonic);
            if (cube_idx >= shared.num_cubes) break;

            for (0..depth) |bit| {
                const is_pos = ((cube_idx >> @intCast(bit)) & 1) != 0;
                cube_lits[bit] = if (is_pos) sat.posLit(shared.split_vars[bit]) else sat.negLit(shared.split_vars[bit]);
            }

            const res = solver.solveWithAssumptions(cube_lits[0..depth]) catch {
                shared.had_oom.store(true, .release);
                return;
            };

            if (res == .sat) {
                if (shared.sat_claimed.cmpxchgStrong(std.math.maxInt(u32), worker_id, .acq_rel, .acquire) == null) {
                    if (shared.formula.num_vars > 0) {
                        shared.lockAlloc();
                        defer shared.unlockAlloc();
                        if (shared.allocator.alloc(bool, shared.formula.num_vars)) |mbuf| {
                            for (0..shared.formula.num_vars) |v| mbuf[v] = solver.modelValue(@intCast(v));
                            shared.winning_model = mbuf;
                        } else |_| {
                            shared.had_oom.store(true, .release);
                        }
                    }
                    shared.cancel.store(true, .release);
                }
                break;
            } else if (res == .unsat) {
                _ = shared.unsat_cubes.fetchAdd(1, .release);
            }
        }
        _ = shared.total_conflicts.fetchAdd(solver.stats.conflicts, .monotonic);
    }
};
