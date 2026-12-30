//! Zero-overhead Incremental C99 ABI (`liblemma.a` / `liblemma.so`, `v1.6.0`) for embedding `lemma`
//! into C, C++, Python (`ctypes`/`cffi`), Rust, MLIR, and LLVM compiler passes with zero external dependencies.

const std = @import("std");
const Allocator = std.mem.Allocator;
const smtlib = @import("smtlib.zig");
const smt_mod = @import("smt.zig");
const proof_io = @import("proof_io.zig");
const cli_runner = @import("cli_runner.zig");
const chc_mod = @import("chc.zig");

pub const LEMMA_OK: c_int = 0;
pub const LEMMA_SAT: c_int = 10;
pub const LEMMA_UNSAT: c_int = 20;
pub const LEMMA_UNKNOWN: c_int = 30;

pub const LEMMA_ERR_NULL_ARG: c_int = -1;
pub const LEMMA_ERR_OOM: c_int = -2;
pub const LEMMA_ERR_PARSE: c_int = -3;
pub const LEMMA_ERR_PROOF_INVALID: c_int = -4;
pub const LEMMA_ERR_NO_MODEL: c_int = -5;
pub const LEMMA_ERR_SCOPE: c_int = -6;

pub const LEMMA_PROOF_LMPRF: u32 = 0;
pub const LEMMA_PROOF_TEXT: u32 = 1;
pub const LEMMA_PROOF_ALETHE: u32 = 2;

pub const version_cstr: [:0]const u8 = "1.6.0";

const empty_cstr: [:0]const u8 = "";

const BufWriter = struct {
    allocator: Allocator,
    list: *std.ArrayList(u8),

    pub fn print(self: *BufWriter, comptime fmt: []const u8, args: anytype) Allocator.Error!void {
        var tmp: [256]u8 = undefined;
        const s = std.fmt.bufPrint(&tmp, fmt, args) catch {
            const dyn = try std.fmt.allocPrint(self.allocator, fmt, args);
            defer self.allocator.free(dyn);
            try self.list.appendSlice(self.allocator, dyn);
            return;
        };
        try self.list.appendSlice(self.allocator, s);
    }

    pub fn writeAll(self: *BufWriter, bytes: []const u8) Allocator.Error!void {
        try self.list.appendSlice(self.allocator, bytes);
    }
};

pub const LemmaContext = struct {
    allocator: Allocator,
    enable_proofs: bool,
    runner: smtlib.SmtLibRunner,
    output_buf: std.ArrayList(u8) = .empty,
    error_buf: std.ArrayList(u8) = .empty,
    proof_buf: std.ArrayList(u8) = .empty,
    status: c_int = LEMMA_OK,

    fn setError(self: *LemmaContext, code: c_int, msg: []const u8) void {
        self.status = code;
        self.error_buf.clearRetainingCapacity();
        self.error_buf.appendSlice(self.allocator, msg) catch {
            self.error_buf.clearRetainingCapacity();
            return;
        };
        self.error_buf.append(self.allocator, 0) catch {
            self.error_buf.clearRetainingCapacity();
        };
    }

    fn clearError(self: *LemmaContext) void {
        self.error_buf.clearRetainingCapacity();
    }

    fn mapRunnerError(err: smtlib.SmtLibError) c_int {
        return switch (err) {
            error.OutOfMemory => LEMMA_ERR_OOM,
            error.NoModelAvailable => LEMMA_ERR_NO_MODEL,
            error.ScopeUnderflow => LEMMA_ERR_SCOPE,
            else => LEMMA_ERR_PARSE,
        };
    }
};

/// Internal allocator-parameterized constructor (enables exhaustive `checkAllAllocationFailures` OOM testing!).
pub fn newWithAllocator(allocator: Allocator, enable_proofs: bool) ?*LemmaContext {
    const ctx = allocator.create(LemmaContext) catch return null;
    const runner = (if (enable_proofs)
        smtlib.SmtLibRunner.initWithProofLog(allocator)
    else
        smtlib.SmtLibRunner.init(allocator)) catch {
        allocator.destroy(ctx);
        return null;
    };
    ctx.* = .{
        .allocator = allocator,
        .enable_proofs = enable_proofs,
        .runner = runner,
    };
    return ctx;
}

/// Internal allocator-parameterized `< 700`-line `ProofChecker` entrypoint for exhaustive OOM testing.
pub fn checkProofWithAllocator(allocator: Allocator, bytes_ptr: ?[*]const u8, len: usize) c_int {
    const ptr = bytes_ptr orelse return LEMMA_ERR_NULL_ARG;
    if (len == 0) return 0;
    const ok = cli_runner.checkProofBytes(allocator, ptr[0..len]) catch |err| switch (err) {
        error.OutOfMemory => return LEMMA_ERR_OOM,
        else => return 0,
    };
    return if (ok) 1 else 0;
}

pub export fn lemma_version() [*:0]const u8 {
    return version_cstr.ptr;
}

pub export fn lemma_new() ?*LemmaContext {
    return newWithAllocator(std.heap.smp_allocator, true);
}

pub export fn lemma_new_with_proofs(enable_proofs: c_int) ?*LemmaContext {
    return newWithAllocator(std.heap.smp_allocator, enable_proofs != 0);
}

pub export fn lemma_free(ctx_opt: ?*LemmaContext) void {
    const ctx = ctx_opt orelse return;
    const alloc = ctx.allocator;
    ctx.output_buf.deinit(alloc);
    ctx.error_buf.deinit(alloc);
    ctx.proof_buf.deinit(alloc);
    ctx.runner.deinit();
    alloc.destroy(ctx);
}

pub export fn lemma_reset(ctx_opt: ?*LemmaContext) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const threads = ctx.runner.portfolio_threads;
    const new_runner = (if (ctx.enable_proofs)
        smtlib.SmtLibRunner.initWithProofLog(ctx.allocator)
    else
        smtlib.SmtLibRunner.init(ctx.allocator)) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return LEMMA_ERR_OOM;
    };
    ctx.runner.deinit();
    ctx.runner = new_runner;
    ctx.runner.portfolio_threads = threads;
    ctx.output_buf.clearRetainingCapacity();
    ctx.error_buf.clearRetainingCapacity();
    ctx.proof_buf.clearRetainingCapacity();
    ctx.status = LEMMA_OK;
    return LEMMA_OK;
}

pub export fn lemma_set_threads(ctx_opt: ?*LemmaContext, threads: u32) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    ctx.runner.portfolio_threads = if (threads == 0) 1 else threads;
    return LEMMA_OK;
}

pub export fn lemma_set_bv_word_prop(ctx_opt: ?*LemmaContext, enable: c_int) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    ctx.runner.opt_bv_word_prop = enable != 0;
    ctx.runner.opt_bv_word_prop_explicit = true;
    return LEMMA_OK;
}

pub export fn lemma_bv_query_bounds64(
    ctx_opt: ?*LemmaContext,
    expr_cstr: ?[*:0]const u8,
    out_umin: ?*u64,
    out_umax: ?*u64,
    out_known_zero: ?*u64,
    out_known_one: ?*u64,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const cstr = expr_cstr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullExprPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    ctx.clearError();
    const abs = ctx.runner.queryBvExprAbsVal(std.mem.span(cstr)) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    if (abs.empty) {
        ctx.status = LEMMA_UNSAT;
        return LEMMA_UNSAT;
    }
    if (out_umin) |p| p.* = @truncate(abs.umin);
    if (out_umax) |p| p.* = @truncate(abs.umax);
    if (out_known_zero) |p| p.* = @truncate(abs.known_zero);
    if (out_known_one) |p| p.* = @truncate(abs.known_one);
    ctx.status = LEMMA_SAT;
    return LEMMA_SAT;
}

pub export fn lemma_push(ctx_opt: ?*LemmaContext, levels: u32) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    ctx.clearError();
    ctx.runner.pushScopes(levels) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.status = LEMMA_OK;
    return LEMMA_OK;
}

pub export fn lemma_pop(ctx_opt: ?*LemmaContext, levels: u32) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    ctx.clearError();
    ctx.runner.popScopes(levels) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.status = LEMMA_OK;
    return LEMMA_OK;
}

pub export fn lemma_scope_depth(ctx_opt: ?*const LemmaContext) u32 {
    const ctx = ctx_opt orelse return 0;
    return @intCast(ctx.runner.smt.sat.scope_lits.items.len);
}

pub export fn lemma_assert_smtlib_len(
    ctx_opt: ?*LemmaContext,
    formula_ptr: ?[*]const u8,
    len: usize,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const fptr = formula_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullFormulaPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    ctx.clearError();
    ctx.runner.assertSmtlib(fptr[0..len]) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.status = LEMMA_OK;
    return LEMMA_OK;
}

pub export fn lemma_assert_smtlib(
    ctx_opt: ?*LemmaContext,
    formula_cstr: ?[*:0]const u8,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const cstr = formula_cstr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullFormulaPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const slice = std.mem.span(cstr);
    return lemma_assert_smtlib_len(ctx, slice.ptr, slice.len);
}

pub export fn lemma_check_sat(ctx_opt: ?*LemmaContext) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    ctx.clearError();
    const res = ctx.runner.checkSatDirect() catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.status = switch (res) {
        .sat => LEMMA_SAT,
        .unsat => LEMMA_UNSAT,
        .unknown => LEMMA_UNKNOWN,
    };
    return ctx.status;
}

pub export fn lemma_check_sat_assuming(
    ctx_opt: ?*LemmaContext,
    assumptions_ptr: ?[*]const ?[*:0]const u8,
    num_assumptions: usize,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    if (num_assumptions > 0 and assumptions_ptr == null) {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullAssumptionsArray");
        return LEMMA_ERR_NULL_ARG;
    }

    ctx.clearError();
    const slices = ctx.allocator.alloc([]const u8, num_assumptions) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return LEMMA_ERR_OOM;
    };
    defer ctx.allocator.free(slices);

    if (num_assumptions > 0) {
        const arr = assumptions_ptr.?[0..num_assumptions];
        for (arr, 0..) |item_opt, idx| {
            const item = item_opt orelse {
                ctx.setError(LEMMA_ERR_NULL_ARG, "NullAssumptionElement");
                return LEMMA_ERR_NULL_ARG;
            };
            slices[idx] = std.mem.span(item);
        }
    }

    const res = ctx.runner.checkSatAssumingStrings(slices) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.status = switch (res) {
        .sat => LEMMA_SAT,
        .unsat => LEMMA_UNSAT,
        .unknown => LEMMA_UNKNOWN,
    };
    return ctx.status;
}

pub export fn lemma_get_model_value(
    ctx_opt: ?*LemmaContext,
    expr_cstr: ?[*:0]const u8,
) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    const cstr = expr_cstr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullExprPointer");
        return null;
    };

    ctx.clearError();
    const val_str = ctx.runner.evalModelValueToString(std.mem.span(cstr)) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return null;
    };
    defer ctx.allocator.free(val_str);

    ctx.output_buf.clearRetainingCapacity();
    ctx.output_buf.ensureTotalCapacity(ctx.allocator, val_str.len + 1) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return null;
    };
    ctx.output_buf.appendSliceAssumeCapacity(val_str);
    ctx.output_buf.appendAssumeCapacity(0);
    return @ptrCast(ctx.output_buf.items[0..val_str.len :0].ptr);
}

pub export fn lemma_eval_smtlib_len(
    ctx_opt: ?*LemmaContext,
    script_ptr: ?[*]const u8,
    script_len: usize,
    out_len_opt: ?*usize,
) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    const sptr = script_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullScriptPointer");
        return null;
    };

    ctx.clearError();
    ctx.output_buf.clearRetainingCapacity();
    var writer = BufWriter{ .allocator = ctx.allocator, .list = &ctx.output_buf };

    ctx.runner.run(sptr[0..script_len], &writer) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return null;
    };

    const payload_len = ctx.output_buf.items.len;
    ctx.output_buf.append(ctx.allocator, 0) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return null;
    };

    ctx.status = if (ctx.runner.lastResult()) |lr| switch (lr) {
        .sat => LEMMA_SAT,
        .unsat => LEMMA_UNSAT,
        .unknown => LEMMA_UNKNOWN,
    } else LEMMA_OK;

    if (out_len_opt) |ol| ol.* = payload_len;
    return @ptrCast(ctx.output_buf.items[0..payload_len :0].ptr);
}

pub export fn lemma_eval_smtlib(
    ctx_opt: ?*LemmaContext,
    script_cstr: ?[*:0]const u8,
) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    const cstr = script_cstr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullScriptPointer");
        return null;
    };
    const slice = std.mem.span(cstr);
    return lemma_eval_smtlib_len(ctx, slice.ptr, slice.len, null);
}

pub export fn lemma_last_status(ctx_opt: ?*const LemmaContext) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    return ctx.status;
}

pub export fn lemma_last_output(ctx_opt: ?*const LemmaContext) [*:0]const u8 {
    const ctx = ctx_opt orelse return empty_cstr.ptr;
    if (ctx.output_buf.items.len == 0 or ctx.output_buf.items[ctx.output_buf.items.len - 1] != 0) {
        return empty_cstr.ptr;
    }
    const n = ctx.output_buf.items.len - 1;
    return @ptrCast(ctx.output_buf.items[0..n :0].ptr);
}

pub export fn lemma_last_error(ctx_opt: ?*const LemmaContext) [*:0]const u8 {
    const ctx = ctx_opt orelse return empty_cstr.ptr;
    if (ctx.error_buf.items.len == 0 or ctx.error_buf.items[ctx.error_buf.items.len - 1] != 0) {
        return empty_cstr.ptr;
    }
    const n = ctx.error_buf.items.len - 1;
    return @ptrCast(ctx.error_buf.items[0..n :0].ptr);
}

pub export fn lemma_emit_proof(
    ctx_opt: ?*LemmaContext,
    format: u32,
    out_bytes_opt: ?*[*]const u8,
    out_len_opt: ?*usize,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const out_bytes = out_bytes_opt orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullOutBytesPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const out_len = out_len_opt orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullOutLenPointer");
        return LEMMA_ERR_NULL_ARG;
    };

    if (!ctx.enable_proofs or ctx.runner.lastResult() != .unsat) {
        ctx.setError(LEMMA_ERR_PROOF_INVALID, "NoUnsatProofAvailable");
        return LEMMA_ERR_PROOF_INVALID;
    }

    const fmt: proof_io.ProofFormat = switch (format) {
        LEMMA_PROOF_LMPRF => .lmprf,
        LEMMA_PROOF_TEXT => .text,
        LEMMA_PROOF_ALETHE => .alethe,
        else => {
            ctx.setError(LEMMA_ERR_PARSE, "InvalidProofFormat");
            return LEMMA_ERR_PARSE;
        },
    };

    var bundle = ctx.runner.buildProof(ctx.allocator) catch |err| {
        const code: c_int = if (err == error.OutOfMemory) LEMMA_ERR_OOM else LEMMA_ERR_PROOF_INVALID;
        ctx.setError(code, @errorName(err));
        return code;
    };
    defer bundle.deinit();

    const serialized = (switch (fmt) {
        .lmprf => proof_io.serializeBinary(ctx.allocator, bundle.asProblem(), bundle.cert),
        .text => proof_io.serializeText(ctx.allocator, bundle.asProblem(), bundle.cert),
        .alethe => proof_io.serializeAlethe(ctx.allocator, bundle.asProblem(), bundle.cert),
    }) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return LEMMA_ERR_OOM;
    };
    defer ctx.allocator.free(serialized);

    ctx.proof_buf.clearRetainingCapacity();
    ctx.proof_buf.ensureTotalCapacity(ctx.allocator, serialized.len + 1) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return LEMMA_ERR_OOM;
    };
    ctx.proof_buf.appendSliceAssumeCapacity(serialized);
    ctx.proof_buf.appendAssumeCapacity(0);

    ctx.clearError();
    out_bytes.* = ctx.proof_buf.items.ptr;
    out_len.* = serialized.len;
    return LEMMA_OK;
}

pub export fn lemma_get_unsat_core(ctx_opt: ?*LemmaContext) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    if (ctx.runner.lastResult() != .unsat) {
        ctx.setError(LEMMA_ERR_PROOF_INVALID, "NoUnsatCoreAvailable");
        return null;
    }
    ctx.clearError();
    const core_str = ctx.runner.getUnsatCoreToString(ctx.allocator) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return null;
    };
    defer ctx.allocator.free(core_str);

    ctx.output_buf.clearRetainingCapacity();
    ctx.output_buf.ensureTotalCapacity(ctx.allocator, core_str.len + 1) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return null;
    };
    ctx.output_buf.appendSliceAssumeCapacity(core_str);
    ctx.output_buf.appendAssumeCapacity(0);
    return @ptrCast(ctx.output_buf.items[0..core_str.len :0].ptr);
}

pub export fn lemma_get_proof_alethe(ctx_opt: ?*LemmaContext, out_len_opt: ?*usize) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    var raw_ptr: [*]const u8 = undefined;
    var raw_len: usize = 0;
    const rc = lemma_emit_proof(ctx, LEMMA_PROOF_ALETHE, &raw_ptr, &raw_len);
    if (rc != LEMMA_OK) return null;
    if (out_len_opt) |ol| ol.* = raw_len;
    return @ptrCast(ctx.proof_buf.items[0..raw_len :0].ptr);
}

pub export fn lemma_check_proof(proof_bytes: ?[*]const u8, proof_len: usize) c_int {
    return checkProofWithAllocator(std.heap.smp_allocator, proof_bytes, proof_len);
}

pub export fn lemma_verify_proof_buffer(proof_bytes: ?[*]const u8, proof_len: usize) c_int {
    return checkProofWithAllocator(std.heap.smp_allocator, proof_bytes, proof_len);
}

pub export fn lemma_solver_push(ctx_opt: ?*LemmaContext, levels: u32) c_int {
    return lemma_push(ctx_opt, levels);
}

pub export fn lemma_solver_pop(ctx_opt: ?*LemmaContext, levels: u32) c_int {
    return lemma_pop(ctx_opt, levels);
}

pub export fn lemma_solver_check_assuming(
    ctx_opt: ?*LemmaContext,
    assumptions_ptr: ?[*]const ?[*:0]const u8,
    num_assumptions: usize,
) c_int {
    return lemma_check_sat_assuming(ctx_opt, assumptions_ptr, num_assumptions);
}

pub export fn lemma_solver_unsat_core(
    ctx_opt: ?*LemmaContext,
    out_count_opt: ?*usize,
) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    const core_cstr = lemma_get_unsat_core(ctx) orelse return null;
    if (out_count_opt) |oc| {
        oc.* = ctx.runner.unsatCoreCount();
    }
    return core_cstr;
}

pub export fn lemma_qe_lia(
    ctx_opt: ?*LemmaContext,
    formula_ptr: ?[*:0]const u8,
) ?[*:0]const u8 {
    const ctx = ctx_opt orelse return null;
    const fptr = formula_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullFormulaPointer");
        return null;
    };
    const formula = std.mem.span(fptr);
    const qf_str = ctx.runner.eliminateQuantifiersToString(formula) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return null;
    };
    defer ctx.allocator.free(qf_str);

    ctx.output_buf.clearRetainingCapacity();
    ctx.output_buf.ensureTotalCapacity(ctx.allocator, qf_str.len + 1) catch {
        ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
        return null;
    };
    ctx.output_buf.appendSliceAssumeCapacity(qf_str);
    ctx.output_buf.appendAssumeCapacity(0);
    ctx.clearError();
    ctx.status = LEMMA_OK;
    return @ptrCast(ctx.output_buf.items[0..qf_str.len :0].ptr);
}

pub export fn lemma_fp_check_mixed_ulp(
    ctx_opt: ?*LemmaContext,
    lhs_ptr: ?[*:0]const u8,
    rhs_ptr: ?[*:0]const u8,
    max_ulps: u64,
    out_worst_ulp: ?*u64,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const lptr = lhs_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullLhsExprPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const rptr = rhs_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullRhsExprPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const ok = ctx.runner.checkMixedUlp(std.mem.span(lptr), std.mem.span(rptr), max_ulps, out_worst_ulp) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.clearError();
    ctx.status = if (ok) LEMMA_UNSAT else LEMMA_SAT;
    return if (ok) 1 else 0;
}

pub export fn lemma_abv_check_disjoint(
    ctx_opt: ?*LemmaContext,
    base_a_ptr: ?[*:0]const u8,
    len_a: u64,
    base_b_ptr: ?[*:0]const u8,
    len_b: u64,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const aptr = base_a_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullBaseAPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const bptr = base_b_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullBaseBPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const ok = ctx.runner.checkAbvDisjoint(std.mem.span(aptr), len_a, std.mem.span(bptr), len_b) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.clearError();
    ctx.status = if (ok) LEMMA_UNSAT else LEMMA_SAT;
    return if (ok) 1 else 0;
}

pub export fn lemma_chc_solve(
    ctx_opt: ?*LemmaContext,
    chc_ptr: ?[*:0]const u8,
    max_frames: u32,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const sptr = chc_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullChcScriptPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const script = std.mem.span(sptr);
    const frames: usize = if (max_frames == 0) 32 else @intCast(max_frames);

    var res = chc_mod.ChcSolver.solveSmtLib(ctx.allocator, script, frames) catch |err| switch (err) {
        error.OutOfMemory => {
            ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
            return LEMMA_ERR_OOM;
        },
        else => {
            ctx.setError(LEMMA_ERR_PARSE, @errorName(err));
            return LEMMA_ERR_PARSE;
        },
    };
    defer res.deinit();

    switch (res) {
        .safe => |*inv| {
            if (!inv.proof_checked) {
                ctx.setError(LEMMA_ERR_PROOF_INVALID, "InvariantProofCheckFailed");
                return LEMMA_ERR_PROOF_INVALID;
            }
            const model_str = inv.formatSmtLibModel(ctx.allocator) catch {
                ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
                return LEMMA_ERR_OOM;
            };
            defer if (model_str.len > 0) ctx.allocator.free(model_str);

            ctx.output_buf.clearRetainingCapacity();
            ctx.output_buf.ensureTotalCapacity(ctx.allocator, model_str.len + 1) catch {
                ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
                return LEMMA_ERR_OOM;
            };
            ctx.output_buf.appendSliceAssumeCapacity(model_str);
            ctx.output_buf.appendAssumeCapacity(0);
            ctx.clearError();
            ctx.status = LEMMA_SAT;
            return LEMMA_SAT;
        },
        .unsafe => |*cex| {
            const cex_str = cex.formatSummary(ctx.allocator) catch {
                ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
                return LEMMA_ERR_OOM;
            };
            defer if (cex_str.len > 0) ctx.allocator.free(cex_str);

            ctx.output_buf.clearRetainingCapacity();
            ctx.output_buf.ensureTotalCapacity(ctx.allocator, cex_str.len + 1) catch {
                ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
                return LEMMA_ERR_OOM;
            };
            ctx.output_buf.appendSliceAssumeCapacity(cex_str);
            ctx.output_buf.appendAssumeCapacity(0);
            ctx.clearError();
            ctx.status = LEMMA_UNSAT;
            return LEMMA_UNSAT;
        },
        .unknown => {
            ctx.output_buf.clearRetainingCapacity();
            ctx.output_buf.append(ctx.allocator, 0) catch {
                ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
                return LEMMA_ERR_OOM;
            };
            ctx.clearError();
            ctx.status = LEMMA_UNKNOWN;
            return LEMMA_UNKNOWN;
        },
    }
}

pub export fn lemma_check_transcendental_bound(
    ctx_opt: ?*LemmaContext,
    expr_ptr: ?[*:0]const u8,
    lo_bound: f64,
    hi_bound: f64,
    out_lo_opt: ?*f64,
    out_hi_opt: ?*f64,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    const eptr = expr_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullExprPointer");
        return LEMMA_ERR_NULL_ARG;
    };
    const bres = ctx.runner.checkTranscendentalBound(
        std.mem.span(eptr),
        lo_bound,
        hi_bound,
        out_lo_opt,
        out_hi_opt,
    ) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };
    ctx.clearError();
    ctx.status = if (bres.proved) LEMMA_UNSAT else LEMMA_SAT;
    return if (bres.proved) 1 else 0;
}

pub export fn lemma_solver_check_batch(
    ctx_opt: ?*LemmaContext,
    guards_ptr: ?[*]const ?[*:0]const u8,
    num_guards: usize,
    out_results_ptr: ?[*]c_int,
) c_int {
    const ctx = ctx_opt orelse return LEMMA_ERR_NULL_ARG;
    if (num_guards == 0) {
        ctx.clearError();
        ctx.status = LEMMA_OK;
        return LEMMA_OK;
    }
    const gptr = guards_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullGuardsArray");
        return LEMMA_ERR_NULL_ARG;
    };
    const rptr = out_results_ptr orelse {
        ctx.setError(LEMMA_ERR_NULL_ARG, "NullResultsArray");
        return LEMMA_ERR_NULL_ARG;
    };

    var stack_slices: [64][]const u8 = undefined;
    var stack_res: [64]smt_mod.SolveResult = undefined;

    const use_heap = num_guards > stack_slices.len;
    const slices = if (use_heap)
        ctx.allocator.alloc([]const u8, num_guards) catch {
            ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
            return LEMMA_ERR_OOM;
        }
    else
        stack_slices[0..num_guards];
    defer if (use_heap) ctx.allocator.free(slices);

    const s_res = if (use_heap)
        ctx.allocator.alloc(smt_mod.SolveResult, num_guards) catch {
            ctx.setError(LEMMA_ERR_OOM, "OutOfMemory");
            return LEMMA_ERR_OOM;
        }
    else
        stack_res[0..num_guards];
    defer if (use_heap) ctx.allocator.free(s_res);

    for (0..num_guards) |i| {
        const gp = gptr[i] orelse {
            ctx.setError(LEMMA_ERR_NULL_ARG, "NullGuardElement");
            return LEMMA_ERR_NULL_ARG;
        };
        slices[i] = std.mem.span(gp);
    }

    ctx.runner.checkBatchGuards(slices, s_res) catch |err| {
        const code = LemmaContext.mapRunnerError(err);
        ctx.setError(code, @errorName(err));
        return code;
    };

    for (s_res, 0..) |sr, i| {
        rptr[i] = switch (sr) {
            .sat => LEMMA_SAT,
            .unsat => LEMMA_UNSAT,
            .unknown => LEMMA_UNKNOWN,
        };
    }
    ctx.clearError();
    ctx.status = LEMMA_OK;
    return LEMMA_OK;
}
