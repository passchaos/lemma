const std = @import("std");
const Allocator = std.mem.Allocator;
const smtlib = @import("smtlib.zig");
const proof = @import("proof.zig");
const proof_io = @import("proof_io.zig");

pub const version_string = "lemma 1.10.0 (Zig 0.16.0 zero-dependency CDCL(T) SMT solver)";

pub const CliOptions = struct {
    input_path: ?[]const u8 = null,
    logic: ?[]const u8 = null,
    timeout_ms: u64 = 0,
    threads: u32 = 1,
    produce_proof: bool = false,
    proof_format: ?proof_io.ProofFormat = null,
    emit_proof_path: ?[]const u8 = null,
    check_proof_path: ?[]const u8 = null,
    print_stats: bool = false,
    show_help: bool = false,
    show_version: bool = false,
};

pub const CliParseError = error{
    InvalidFlag,
    InvalidNumber,
    MissingValue,
};

pub fn parseArgs(args: []const []const u8) CliParseError!CliOptions {
    var opts: CliOptions = .{};
    var i: usize = if (args.len > 0) 1 else 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (std.mem.eql(u8, arg, "--help") or std.mem.eql(u8, arg, "-h")) {
            opts.show_help = true;
        } else if (std.mem.eql(u8, arg, "--version") or std.mem.eql(u8, arg, "-v")) {
            opts.show_version = true;
        } else if (std.mem.eql(u8, arg, "--proof")) {
            opts.produce_proof = true;
        } else if (std.mem.eql(u8, arg, "--stats")) {
            opts.print_stats = true;
        } else if (std.mem.startsWith(u8, arg, "--timeout-ms=")) {
            opts.timeout_ms = std.fmt.parseInt(u64, arg["--timeout-ms=".len..], 10) catch return error.InvalidNumber;
        } else if (std.mem.eql(u8, arg, "--timeout-ms")) {
            i += 1;
            if (i >= args.len) return error.MissingValue;
            opts.timeout_ms = std.fmt.parseInt(u64, args[i], 10) catch return error.InvalidNumber;
        } else if (std.mem.startsWith(u8, arg, "--threads=")) {
            opts.threads = std.fmt.parseInt(u32, arg["--threads=".len..], 10) catch return error.InvalidNumber;
        } else if (std.mem.startsWith(u8, arg, "--portfolio=")) {
            opts.threads = std.fmt.parseInt(u32, arg["--portfolio=".len..], 10) catch return error.InvalidNumber;
        } else if (std.mem.startsWith(u8, arg, "--proof-format=")) {
            const fmt_name = arg["--proof-format=".len..];
            opts.proof_format = proof_io.ProofFormat.parse(fmt_name) orelse return error.InvalidFlag;
            opts.produce_proof = true;
        } else if (std.mem.eql(u8, arg, "--proof-format")) {
            i += 1;
            if (i >= args.len) return error.MissingValue;
            opts.proof_format = proof_io.ProofFormat.parse(args[i]) orelse return error.InvalidFlag;
            opts.produce_proof = true;
        } else if (std.mem.startsWith(u8, arg, "--emit-proof=")) {
            opts.emit_proof_path = arg["--emit-proof=".len..];
            opts.produce_proof = true;
        } else if (std.mem.startsWith(u8, arg, "--check-proof=")) {
            opts.check_proof_path = arg["--check-proof=".len..];
        } else if (std.mem.startsWith(u8, arg, "--logic=")) {
            opts.logic = arg["--logic=".len..];
        } else if (std.mem.eql(u8, arg, "-")) {
            opts.input_path = null;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            return error.InvalidFlag;
        } else {
            opts.input_path = arg;
        }
    }
    if (opts.threads == 0) opts.threads = 1;
    return opts;
}

pub const help_text =
    \\Usage: lemma [options] [file.smt2 | -]
    \\
    \\Options:
    \\  --timeout-ms=N            Wall-clock solver timeout in milliseconds
    \\  --threads=N               Parallel portfolio worker threads (alias: --portfolio=N)
    \\  --portfolio=N             Parallel portfolio worker threads
    \\  --proof                   Enable proof logging and emit verified UNSAT proof
    \\  --proof-format=FMT        Proof format: lmprf | text | alethe
    \\  --emit-proof=FILE         Write UNSAT proof certificate (LMPRF binary, .txt, or .alethe)
    \\  --check-proof=FILE        Independently verify a serialized proof certificate (<700L kernel)
    \\  --stats                   Print solver statistics after execution
    \\  --logic=LOGIC             Pre-select SMT-LIB2 logic
    \\  -h, --help                Print this help message
    \\  -v, --version             Print solver version
    \\
;

/// Verifies raw serialized proof bytes (`LMPRF005` binary, `LEMMA-PROOF-V5` text, or `Alethe`) using `<700L` `ProofChecker`!
pub fn checkProofBytes(allocator: Allocator, bytes: []const u8) (Allocator.Error || proof_io.Error)!bool {
    const trimmed = std.mem.trimStart(u8, bytes, " \t\r\n");
    var bundle = if (bytes.len >= proof_io.binary_magic.len and
        std.mem.eql(u8, bytes[0..proof_io.binary_magic.len], proof_io.binary_magic))
        try proof_io.deserializeBinary(allocator, bytes)
    else if (std.mem.startsWith(u8, trimmed, proof_io.text_header))
        try proof_io.deserializeText(allocator, bytes)
    else
        try proof_io.deserializeAlethe(allocator, bytes);
    defer bundle.deinit();
    return bundle.verifyChecked();
}

/// Pure in-memory execution helper (also used by exhaustive OOM tests!).
pub const InMemoryRunOutcome = struct {
    stdout: []u8,
    proof_bytes: ?[]u8 = null,

    pub fn deinit(self: *InMemoryRunOutcome, allocator: Allocator) void {
        allocator.free(self.stdout);
        if (self.proof_bytes) |pb| allocator.free(pb);
    }
};

pub fn executeInMemory(
    allocator: Allocator,
    opts: CliOptions,
    script: []const u8,
    emit_binary_proof: bool,
) (Allocator.Error || smtlib.SmtLibError)!InMemoryRunOutcome {
    var runner = if (opts.produce_proof or emit_binary_proof)
        try smtlib.SmtLibRunner.initWithProofLog(allocator)
    else
        try smtlib.SmtLibRunner.init(allocator);
    defer runner.deinit();

    runner.portfolio_threads = opts.threads;
    if (opts.proof_format) |pfmt| runner.proof_format = pfmt;

    var out_buf: std.ArrayList(u8) = .empty;
    errdefer out_buf.deinit(allocator);
    var writer = BufWriter{ .allocator = allocator, .list = &out_buf };

    if (opts.logic) |lg| {
        const set_lg = try std.fmt.allocPrint(allocator, "(set-logic {s})\n", .{lg});
        defer allocator.free(set_lg);
        try runner.run(set_lg, &writer);
    }

    try runner.run(script, &writer);

    var proof_bytes: ?[]u8 = null;
    errdefer if (proof_bytes) |pb| allocator.free(pb);

    if ((opts.produce_proof or emit_binary_proof) and runner.lastResult() == .unsat) {
        var bundle = try runner.buildProof(allocator);
        defer bundle.deinit();
        if (emit_binary_proof) {
            proof_bytes = switch (opts.proof_format orelse .lmprf) {
                .lmprf => try proof_io.serializeBinary(allocator, bundle.asProblem(), bundle.cert),
                .text => try proof_io.serializeText(allocator, bundle.asProblem(), bundle.cert),
                .alethe => try proof_io.serializeAlethe(allocator, bundle.asProblem(), bundle.cert),
            };
        }
        if (opts.produce_proof and opts.emit_proof_path == null) {
            const ok = try bundle.verifyChecked();
            if (opts.proof_format == .alethe) {
                const al = try proof_io.serializeAlethe(allocator, bundle.asProblem(), bundle.cert);
                defer allocator.free(al);
                try writer.writeAll(al);
            }
            try writer.print("; proof-verified: {s}\n", .{if (ok) "true" else "false"});
        }
    }

    if (opts.print_stats) {
        try runner.writeStats(&writer);
    }

    return .{
        .stdout = try out_buf.toOwnedSlice(allocator),
        .proof_bytes = proof_bytes,
    };
}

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

const IoStreamWriter = struct {
    file_writer: *std.Io.File.Writer,

    pub fn print(self: *IoStreamWriter, comptime fmt: []const u8, args: anytype) Allocator.Error!void {
        self.file_writer.interface.print(fmt, args) catch {};
    }

    pub fn writeAll(self: *IoStreamWriter, bytes: []const u8) Allocator.Error!void {
        self.file_writer.interface.writeAll(bytes) catch {};
    }
};

const WatchdogCtx = struct {
    io: std.Io,
    timeout_ms: u64,
    done: *std.atomic.Value(bool),
    cancel: *std.atomic.Value(bool),

    fn run(ctx: WatchdogCtx) void {
        var elapsed: u64 = 0;
        while (elapsed < ctx.timeout_ms) {
            if (ctx.done.load(.acquire)) return;
            const step = @min(@as(u64, 2), ctx.timeout_ms - elapsed);
            std.Io.sleep(ctx.io, .fromMilliseconds(@intCast(step)), .awake) catch return;
            elapsed += step;
        }
        if (!ctx.done.load(.acquire)) {
            ctx.cancel.store(true, .release);
        }
    }
};

/// Returns true once `buf` contains >= 1 complete balanced top-level S-expression (outside strings/comments/bars).
fn hasCompleteTopSExpr(buf: []const u8) bool {
    var depth: usize = 0;
    var saw_open = false;
    var in_str = false;
    var in_bar = false;
    var in_comment = false;
    for (buf) |ch| {
        if (in_comment) {
            if (ch == '\n') in_comment = false;
            continue;
        }
        if (in_str) {
            if (ch == '"') in_str = false;
            continue;
        }
        if (in_bar) {
            if (ch == '|') in_bar = false;
            continue;
        }
        if (ch == ';') {
            in_comment = true;
        } else if (ch == '"') {
            in_str = true;
        } else if (ch == '|') {
            in_bar = true;
        } else if (ch == '(') {
            depth += 1;
            saw_open = true;
        } else if (ch == ')') {
            if (depth > 0) depth -= 1;
        }
    }
    return saw_open and depth == 0 and !in_str and !in_bar;
}

pub fn runMain(init: std.process.Init) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    const raw_args = try init.minimal.args.toSlice(init.arena.allocator());

    var out_buf: [8192]u8 = undefined;
    var stdout_w = std.Io.File.stdout().writerStreaming(io, &out_buf);
    var err_buf: [4096]u8 = undefined;
    var stderr_w = std.Io.File.stderr().writerStreaming(io, &err_buf);

    const opts = parseArgs(raw_args) catch |err| {
        try stderr_w.interface.print("(error \"invalid CLI option: {s}\")\n", .{@errorName(err)});
        try stderr_w.interface.flush();
        return 1;
    };

    if (opts.show_help) {
        try stdout_w.interface.writeAll(help_text);
        try stdout_w.interface.flush();
        return 0;
    }
    if (opts.show_version) {
        try stdout_w.interface.print("{s}\n", .{version_string});
        try stdout_w.interface.flush();
        return 0;
    }

    // Standalone `--check-proof=FILE` mode:
    if (opts.check_proof_path) |chk_path| {
        const bytes = std.Io.Dir.cwd().readFileAlloc(io, chk_path, gpa, .limited(128 * 1024 * 1024)) catch |err| {
            try stderr_w.interface.print("(error \"failed to read proof '{s}': {s}\")\n", .{ chk_path, @errorName(err) });
            try stderr_w.interface.flush();
            return 1;
        };
        defer gpa.free(bytes);
        const ok = checkProofBytes(gpa, bytes) catch |err| {
            try stdout_w.interface.print("invalid ({s})\n", .{@errorName(err)});
            try stdout_w.interface.flush();
            return 1;
        };
        if (ok) {
            try stdout_w.interface.writeAll("valid\n");
            try stdout_w.interface.flush();
            return 0;
        } else {
            try stdout_w.interface.writeAll("invalid\n");
            try stdout_w.interface.flush();
            return 1;
        }
    }

    var runner = if (opts.produce_proof)
        try smtlib.SmtLibRunner.initWithProofLog(gpa)
    else
        try smtlib.SmtLibRunner.init(gpa);
    defer runner.deinit();
    runner.portfolio_threads = opts.threads;
    if (opts.proof_format) |pfmt| runner.proof_format = pfmt;

    var done_flag = std.atomic.Value(bool).init(false);
    var cancel_flag = std.atomic.Value(bool).init(false);
    var watchdog_thread: ?std.Thread = null;
    if (opts.timeout_ms > 0) {
        runner.smt.sat.cancel_flag = &cancel_flag;
        watchdog_thread = try std.Thread.spawn(.{}, WatchdogCtx.run, .{WatchdogCtx{
            .io = io,
            .timeout_ms = opts.timeout_ms,
            .done = &done_flag,
            .cancel = &cancel_flag,
        }});
    }
    defer {
        done_flag.store(true, .release);
        if (watchdog_thread) |wt| wt.join();
    }

    var stream_w = IoStreamWriter{ .file_writer = &stdout_w };
    if (opts.logic) |lg| {
        const cmd = try std.fmt.allocPrint(gpa, "(set-logic {s})\n", .{lg});
        defer gpa.free(cmd);
        try runner.run(cmd, &stream_w);
    }

    if (opts.input_path) |path| {
        const script = std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .limited(128 * 1024 * 1024)) catch |err| {
            try stderr_w.interface.print("(error \"failed to read '{s}': {s}\")\n", .{ path, @errorName(err) });
            try stderr_w.interface.flush();
            return 1;
        };
        defer gpa.free(script);
        runner.run(script, &stream_w) catch |err| {
            try stdout_w.interface.flush();
            try stderr_w.interface.print("(error \"{s}\")\n", .{@errorName(err)});
            try stderr_w.interface.flush();
            return 1;
        };
    } else {
        // Streaming incremental SMT-LIB2 REPL / stdin mode!
        var in_buf: [8192]u8 = undefined;
        var stdin_r = std.Io.File.stdin().readerStreaming(io, &in_buf);
        var chunk_acc: std.ArrayList(u8) = .empty;
        defer chunk_acc.deinit(gpa);

        while (true) {
            const maybe_line = stdin_r.interface.takeDelimiter('\n') catch return 1;
            if (maybe_line) |line| {
                try chunk_acc.appendSlice(gpa, line);
                try chunk_acc.append(gpa, '\n');
                if (hasCompleteTopSExpr(chunk_acc.items)) {
                    const trimmed = std.mem.trim(u8, chunk_acc.items, " \t\r\n");
                    const had_exit = std.mem.indexOf(u8, trimmed, "(exit)") != null;
                    runner.run(chunk_acc.items, &stream_w) catch |err| {
                        try stdout_w.interface.print("(error \"{s}\")\n", .{@errorName(err)});
                    };
                    try stdout_w.interface.flush();
                    chunk_acc.clearRetainingCapacity();
                    if (had_exit) break;
                }
            } else {
                if (std.mem.trim(u8, chunk_acc.items, " \t\r\n").len > 0) {
                    runner.run(chunk_acc.items, &stream_w) catch |err| {
                        try stderr_w.interface.print("(error \"{s}\")\n", .{@errorName(err)});
                        try stderr_w.interface.flush();
                        return 1;
                    };
                }
                break;
            }
        }
    }

    if (opts.emit_proof_path) |out_proof| {
        if (runner.lastResult() == .unsat) {
            var bundle = runner.buildProof(gpa) catch |err| {
                try stdout_w.interface.flush();
                try stderr_w.interface.print("(error \"{s}\")\n", .{@errorName(err)});
                try stderr_w.interface.flush();
                return 1;
            };
            defer bundle.deinit();
            const fmt: proof_io.ProofFormat = opts.proof_format orelse blk: {
                if (std.mem.endsWith(u8, out_proof, ".alethe")) break :blk .alethe;
                if (std.mem.endsWith(u8, out_proof, ".txt") or std.mem.endsWith(u8, out_proof, ".lmptxt")) break :blk .text;
                break :blk .lmprf;
            };
            const bytes = switch (fmt) {
                .lmprf => try proof_io.serializeBinary(gpa, bundle.asProblem(), bundle.cert),
                .text => try proof_io.serializeText(gpa, bundle.asProblem(), bundle.cert),
                .alethe => try proof_io.serializeAlethe(gpa, bundle.asProblem(), bundle.cert),
            };
            defer gpa.free(bytes);
            try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = out_proof, .data = bytes });
        }
    } else if (opts.produce_proof and runner.lastResult() == .unsat) {
        var bundle = runner.buildProof(gpa) catch |err| {
            try stdout_w.interface.flush();
            try stderr_w.interface.print("(error \"{s}\")\n", .{@errorName(err)});
            try stderr_w.interface.flush();
            return 1;
        };
        defer bundle.deinit();
        const ok = try bundle.verifyChecked();
        if (opts.proof_format == .alethe) {
            const al = try proof_io.serializeAlethe(gpa, bundle.asProblem(), bundle.cert);
            defer gpa.free(al);
            try stdout_w.interface.writeAll(al);
        }
        try stdout_w.interface.print("; proof-verified: {s}\n", .{if (ok) "true" else "false"});
    }

    if (opts.print_stats) {
        try runner.writeStats(&stream_w);
    }

    try stdout_w.interface.flush();
    return 0;
}
