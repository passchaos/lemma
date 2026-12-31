const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const lemma_mod = b.addModule("lemma", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
    });

    const lib_tests = b.addTest(.{
        .root_module = lemma_mod,
    });
    const run_lib_tests = b.addRunArtifact(lib_tests);

    const cli_exe = b.addExecutable(.{
        .name = "lemma",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/cli.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{
                .{ .name = "lemma", .module = lemma_mod },
            },
        }),
    });
    const install_cli = b.addInstallArtifact(cli_exe, .{});
    b.getInstallStep().dependOn(&install_cli.step);

    const run_cli = b.addRunArtifact(cli_exe);
    run_cli.step.dependOn(&install_cli.step);
    if (b.args) |args| run_cli.addArgs(args);
    const run_step = b.step("run", "Run the standalone lemma SMT-LIB2 CLI solver");
    run_step.dependOn(&run_cli.step);

    run_lib_tests.step.dependOn(&install_cli.step);
    const test_step = b.step("test", "Run all unit, integration, CLI, and exhaustive OOM tests");
    test_step.dependOn(&run_lib_tests.step);

    const bench_exe = b.addExecutable(.{
        .name = "lemma-bench",
        .root_module = b.createModule(.{
            .root_source_file = b.path("bench/main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{
                .{ .name = "lemma", .module = lemma_mod },
            },
        }),
    });
    b.installArtifact(bench_exe);

    const run_bench = b.addRunArtifact(bench_exe);
    if (b.args) |args| {
        run_bench.addArgs(args);
    }
    const bench_step = b.step("bench", "Run microbenchmarks");
    bench_step.dependOn(&run_bench.step);
}
