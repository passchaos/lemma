const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const lemma_mod = b.addModule("lemma", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
    });

    // Zero-overhead C99 ABI static (`liblemma.a`) and shared (`liblemma.so`) libraries.
    const c_static_lib = b.addLibrary(.{
        .name = "lemma",
        .linkage = .static,
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/c_abi.zig"),
            .target = target,
            .optimize = optimize,
            .pic = true,
        }),
    });
    c_static_lib.installHeader(b.path("include/lemma.h"), "lemma.h");
    const install_static = b.addInstallArtifact(c_static_lib, .{});
    b.getInstallStep().dependOn(&install_static.step);

    const c_shared_lib = b.addLibrary(.{
        .name = "lemma",
        .linkage = .dynamic,
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/c_abi.zig"),
            .target = target,
            .optimize = optimize,
            .pic = true,
        }),
    });
    const install_shared = b.addInstallArtifact(c_shared_lib, .{});
    b.getInstallStep().dependOn(&install_shared.step);

    const lib_tests = b.addTest(.{
        .root_module = lemma_mod,
    });
    const run_lib_tests = b.addRunArtifact(lib_tests);

    // Real C99 (`-std=c99 -Wall -Wextra -Werror -pedantic`) roundtrip tests linked against `liblemma.so` & `liblemma.a`.
    const c99_shared_mod = b.createModule(.{
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    c99_shared_mod.addIncludePath(b.path("include"));
    c99_shared_mod.addCSourceFile(.{
        .file = b.path("tests/c_abi_test.c"),
        .flags = &.{ "-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic" },
    });
    c99_shared_mod.linkLibrary(c_shared_lib);
    const c99_shared_exe = b.addExecutable(.{
        .name = "lemma-c99-shared-test",
        .root_module = c99_shared_mod,
    });
    const run_c99_shared = b.addRunArtifact(c99_shared_exe);

    const c99_static_mod = b.createModule(.{
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    c99_static_mod.addIncludePath(b.path("include"));
    c99_static_mod.addCSourceFile(.{
        .file = b.path("tests/c_abi_test.c"),
        .flags = &.{ "-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic" },
    });
    c99_static_mod.linkLibrary(c_static_lib);
    const c99_static_exe = b.addExecutable(.{
        .name = "lemma-c99-static-test",
        .root_module = c99_static_mod,
    });
    const run_c99_static = b.addRunArtifact(c99_static_exe);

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
    const test_step = b.step("test", "Run all unit, integration, C99 ABI, and OOM tests");
    test_step.dependOn(&run_lib_tests.step);
    test_step.dependOn(&run_c99_shared.step);
    test_step.dependOn(&run_c99_static.step);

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
