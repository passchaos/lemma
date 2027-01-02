//! Raw exact arithmetic/witness export for the independent Python Fraction oracle.
//! Build: zig build-exe -OReleaseSafe --dep lemma -Mroot=tools/oracle_v110.zig -Mlemma=src/root.zig
const std = @import("std");
const lemma = @import("lemma");
const ar = lemma.algebraic_real;
const Rat = lemma.BigRat;
const Allocator = std.mem.Allocator;

fn ratJson(a: Allocator, out: anytype, q: *const Rat) !void {
    const n = try q.num.toString(a);
    defer a.free(n);
    const d = try q.den.toString(a);
    defer a.free(d);
    try out.print("\"{s}/{s}\"", .{ n, d });
}

fn coeff(seed: i64, j: i64, second: bool, linear: bool) i64 {
    return @mod(seed * (if (second) @as(i64, 11) else 7) + j * (if (linear) @as(i64, 5) else 3) + (if (second) @as(i64, 2) else 1), 9) - 4;
}

fn makePoly(a: Allocator, seed: usize, degree: u32, second: bool) !ar.ExactMultiPoly {
    var p: ar.ExactMultiPoly = .zero;
    errdefer p.deinit(a);
    for (0..degree + 1) |j| {
        const c = coeff(@intCast(seed), @intCast(j), second, false);
        const d = coeff(@intCast(seed), @intCast(j), second, true);
        const constant = Rat.fromSmallInt(if (j == degree and c == 0) 1 else c);
        const slope = Rat.fromSmallInt(d);
        const xpow = [_]ar.MonoPower{.{ .var_id = 1, .exp = @intCast(j) }};
        try p.addTerm(a, &constant, if (j == 0) &.{} else &xpow);
        const mixed = [_]ar.MonoPower{ .{ .var_id = 0, .exp = 1 }, .{ .var_id = 1, .exp = @intCast(j) } };
        try p.addTerm(a, &slope, if (j == 0) mixed[0..1] else &mixed);
    }
    return p;
}

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    var buffer: [16384]u8 = undefined;
    var fw: std.Io.File.Writer = .init(.stdout(), init.io, &buffer);
    const out = &fw.interface;
    for (0..96) |seed| {
        const df: u32 = @intCast(3 + seed % 2);
        const dg: u32 = @intCast(2 + (seed / 2) % 3);
        var f = try makePoly(a, seed, df, false);
        defer f.deinit(a);
        var g = try makePoly(a, seed, dg, true);
        defer g.deinit(a);
        var res = try ar.ExactMultiPoly.subresultantInVar(a, &f, &g, 1);
        defer res.deinit(a);
        var t = try Rat.fromRatio(a, @as(i128, @intCast(seed % 7)) - 3, 2);
        defer t.deinit();
        var value = try res.substituteRat(a, 0, &t);
        defer value.deinit(a);
        const q = if (value.isZero()) &Rat.zero else value.isConstant() orelse return error.NonconstantResultant;
        try out.print("{{\"kind\":\"resultant\",\"seed\":{d},\"value\":", .{seed});
        try ratJson(a, out, q);
        try out.writeAll("}\n");
    }
    for ([_][2]i64{ .{ 3, 1 }, .{ 5, 2 }, .{ 7, 3 }, .{ 2, 1 } }) |params| {
        var cons = [_]ar.MultiConstraint{
            .{ .poly = .zero, .kind = .eq },
            .{ .poly = .zero, .kind = .eq },
            .{ .poly = .zero, .kind = .gt },
            .{ .poly = .zero, .kind = .gt },
        };
        defer for (&cons) |*c| c.deinit(a);
        const radius = Rat.fromSmallInt(-params[0]);
        const product = Rat.fromSmallInt(-params[1]);
        try cons[0].poly.addTerm(a, &Rat.one, &.{.{ .var_id = 0, .exp = 2 }});
        try cons[0].poly.addTerm(a, &Rat.one, &.{.{ .var_id = 1, .exp = 2 }});
        try cons[0].poly.addTerm(a, &radius, &.{});
        try cons[1].poly.addTerm(a, &Rat.one, &.{ .{ .var_id = 0, .exp = 1 }, .{ .var_id = 1, .exp = 1 } });
        try cons[1].poly.addTerm(a, &product, &.{});
        try cons[2].poly.addTerm(a, &Rat.one, &.{.{ .var_id = 0, .exp = 1 }});
        try cons[3].poly.addTerm(a, &Rat.one, &.{.{ .var_id = 1, .exp = 1 }});
        var answer = try ar.solveMultivariateAlgebraicSystem(a, 2, &cons, .{});
        defer answer.deinit(a);
        if (answer != .sat) return error.MissingExactWitness;
        try out.print("{{\"kind\":\"witness\",\"r\":{d},\"p\":{d},\"coordinates\":[", .{ params[0], params[1] });
        for (answer.sat, 0..) |*v, i| {
            for (0..48) |_| try v.refineOnce(a);
            if (i != 0) try out.writeAll(",");
            try out.writeAll("{\"poly\":[");
            for (v.poly.coeffs, 0..) |*c, k| {
                if (k != 0) try out.writeAll(",");
                try ratJson(a, out, c);
            }
            try out.writeAll("],\"lo\":");
            try ratJson(a, out, &v.lo);
            try out.writeAll(",\"hi\":");
            try ratJson(a, out, &v.hi);
            try out.writeAll("}");
        }
        try out.writeAll("]}\n");
    }
    try out.flush();
}
