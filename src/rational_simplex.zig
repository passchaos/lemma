//! Exact Infinite-Precision Rational Simplex, Farkas Certificate & Mixed-Integer `LIRA` Engine (`v1.8.0`).
//!
//! Architecture:
//! - `BigInt`: Inline `i128` fast path (`0` heap allocations for values in `[minInt(i128)+1, maxInt(i128)]`),
//!   seamlessly promoting to `std.math.big.int.Managed` on overflow and auto-demoting back to `.small`
//!   whenever operations or GCD reduction shrink values into `i128` range.
//! - `BigRat`: Exact reduced rational `num / den` (`den > 0`, `gcd(|num|, den) == 1`) with an inline
//!   `i256` zero-allocation fast path that promotes cleanly to `BigInt.big` on overflow — ZERO `Overflow`
//!   bailouts on ill-conditioned Hilbert / Klee-Minty / high-precision pivots.
//! - `DeltaRat`: Infinitesimal rational `q + eps * delta` (`delta > 0` infinitesimally small, Dutertre-de Moura 2006)
//!   supporting exact strict (`<`, `>`) and non-strict (`<=`, `>=`, `==`) linear constraints.
//! - `RationalSimplex`: Sparse Dutertre-de Moura General Simplex with Bland anti-cycling, concrete `BigRat`
//!   witness materialization (`verifyPrimalWitness`), exact Farkas UNSAT certificate extraction
//!   (`verifyFarkasCertificate`), and exact Mixed-Integer `LIRA` solver (`solveMixedInteger`) combining
//!   exact Gomory Mixed-Integer (GMI) cuts and Branch-and-Bound.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Managed = std.math.big.int.Managed;
const transcendental = @import("transcendental.zig");

const small_min: i128 = std.math.minInt(i128) + 1;
const small_max: i128 = std.math.maxInt(i128);

fn gcdU256(a_in: u256, b_in: u256) u256 {
    if (a_in <= std.math.maxInt(u64) and b_in <= std.math.maxInt(u64)) {
        const a64: u64 = @intCast(a_in);
        const b64: u64 = @intCast(b_in);
        if (a64 == 0) return b64;
        if (b64 == 0) return a64;
        return std.math.gcd(a64, b64);
    }
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/// Arbitrary-precision signed integer with zero-allocation inline `i128` fast path.
/// Invariant: `.small` strictly holds values in `[minInt(i128) + 1, maxInt(i128)]`,
/// so negation and `@abs` NEVER overflow on `.small`.
pub const BigInt = union(enum) {
    small: i128,
    big: Managed,

    pub const zero: BigInt = .{ .small = 0 };
    pub const one: BigInt = .{ .small = 1 };
    pub const neg_one: BigInt = .{ .small = -1 };

    pub fn deinit(self: *BigInt) void {
        switch (self.*) {
            .small => {},
            .big => |*m| m.deinit(),
        }
        self.* = zero;
    }

    pub fn clone(self: *const BigInt, allocator: Allocator) Allocator.Error!BigInt {
        return switch (self.*) {
            .small => |v| .{ .small = v },
            .big => |m| .{ .big = try m.cloneWithDifferentAllocator(allocator) },
        };
    }

    pub fn fromInt(allocator: Allocator, v: i128) Allocator.Error!BigInt {
        if (v >= small_min) return .{ .small = v };
        return .{ .big = try Managed.initSet(allocator, v) };
    }

    pub fn fromI256(allocator: Allocator, v: i256) Allocator.Error!BigInt {
        if (v >= small_min and v <= small_max) {
            return .{ .small = @intCast(v) };
        }
        return .{ .big = try Managed.initSet(allocator, v) };
    }

    pub fn fromManagedOwned(m_in: Managed) BigInt {
        var m = m_in;
        if (m.toInt(i128)) |v| {
            if (v >= small_min) {
                m.deinit();
                return .{ .small = v };
            }
        } else |_| {}
        return .{ .big = m };
    }

    pub fn toManaged(self: *const BigInt, allocator: Allocator) Allocator.Error!Managed {
        return switch (self.*) {
            .small => |v| Managed.initSet(allocator, v),
            .big => |m| m.cloneWithDifferentAllocator(allocator),
        };
    }

    pub inline fn isZero(self: *const BigInt) bool {
        return switch (self.*) {
            .small => |v| v == 0,
            .big => |m| m.eqlZero(),
        };
    }

    pub inline fn isOne(self: *const BigInt) bool {
        return switch (self.*) {
            .small => |v| v == 1,
            .big => |m| m.toConst().orderAgainstScalar(@as(i64, 1)) == .eq,
        };
    }

    pub inline fn sign(self: *const BigInt) i2 {
        return switch (self.*) {
            .small => |v| if (v > 0) 1 else if (v < 0) -1 else 0,
            .big => |m| if (m.eqlZero()) 0 else if (m.isPositive()) 1 else -1,
        };
    }

    pub inline fn isNeg(self: *const BigInt) bool {
        return self.sign() < 0;
    }

    pub inline fn isPos(self: *const BigInt) bool {
        return self.sign() > 0;
    }

    pub fn bitCountAbs(self: *const BigInt) usize {
        return switch (self.*) {
            .small => |v| blk: {
                const av: u128 = @abs(v);
                if (av == 0) break :blk 0;
                break :blk 128 - @clz(av);
            },
            .big => |m| m.bitCountAbs(),
        };
    }

    pub fn order(a: *const BigInt, b: *const BigInt) std.math.Order {
        switch (a.*) {
            .small => |va| switch (b.*) {
                .small => |vb| return std.math.order(va, vb),
                .big => |mb| return mb.toConst().orderAgainstScalar(va).invert(),
            },
            .big => |ma| switch (b.*) {
                .small => |vb| return ma.toConst().orderAgainstScalar(vb),
                .big => |mb| return ma.order(mb),
            },
        }
    }

    pub fn eql(a: *const BigInt, b: *const BigInt) bool {
        return order(a, b) == .eq;
    }

    pub fn neg(self: *const BigInt, allocator: Allocator) Allocator.Error!BigInt {
        switch (self.*) {
            .small => |v| return .{ .small = -v },
            .big => |m| {
                var c = try m.cloneWithDifferentAllocator(allocator);
                c.negate();
                return fromManagedOwned(c);
            },
        }
    }

    pub fn negateInPlace(self: *BigInt) void {
        switch (self.*) {
            .small => |*v| v.* = -v.*,
            .big => |*m| m.negate(),
        }
    }

    pub fn abs(self: *const BigInt, allocator: Allocator) Allocator.Error!BigInt {
        if (!self.isNeg()) return self.clone(allocator);
        return self.neg(allocator);
    }

    pub fn add(allocator: Allocator, a: *const BigInt, b: *const BigInt) Allocator.Error!BigInt {
        if (a.* == .small and b.* == .small) {
            const r = @addWithOverflow(a.small, b.small);
            if (r[1] == 0 and r[0] >= small_min) return .{ .small = r[0] };
            return fromI256(allocator, @as(i256, a.small) + @as(i256, b.small));
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        var mb = try b.toManaged(allocator);
        defer mb.deinit();
        var out = try Managed.init(allocator);
        errdefer out.deinit();
        try out.add(&ma, &mb);
        return fromManagedOwned(out);
    }

    pub fn sub(allocator: Allocator, a: *const BigInt, b: *const BigInt) Allocator.Error!BigInt {
        if (a.* == .small and b.* == .small) {
            const r = @subWithOverflow(a.small, b.small);
            if (r[1] == 0 and r[0] >= small_min) return .{ .small = r[0] };
            return fromI256(allocator, @as(i256, a.small) - @as(i256, b.small));
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        var mb = try b.toManaged(allocator);
        defer mb.deinit();
        var out = try Managed.init(allocator);
        errdefer out.deinit();
        try out.sub(&ma, &mb);
        return fromManagedOwned(out);
    }

    pub fn mul(allocator: Allocator, a: *const BigInt, b: *const BigInt) Allocator.Error!BigInt {
        if (a.isZero() or b.isZero()) return zero;
        if (a.* == .small and b.* == .small) {
            const r = @mulWithOverflow(a.small, b.small);
            if (r[1] == 0 and r[0] >= small_min) return .{ .small = r[0] };
            return fromI256(allocator, @as(i256, a.small) * @as(i256, b.small));
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        var mb = try b.toManaged(allocator);
        defer mb.deinit();
        var out = try Managed.init(allocator);
        errdefer out.deinit();
        try out.mul(&ma, &mb);
        return fromManagedOwned(out);
    }

    pub fn divFloor(allocator: Allocator, a: *const BigInt, b: *const BigInt) Allocator.Error!struct { q: BigInt, r: BigInt } {
        std.debug.assert(!b.isZero());
        if (a.* == .small and b.* == .small) {
            const q = @divFloor(a.small, b.small);
            const rem = @mod(a.small, b.small);
            if (q >= small_min and rem >= small_min) {
                return .{ .q = .{ .small = q }, .r = .{ .small = rem } };
            }
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        var mb = try b.toManaged(allocator);
        defer mb.deinit();
        var mq = try Managed.init(allocator);
        errdefer mq.deinit();
        var mr = try Managed.init(allocator);
        errdefer mr.deinit();
        try mq.divFloor(&mr, &ma, &mb);
        return .{ .q = fromManagedOwned(mq), .r = fromManagedOwned(mr) };
    }

    pub fn divExact(allocator: Allocator, a: *const BigInt, b: *const BigInt) Allocator.Error!BigInt {
        std.debug.assert(!b.isZero());
        if (b.isOne()) return a.clone(allocator);
        if (a.* == .small and b.* == .small) {
            const q = @divExact(a.small, b.small);
            if (q >= small_min) return .{ .small = q };
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        var mb = try b.toManaged(allocator);
        defer mb.deinit();
        var mq = try Managed.init(allocator);
        errdefer mq.deinit();
        var mr = try Managed.init(allocator);
        defer mr.deinit();
        try mq.divTrunc(&mr, &ma, &mb);
        std.debug.assert(mr.eqlZero());
        return fromManagedOwned(mq);
    }

    pub fn gcd(allocator: Allocator, a: *const BigInt, b: *const BigInt) Allocator.Error!BigInt {
        if (a.isZero()) return b.abs(allocator);
        if (b.isZero()) return a.abs(allocator);
        if (a.* == .small and b.* == .small) {
            const ga = gcdU256(@abs(a.small), @abs(b.small));
            return .{ .small = @intCast(ga) };
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        ma.abs();
        var mb = try b.toManaged(allocator);
        defer mb.deinit();
        mb.abs();
        var mg = try Managed.init(allocator);
        errdefer mg.deinit();
        try mg.gcd(&ma, &mb);
        return fromManagedOwned(mg);
    }

    pub fn shiftLeft(allocator: Allocator, a: *const BigInt, bits: usize) Allocator.Error!BigInt {
        if (a.isZero() or bits == 0) return a.clone(allocator);
        if (a.* == .small and bits < 127) {
            const av: u128 = @abs(a.small);
            const clz = @clz(av);
            if (bits < clz) {
                const mag: u128 = av << @intCast(bits);
                if (mag <= @as(u128, @intCast(small_max))) {
                    const signed: i128 = @intCast(mag);
                    return .{ .small = if (a.small < 0) -signed else signed };
                }
            }
        }
        var ma = try a.toManaged(allocator);
        defer ma.deinit();
        var out = try Managed.init(allocator);
        errdefer out.deinit();
        try out.shiftLeft(&ma, bits);
        return fromManagedOwned(out);
    }

    pub fn powU32(allocator: Allocator, base: *const BigInt, exp: u32) Allocator.Error!BigInt {
        if (exp == 0) return one;
        if (exp == 1) return base.clone(allocator);
        if (base.isZero()) return zero;
        var mb = try base.toManaged(allocator);
        defer mb.deinit();
        var out = try Managed.init(allocator);
        errdefer out.deinit();
        try out.pow(&mb, exp);
        return fromManagedOwned(out);
    }

    pub fn parseDecimal(allocator: Allocator, text: []const u8) error{ InvalidNumber, OutOfMemory }!BigInt {
        if (text.len == 0) return error.InvalidNumber;
        var norm = text;
        if (norm[0] == '+') {
            norm = norm[1..];
            if (norm.len == 0 or norm[0] < '0' or norm[0] > '9') return error.InvalidNumber;
        } else if (norm[0] == '-') {
            if (norm.len < 2 or norm[1] < '0' or norm[1] > '9') return error.InvalidNumber;
        }
        if (std.fmt.parseInt(i128, norm, 10)) |v| {
            return fromInt(allocator, v);
        } else |_| {}
        var m = try Managed.init(allocator);
        errdefer m.deinit();
        m.setString(10, norm) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.InvalidNumber,
        };
        return fromManagedOwned(m);
    }

    pub fn toString(self: *const BigInt, allocator: Allocator) Allocator.Error![]u8 {
        return switch (self.*) {
            .small => |v| std.fmt.allocPrint(allocator, "{d}", .{v}),
            .big => |m| m.toString(allocator, 10, .lower) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.InvalidBase => unreachable,
            },
        };
    }

    pub fn toF64Approx(self: *const BigInt) f64 {
        return switch (self.*) {
            .small => |v| @floatFromInt(v),
            .big => |m| m.toFloat(f64, .nearest_even)[0],
        };
    }
};

/// Exact reduced arbitrary-precision rational `num / den` (`den > 0`, `gcd(|num|, den) == 1`).
pub const BigRat = struct {
    num: BigInt = BigInt.zero,
    den: BigInt = BigInt.one,

    pub const zero: BigRat = .{ .num = BigInt.zero, .den = BigInt.one };
    pub const one: BigRat = .{ .num = BigInt.one, .den = BigInt.one };
    pub const neg_one: BigRat = .{ .num = BigInt.neg_one, .den = BigInt.one };

    pub fn deinit(self: *BigRat) void {
        self.num.deinit();
        self.den.deinit();
        self.* = zero;
    }

    pub fn clone(self: *const BigRat, allocator: Allocator) Allocator.Error!BigRat {
        var n = try self.num.clone(allocator);
        errdefer n.deinit();
        const d = try self.den.clone(allocator);
        return .{ .num = n, .den = d };
    }

    pub fn fromInt(allocator: Allocator, v: i128) Allocator.Error!BigRat {
        return .{ .num = try BigInt.fromInt(allocator, v), .den = BigInt.one };
    }

    pub fn fromSmallInt(v: i128) BigRat {
        std.debug.assert(v >= small_min);
        return .{ .num = .{ .small = v }, .den = BigInt.one };
    }

    pub fn fromRatio(allocator: Allocator, n_in: i256, d_in: i256) Allocator.Error!BigRat {
        std.debug.assert(d_in != 0);
        if (n_in == 0) return zero;
        var n = n_in;
        var d = d_in;
        if (d < 0) {
            n = -n;
            d = -d;
        }
        if (d == 1) {
            return .{ .num = try BigInt.fromI256(allocator, n), .den = BigInt.one };
        }
        const an: u256 = if (n < 0) @intCast(-n) else @intCast(n);
        const ad: u256 = @intCast(d);
        const g = gcdU256(an, ad);
        const rn = @divExact(n, @as(i256, @intCast(g)));
        const rd = @divExact(d, @as(i256, @intCast(g)));
        var bn = try BigInt.fromI256(allocator, rn);
        errdefer bn.deinit();
        const bd = try BigInt.fromI256(allocator, rd);
        return .{ .num = bn, .den = bd };
    }

    /// Takes ownership of `num_in` and `den_in` (`den_in != 0`), normalizes sign & reduces by GCD!
    pub fn fromBigIntsOwned(allocator: Allocator, num_in: BigInt, den_in: BigInt) Allocator.Error!BigRat {
        var n = num_in;
        var d = den_in;
        errdefer n.deinit();
        errdefer d.deinit();
        std.debug.assert(!d.isZero());
        if (n.isZero()) {
            n.deinit();
            d.deinit();
            return zero;
        }
        if (d.isNeg()) {
            n.negateInPlace();
            d.negateInPlace();
        }
        if (d.isOne()) {
            return .{ .num = n, .den = d };
        }
        var g = try BigInt.gcd(allocator, &n, &d);
        defer g.deinit();
        if (g.isOne()) {
            return .{ .num = n, .den = d };
        }
        var rn = try BigInt.divExact(allocator, &n, &g);
        errdefer rn.deinit();
        const rd = try BigInt.divExact(allocator, &d, &g);
        n.deinit();
        d.deinit();
        return .{ .num = rn, .den = rd };
    }

    /// Exact lossless IEEE-754 binary64 -> dyadic rational `m * 2^e`!
    pub fn fromF64Exact(allocator: Allocator, x: f64) error{ NonFinite, OutOfMemory }!BigRat {
        if (!std.math.isFinite(x)) return error.NonFinite;
        if (x == 0.0) return zero;
        const bits: u64 = @bitCast(x);
        const is_neg = (bits >> 63) != 0;
        const raw_exp: u11 = @truncate(bits >> 52);
        const mant_frac: u52 = @truncate(bits);
        var m: u64 = undefined;
        var exp2: i32 = undefined;
        if (raw_exp == 0) {
            m = mant_frac;
            exp2 = -1074;
        } else {
            m = (@as(u64, 1) << 52) | mant_frac;
            exp2 = @as(i32, raw_exp) - 1023 - 52;
        }
        const tz: u6 = @intCast(@ctz(m));
        m >>= tz;
        exp2 += @as(i32, tz);

        var num_base: BigInt = .{ .small = if (is_neg) -@as(i128, @intCast(m)) else @as(i128, @intCast(m)) };
        if (exp2 >= 0) {
            const shifted = try BigInt.shiftLeft(allocator, &num_base, @intCast(exp2));
            return .{ .num = shifted, .den = BigInt.one };
        }
        // `m` is odd and denominator is `2^(-exp2)`, so `gcd(|m|, 2^(-exp2)) == 1` automatically!
        const one_b = BigInt.one;
        const den = try BigInt.shiftLeft(allocator, &one_b, @intCast(-exp2));
        return .{ .num = num_base, .den = den };
    }

    /// Exact decimal or scientific-notation string (`"0.1"`, `"524288.0"`, `"-12.345"`, `"42"`,
    /// `"1.0e-400"`, `"1e-17"`, `"-2.5e350"`, `"+1.25E+10"`) -> reduced arbitrary-precision `BigRat`
    /// with ZERO lossy `f64` intermediate conversion!
    pub fn parseDecimal(allocator: Allocator, text: []const u8) error{ InvalidNumber, OutOfMemory }!BigRat {
        if (text.len == 0) return error.InvalidNumber;
        var s = text;
        var is_neg = false;
        if (s[0] == '-') {
            is_neg = true;
            s = s[1..];
        } else if (s[0] == '+') {
            s = s[1..];
        }
        if (s.len == 0) return error.InvalidNumber;

        var mantissa = s;
        var exp10: i64 = 0;
        if (std.mem.indexOfAny(u8, s, "eE")) |e_idx| {
            mantissa = s[0..e_idx];
            var exp_s = s[e_idx + 1 ..];
            if (exp_s.len == 0) return error.InvalidNumber;
            var exp_neg = false;
            if (exp_s[0] == '-') {
                exp_neg = true;
                exp_s = exp_s[1..];
            } else if (exp_s[0] == '+') {
                exp_s = exp_s[1..];
            }
            if (exp_s.len == 0) return error.InvalidNumber;
            var exp_mag: i64 = 0;
            const max_exp_mag: i64 = 1_000_000;
            for (exp_s) |ch| {
                if (ch < '0' or ch > '9') return error.InvalidNumber;
                if (exp_mag <= max_exp_mag) {
                    exp_mag = exp_mag * 10 + @as(i64, ch - '0');
                }
            }
            exp10 = if (exp_neg) -exp_mag else exp_mag;
        }
        if (mantissa.len == 0) return error.InvalidNumber;

        const int_part: []const u8, const frac_part: []const u8 = if (std.mem.indexOfScalar(u8, mantissa, '.')) |dot|
            .{ mantissa[0..dot], mantissa[dot + 1 ..] }
        else
            .{ mantissa, "" };

        if (int_part.len == 0 and frac_part.len == 0) return error.InvalidNumber;
        for (int_part) |ch| if (ch < '0' or ch > '9') return error.InvalidNumber;
        for (frac_part) |ch| if (ch < '0' or ch > '9') return error.InvalidNumber;

        // Locate significant non-zero digit span `[first_nz .. last_nz]` across `int_part ++ frac_part`:
        const total_d = int_part.len + frac_part.len;
        var first_nz: ?usize = null;
        var last_nz: usize = 0;
        for (0..total_d) |idx| {
            const ch = if (idx < int_part.len) int_part[idx] else frac_part[idx - int_part.len];
            if (ch != '0') {
                if (first_nz == null) first_nz = idx;
                last_nz = idx;
            }
        }
        const f_nz = first_nz orelse return zero;

        const sig_len = last_nz - f_nz + 1;
        const tz = (total_d - 1) - last_nz;
        const net_exp: i64 = exp10 - @as(i64, @intCast(frac_part.len)) + @as(i64, @intCast(tz));
        const max_abs_net_exp: i64 = 100_000;
        if (net_exp > max_abs_net_exp or net_exp < -max_abs_net_exp) return error.InvalidNumber;

        const buf = try allocator.alloc(u8, sig_len + @as(usize, @intFromBool(is_neg)));
        defer allocator.free(buf);
        var pos: usize = 0;
        if (is_neg) {
            buf[pos] = '-';
            pos += 1;
        }
        var idx = f_nz;
        while (idx <= last_nz) : (idx += 1) {
            buf[pos] = if (idx < int_part.len) int_part[idx] else frac_part[idx - int_part.len];
            pos += 1;
        }

        var num = try BigInt.parseDecimal(allocator, buf);
        if (num.isZero()) {
            num.deinit();
            return zero;
        }
        if (net_exp == 0) {
            return .{ .num = num, .den = BigInt.one };
        }
        const ten: BigInt = .{ .small = 10 };
        if (net_exp > 0) {
            errdefer num.deinit();
            var p10 = try BigInt.powU32(allocator, &ten, @intCast(net_exp));
            defer p10.deinit();
            const scaled = try BigInt.mul(allocator, &num, &p10);
            num.deinit();
            return .{ .num = scaled, .den = BigInt.one };
        }
        const den = BigInt.powU32(allocator, &ten, @intCast(-net_exp)) catch |err| {
            num.deinit();
            return err;
        };
        return fromBigIntsOwned(allocator, num, den);
    }

    pub inline fn isZero(self: *const BigRat) bool {
        return self.num.isZero();
    }

    pub inline fn isOne(self: *const BigRat) bool {
        return self.num.isOne() and self.den.isOne();
    }

    pub inline fn isInt(self: *const BigRat) bool {
        return self.den.isOne();
    }

    pub inline fn sign(self: *const BigRat) i2 {
        return self.num.sign();
    }

    pub inline fn isNeg(self: *const BigRat) bool {
        return self.num.isNeg();
    }

    pub inline fn isPos(self: *const BigRat) bool {
        return self.num.isPos();
    }

    pub fn neg(self: *const BigRat, allocator: Allocator) Allocator.Error!BigRat {
        var n = try self.num.neg(allocator);
        errdefer n.deinit();
        const d = try self.den.clone(allocator);
        return .{ .num = n, .den = d };
    }

    pub fn negateInPlace(self: *BigRat) void {
        self.num.negateInPlace();
    }

    pub fn abs(self: *const BigRat, allocator: Allocator) Allocator.Error!BigRat {
        if (!self.isNeg()) return self.clone(allocator);
        return self.neg(allocator);
    }

    pub fn inv(self: *const BigRat, allocator: Allocator) Allocator.Error!BigRat {
        std.debug.assert(!self.isZero());
        var n = try self.den.clone(allocator);
        errdefer n.deinit();
        var d = try self.num.clone(allocator);
        errdefer d.deinit();
        if (d.isNeg()) {
            n.negateInPlace();
            d.negateInPlace();
        }
        return .{ .num = n, .den = d };
    }

    pub fn order(allocator: Allocator, a: *const BigRat, b: *const BigRat) Allocator.Error!std.math.Order {
        const sa = a.sign();
        const sb = b.sign();
        if (sa != sb) return std.math.order(sa, sb);
        if (sa == 0) return .eq;
        if (a.den.isOne() and b.den.isOne()) return BigInt.order(&a.num, &b.num);
        if (a.num == .small and a.den == .small and b.num == .small and b.den == .small) {
            const lhs: i256 = @as(i256, a.num.small) * @as(i256, b.den.small);
            const rhs: i256 = @as(i256, b.num.small) * @as(i256, a.den.small);
            return std.math.order(lhs, rhs);
        }
        var lhs = try BigInt.mul(allocator, &a.num, &b.den);
        defer lhs.deinit();
        var rhs = try BigInt.mul(allocator, &b.num, &a.den);
        defer rhs.deinit();
        return BigInt.order(&lhs, &rhs);
    }

    pub fn eql(a: *const BigRat, b: *const BigRat) bool {
        return BigInt.eql(&a.num, &b.num) and BigInt.eql(&a.den, &b.den);
    }

    pub fn add(allocator: Allocator, a: *const BigRat, b: *const BigRat) Allocator.Error!BigRat {
        if (a.isZero()) return b.clone(allocator);
        if (b.isZero()) return a.clone(allocator);
        if (a.den.isOne() and b.den.isOne()) {
            return .{ .num = try BigInt.add(allocator, &a.num, &b.num), .den = BigInt.one };
        }
        if (a.num == .small and a.den == .small and b.num == .small and b.den == .small) {
            const p1: i256 = @as(i256, a.num.small) * @as(i256, b.den.small);
            const p2: i256 = @as(i256, b.num.small) * @as(i256, a.den.small);
            const sum_r = @addWithOverflow(p1, p2);
            if (sum_r[1] == 0) {
                const den: i256 = @as(i256, a.den.small) * @as(i256, b.den.small);
                return fromRatio(allocator, sum_r[0], den);
            }
        }
        var t1 = try BigInt.mul(allocator, &a.num, &b.den);
        defer t1.deinit();
        var t2 = try BigInt.mul(allocator, &b.num, &a.den);
        defer t2.deinit();
        var n = try BigInt.add(allocator, &t1, &t2);
        const d = BigInt.mul(allocator, &a.den, &b.den) catch |err| {
            n.deinit();
            return err;
        };
        return fromBigIntsOwned(allocator, n, d);
    }

    pub fn sub(allocator: Allocator, a: *const BigRat, b: *const BigRat) Allocator.Error!BigRat {
        if (b.isZero()) return a.clone(allocator);
        if (a.isZero()) return b.neg(allocator);
        if (a.den.isOne() and b.den.isOne()) {
            return .{ .num = try BigInt.sub(allocator, &a.num, &b.num), .den = BigInt.one };
        }
        if (a.num == .small and a.den == .small and b.num == .small and b.den == .small) {
            const p1: i256 = @as(i256, a.num.small) * @as(i256, b.den.small);
            const p2: i256 = @as(i256, b.num.small) * @as(i256, a.den.small);
            const diff_r = @subWithOverflow(p1, p2);
            if (diff_r[1] == 0) {
                const den: i256 = @as(i256, a.den.small) * @as(i256, b.den.small);
                return fromRatio(allocator, diff_r[0], den);
            }
        }
        var t1 = try BigInt.mul(allocator, &a.num, &b.den);
        defer t1.deinit();
        var t2 = try BigInt.mul(allocator, &b.num, &a.den);
        defer t2.deinit();
        var n = try BigInt.sub(allocator, &t1, &t2);
        const d = BigInt.mul(allocator, &a.den, &b.den) catch |err| {
            n.deinit();
            return err;
        };
        return fromBigIntsOwned(allocator, n, d);
    }

    pub fn mul(allocator: Allocator, a: *const BigRat, b: *const BigRat) Allocator.Error!BigRat {
        if (a.isZero() or b.isZero()) return zero;
        if (a.isOne()) return b.clone(allocator);
        if (b.isOne()) return a.clone(allocator);
        if (a.den.isOne() and b.den.isOne()) {
            return .{ .num = try BigInt.mul(allocator, &a.num, &b.num), .den = BigInt.one };
        }
        if (a.num == .small and a.den == .small and b.num == .small and b.den == .small) {
            const n: i256 = @as(i256, a.num.small) * @as(i256, b.num.small);
            const d: i256 = @as(i256, a.den.small) * @as(i256, b.den.small);
            return fromRatio(allocator, n, d);
        }
        // Cross-cancel GCDs first so intermediate products stay minimal!
        var g1 = try BigInt.gcd(allocator, &a.num, &b.den);
        defer g1.deinit();
        var g2 = try BigInt.gcd(allocator, &b.num, &a.den);
        defer g2.deinit();
        var an = try BigInt.divExact(allocator, &a.num, &g1);
        defer an.deinit();
        var bd = try BigInt.divExact(allocator, &b.den, &g1);
        defer bd.deinit();
        var bn = try BigInt.divExact(allocator, &b.num, &g2);
        defer bn.deinit();
        var ad = try BigInt.divExact(allocator, &a.den, &g2);
        defer ad.deinit();
        var n = try BigInt.mul(allocator, &an, &bn);
        errdefer n.deinit();
        const d = try BigInt.mul(allocator, &ad, &bd);
        return .{ .num = n, .den = d };
    }

    pub fn div(allocator: Allocator, a: *const BigRat, b: *const BigRat) Allocator.Error!BigRat {
        std.debug.assert(!b.isZero());
        if (a.isZero()) return zero;
        if (b.isOne()) return a.clone(allocator);
        var binv = try b.inv(allocator);
        defer binv.deinit();
        return mul(allocator, a, &binv);
    }

    pub fn floor(self: *const BigRat, allocator: Allocator) Allocator.Error!BigInt {
        if (self.den.isOne()) return self.num.clone(allocator);
        var qr = try BigInt.divFloor(allocator, &self.num, &self.den);
        qr.r.deinit();
        return qr.q;
    }

    pub fn ceil(self: *const BigRat, allocator: Allocator) Allocator.Error!BigInt {
        if (self.den.isOne()) return self.num.clone(allocator);
        var qr = try BigInt.divFloor(allocator, &self.num, &self.den);
        defer qr.r.deinit();
        if (qr.r.isZero()) return qr.q;
        defer qr.q.deinit();
        const one_b = BigInt.one;
        return BigInt.add(allocator, &qr.q, &one_b);
    }

    /// Exact fractional part `self - floor(self) in [0, 1)`.
    pub fn frac(self: *const BigRat, allocator: Allocator) Allocator.Error!BigRat {
        if (self.den.isOne()) return zero;
        var qr = try BigInt.divFloor(allocator, &self.num, &self.den);
        qr.q.deinit();
        const d = self.den.clone(allocator) catch |err| {
            qr.r.deinit();
            return err;
        };
        return fromBigIntsOwned(allocator, qr.r, d);
    }

    /// Overflow-safe floating-point approximation (handles arbitrarily large bit counts via exponent scaling).
    pub fn toF64Approx(self: *const BigRat) f64 {
        if (self.isZero()) return 0.0;
        const n_bits = self.num.bitCountAbs();
        const d_bits = self.den.bitCountAbs();
        if (n_bits <= 1000 and d_bits <= 1000) {
            const nf = self.num.toF64Approx();
            const df = self.den.toF64Approx();
            if (std.math.isFinite(nf) and std.math.isFinite(df) and df != 0.0) {
                return nf / df;
            }
        }
        // Scale by `2^k` so `|num / den| * 2^(-k)` is near `1.0`, then apply `ldexp`:
        const exp_diff: i64 = @as(i64, @intCast(n_bits)) - @as(i64, @intCast(d_bits));
        if (exp_diff > 1025) return if (self.isNeg()) -std.math.inf(f64) else std.math.inf(f64);
        if (exp_diff < -1080) return 0.0;
        // Extract top 53 bits of `num` and `den` directly from `Managed` limbs:
        const topBits = struct {
            fn get(bi: *const BigInt) f64 {
                switch (bi.*) {
                    .small => |v| {
                        const av: u128 = @abs(v);
                        const b = 128 - @clz(av);
                        const shift: u7 = if (b > 53) @intCast(b - 53) else 0;
                        const mant: f64 = @floatFromInt(av >> shift);
                        return std.math.ldexp(mant, -@as(i32, @intCast(b - shift)));
                    },
                    .big => |m| {
                        const c = m.toConst();
                        const limbs = c.limbs;
                        const len = limbs.len;
                        if (len == 0) return 0.0;
                        const top = limbs[len - 1];
                        const lb = @bitSizeOf(std.math.big.Limb);
                        const top_bits: usize = lb - @clz(top);
                        var acc: f64 = @floatFromInt(top);
                        if (len >= 2) {
                            const prev: f64 = @floatFromInt(limbs[len - 2]);
                            acc = acc * @as(f64, @floatFromInt(@as(u128, 1) << lb)) + prev;
                            return std.math.ldexp(acc, -@as(i32, @intCast(top_bits + lb)));
                        }
                        return std.math.ldexp(acc, -@as(i32, @intCast(top_bits)));
                    },
                }
            }
        }.get;
        const mn = topBits(&self.num);
        const md = topBits(&self.den);
        const scaled = std.math.ldexp(mn / md, @intCast(exp_diff));
        return if (self.isNeg()) -scaled else scaled;
    }

    fn fromFiniteF64Exact(allocator: Allocator, x: f64) Allocator.Error!BigRat {
        std.debug.assert(std.math.isFinite(x));
        return fromF64Exact(allocator, x) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.NonFinite => unreachable,
        };
    }

    /// Rigorous outward-rounded `RealInterval` enclosure `[lo, hi]` provably containing `self` (`lo <= self <= hi`)!
    /// Handles exact zero, overflow (`|self| > floatMax(f64)`), subnormal underflow (`0 < |self| < floatTrueMin(f64)`),
    /// and multi-rounding deviations of `toF64Approx()` via exact `BigRat` comparisons (propagating `error.OutOfMemory` cleanly).
    pub fn toRealInterval(self: *const BigRat, allocator: Allocator) Allocator.Error!transcendental.RealInterval {
        if (self.isZero()) return transcendental.RealInterval.exact(0.0);

        const fmax = std.math.floatMax(f64);
        var x0 = self.toF64Approx();
        if (!std.math.isFinite(x0)) {
            const bound: f64 = if (self.isNeg()) -fmax else fmax;
            var exact_bound = try fromFiniteF64Exact(allocator, bound);
            defer exact_bound.deinit();
            const bcmp = try order(allocator, self, &exact_bound);
            if (!self.isNeg()) {
                if (bcmp == .eq) return transcendental.RealInterval.exact(fmax);
                if (bcmp == .gt) return transcendental.RealInterval.init(fmax, std.math.inf(f64));
                x0 = fmax;
            } else {
                if (bcmp == .eq) return transcendental.RealInterval.exact(-fmax);
                if (bcmp == .lt) return transcendental.RealInterval.init(-std.math.inf(f64), -fmax);
                x0 = -fmax;
            }
        }
        if (x0 == 0.0) x0 = 0.0; // canonicalize -0.0

        var exact_x0 = try fromFiniteF64Exact(allocator, x0);
        const cmp0 = order(allocator, &exact_x0, self) catch |err| {
            exact_x0.deinit();
            return err;
        };
        exact_x0.deinit();

        switch (cmp0) {
            .eq => return transcendental.RealInterval.exact(x0),
            .lt => {
                // `x0 < self`: step adjacent binary64 floats upward until `hi >= self`.
                var lo = x0;
                var steps: u32 = 0;
                while (steps < 32) : (steps += 1) {
                    const hi = transcendental.nextUp(lo);
                    if (!std.math.isFinite(hi)) {
                        return transcendental.RealInterval.init(lo, std.math.inf(f64));
                    }
                    var exact_hi = try fromFiniteF64Exact(allocator, hi);
                    const c = order(allocator, &exact_hi, self) catch |err| {
                        exact_hi.deinit();
                        return err;
                    };
                    exact_hi.deinit();
                    switch (c) {
                        .eq => return transcendental.RealInterval.exact(hi),
                        .gt => return transcendental.RealInterval.init(lo, hi),
                        .lt => lo = hi,
                    }
                }
            },
            .gt => {
                // `x0 > self`: step adjacent binary64 floats downward until `lo <= self`.
                var hi = x0;
                var steps: u32 = 0;
                while (steps < 32) : (steps += 1) {
                    const lo = transcendental.nextDown(hi);
                    if (!std.math.isFinite(lo)) {
                        return transcendental.RealInterval.init(-std.math.inf(f64), hi);
                    }
                    var exact_lo = try fromFiniteF64Exact(allocator, lo);
                    const c = order(allocator, &exact_lo, self) catch |err| {
                        exact_lo.deinit();
                        return err;
                    };
                    exact_lo.deinit();
                    switch (c) {
                        .eq => return transcendental.RealInterval.exact(lo),
                        .lt => return transcendental.RealInterval.init(lo, hi),
                        .gt => hi = lo,
                    }
                }
            },
        }

        // Exact O(64)-step binary search fallback over all finite IEEE-754 binary64 magnitudes `[0, floatMax]`:
        var mag = try self.abs(allocator);
        defer mag.deinit();
        var exact_max = try fromFiniteF64Exact(allocator, fmax);
        const cmp_max = order(allocator, &mag, &exact_max) catch |err| {
            exact_max.deinit();
            return err;
        };
        exact_max.deinit();
        if (cmp_max == .gt) {
            return if (self.isNeg())
                transcendental.RealInterval.init(-std.math.inf(f64), -fmax)
            else
                transcendental.RealInterval.init(fmax, std.math.inf(f64));
        }
        if (cmp_max == .eq) {
            return transcendental.RealInterval.exact(if (self.isNeg()) -fmax else fmax);
        }
        var lo_bits: u64 = 0;
        var hi_bits: u64 = @bitCast(fmax);
        while (hi_bits - lo_bits > 1) {
            const mid_bits = lo_bits + ((hi_bits - lo_bits) >> 1);
            const mid_f: f64 = @bitCast(mid_bits);
            var exact_mid = try fromFiniteF64Exact(allocator, mid_f);
            const cm = order(allocator, &exact_mid, &mag) catch |err| {
                exact_mid.deinit();
                return err;
            };
            exact_mid.deinit();
            switch (cm) {
                .eq => return transcendental.RealInterval.exact(if (self.isNeg()) -mid_f else mid_f),
                .lt => lo_bits = mid_bits,
                .gt => hi_bits = mid_bits,
            }
        }
        const lo_f: f64 = @bitCast(lo_bits);
        const hi_f: f64 = @bitCast(hi_bits);
        return if (self.isNeg())
            transcendental.RealInterval.init(-hi_f, -lo_f)
        else
            transcendental.RealInterval.init(lo_f, hi_f);
    }

    pub fn writeSmtlib(self: *const BigRat, allocator: Allocator, writer: anytype) !void {
        if (self.isZero()) {
            try writer.writeAll("0.0");
            return;
        }
        var an = try self.num.abs(allocator);
        defer an.deinit();
        const ns = try an.toString(allocator);
        defer allocator.free(ns);
        if (self.den.isOne()) {
            if (self.isNeg()) {
                try writer.print("(- {s}.0)", .{ns});
            } else {
                try writer.print("{s}.0", .{ns});
            }
            return;
        }
        const ds = try self.den.toString(allocator);
        defer allocator.free(ds);
        if (self.isNeg()) {
            try writer.print("(- (/ {s}.0 {s}.0))", .{ ns, ds });
        } else {
            try writer.print("(/ {s}.0 {s}.0)", .{ ns, ds });
        }
    }
};

/// Infinitesimal rational `q + eps * delta` (`delta > 0` infinitesimally small).
pub const DeltaRat = struct {
    q: BigRat = BigRat.zero,
    eps: BigRat = BigRat.zero,

    pub const zero: DeltaRat = .{ .q = BigRat.zero, .eps = BigRat.zero };

    pub fn deinit(self: *DeltaRat) void {
        self.q.deinit();
        self.eps.deinit();
        self.* = zero;
    }

    pub fn clone(self: *const DeltaRat, allocator: Allocator) Allocator.Error!DeltaRat {
        var q = try self.q.clone(allocator);
        errdefer q.deinit();
        const e = try self.eps.clone(allocator);
        return .{ .q = q, .eps = e };
    }

    pub fn order(allocator: Allocator, a: *const DeltaRat, b: *const DeltaRat) Allocator.Error!std.math.Order {
        const cq = try BigRat.order(allocator, &a.q, &b.q);
        if (cq != .eq) return cq;
        return BigRat.order(allocator, &a.eps, &b.eps);
    }

    pub fn sub(allocator: Allocator, a: *const DeltaRat, b: *const DeltaRat) Allocator.Error!DeltaRat {
        var q = try BigRat.sub(allocator, &a.q, &b.q);
        errdefer q.deinit();
        const e = try BigRat.sub(allocator, &a.eps, &b.eps);
        return .{ .q = q, .eps = e };
    }

    pub fn addMulScalar(allocator: Allocator, a: *const DeltaRat, coeff: *const BigRat, b: *const DeltaRat) Allocator.Error!DeltaRat {
        var cq = try BigRat.mul(allocator, coeff, &b.q);
        defer cq.deinit();
        var ce = try BigRat.mul(allocator, coeff, &b.eps);
        defer ce.deinit();
        var q = try BigRat.add(allocator, &a.q, &cq);
        errdefer q.deinit();
        const e = try BigRat.add(allocator, &a.eps, &ce);
        return .{ .q = q, .eps = e };
    }

    pub fn divScalar(allocator: Allocator, a: *const DeltaRat, s: *const BigRat) Allocator.Error!DeltaRat {
        var q = try BigRat.div(allocator, &a.q, s);
        errdefer q.deinit();
        const e = try BigRat.div(allocator, &a.eps, s);
        return .{ .q = q, .eps = e };
    }
};

pub const Term = struct {
    var_id: u32,
    coeff: BigRat,

    pub fn deinit(self: *Term) void {
        self.coeff.deinit();
    }

    pub fn clone(self: *const Term, allocator: Allocator) Allocator.Error!Term {
        return .{ .var_id = self.var_id, .coeff = try self.coeff.clone(allocator) };
    }
};

/// Linear rational constraint `sum(terms) <= rhs` (when `strict == false`) or `sum(terms) < rhs` (when `strict == true`).
pub const Constraint = struct {
    terms: []Term,
    rhs: BigRat,
    strict: bool,

    pub fn deinit(self: *Constraint, allocator: Allocator) void {
        for (self.terms) |*t| t.deinit();
        if (self.terms.len > 0) allocator.free(self.terms);
        self.terms = &.{};
        self.rhs.deinit();
    }
};

pub const FarkasEntry = struct {
    constraint_idx: usize,
    coeff: BigRat, // strictly positive (`coeff > 0`)

    pub fn deinit(self: *FarkasEntry) void {
        self.coeff.deinit();
    }
};

pub const FarkasCertificate = struct {
    entries: []FarkasEntry = &.{},

    pub fn deinit(self: *FarkasCertificate, allocator: Allocator) void {
        for (self.entries) |*e| e.deinit();
        if (self.entries.len > 0) allocator.free(self.entries);
        self.entries = &.{};
    }
};

pub const PrimalWitness = struct {
    values: []BigRat = &.{},

    pub fn deinit(self: *PrimalWitness, allocator: Allocator) void {
        for (self.values) |*v| v.deinit();
        if (self.values.len > 0) allocator.free(self.values);
        self.values = &.{};
    }
};

pub const SolveResult = union(enum) {
    sat: PrimalWitness,
    unsat: FarkasCertificate,
    unknown,

    pub fn deinit(self: *SolveResult, allocator: Allocator) void {
        switch (self.*) {
            .sat => |*w| w.deinit(allocator),
            .unsat => |*f| f.deinit(allocator),
            .unknown => {},
        }
        self.* = .unknown;
    }
};

pub const MixedResult = union(enum) {
    sat: PrimalWitness,
    unsat,
    unknown,

    pub fn deinit(self: *MixedResult, allocator: Allocator) void {
        switch (self.*) {
            .sat => |*w| w.deinit(allocator),
            .unsat, .unknown => {},
        }
        self.* = .unknown;
    }
};

pub const MixedConfig = struct {
    max_root_gmi_rounds: u32 = 16,
    max_node_gmi_rounds: u32 = 2,
    max_node_gmi_depth: u32 = 6,
    max_branch_nodes: u32 = 1024,
    max_cuts_per_round: usize = 8,
    max_cut_coeff_bits: usize = 256,
    enable_fbbt: bool = true,
    enable_backjump: bool = true,
};

pub const MixedUnsatCore = struct {
    orig_indices: []usize = &.{},
    root_farkas: ?FarkasCertificate = null,
    nodes_explored: u32 = 0,
    gmi_cuts_added: u32 = 0,
    backjumps: u32 = 0,

    pub fn deinit(self: *MixedUnsatCore, allocator: Allocator) void {
        if (self.orig_indices.len > 0) allocator.free(self.orig_indices);
        self.orig_indices = &.{};
        if (self.root_farkas) |*rf| rf.deinit(allocator);
        self.root_farkas = null;
    }
};

pub const MixedDetailedResult = union(enum) {
    sat: PrimalWitness,
    unsat: MixedUnsatCore,
    unknown,

    pub fn deinit(self: *MixedDetailedResult, allocator: Allocator) void {
        switch (self.*) {
            .sat => |*w| w.deinit(allocator),
            .unsat => |*u| u.deinit(allocator),
            .unknown => {},
        }
        self.* = .unknown;
    }
};

/// A sound implied bound on structural variable `var_id` derived via exact-rational tableau bound propagation.
pub const DerivedBound = struct {
    var_id: u32,
    is_upper: bool,
    bound: BigRat,
    strict: bool,
    reasons: []usize,

    pub fn deinit(self: *DerivedBound, allocator: Allocator) void {
        self.bound.deinit();
        if (self.reasons.len > 0) allocator.free(self.reasons);
        self.reasons = &.{};
    }
};

pub const PropagateResult = union(enum) {
    ok: []DerivedBound,
    conflict: FarkasCertificate,

    pub fn deinit(self: *PropagateResult, allocator: Allocator) void {
        switch (self.*) {
            .ok => |bounds| {
                for (bounds) |*b| b.deinit(allocator);
                if (bounds.len > 0) allocator.free(bounds);
            },
            .conflict => |*cert| cert.deinit(allocator),
        }
        self.* = .{ .ok = &.{} };
    }
};

/// Independently verifies a concrete `BigRat` primal witness against ALL original constraints (`0` trust in Simplex!).
pub fn verifyPrimalWitness(
    allocator: Allocator,
    constraints: []const Constraint,
    witness: *const PrimalWitness,
) Allocator.Error!bool {
    for (constraints) |c| {
        var lhs = BigRat.zero;
        defer lhs.deinit();
        for (c.terms) |t| {
            if (t.var_id >= witness.values.len) return false;
            var prod = try BigRat.mul(allocator, &t.coeff, &witness.values[t.var_id]);
            defer prod.deinit();
            const next = try BigRat.add(allocator, &lhs, &prod);
            lhs.deinit();
            lhs = next;
        }
        const cmp = try BigRat.order(allocator, &lhs, &c.rhs);
        if (c.strict) {
            if (cmp != .lt) return false;
        } else {
            if (cmp == .gt) return false;
        }
    }
    return true;
}

/// Independently verifies an exact Farkas UNSAT certificate:
/// 1. Every weight `lambda_i > 0` (`entries.len > 0`),
/// 2. `sum_i lambda_i * A_{i, j} == 0` for every structural variable `j`,
/// 3. Either `sum_i lambda_i * rhs_i < 0`, OR (`sum_i lambda_i * rhs_i == 0` AND at least one strict constraint has `lambda_i > 0`).
pub fn verifyFarkasCertificate(
    allocator: Allocator,
    constraints: []const Constraint,
    num_vars: usize,
    cert: *const FarkasCertificate,
) Allocator.Error!bool {
    if (cert.entries.len == 0) return false;
    const col_sums = try allocator.alloc(BigRat, num_vars);
    defer {
        for (col_sums) |*s| s.deinit();
        if (col_sums.len > 0) allocator.free(col_sums);
    }
    for (col_sums) |*s| s.* = BigRat.zero;

    var rhs_sum = BigRat.zero;
    defer rhs_sum.deinit();
    var any_strict = false;

    for (cert.entries) |e| {
        if (e.constraint_idx >= constraints.len) return false;
        if (!e.coeff.isPos()) return false;
        const c = constraints[e.constraint_idx];
        if (c.strict) any_strict = true;
        for (c.terms) |t| {
            if (t.var_id >= num_vars) return false;
            var prod = try BigRat.mul(allocator, &e.coeff, &t.coeff);
            defer prod.deinit();
            const next = try BigRat.add(allocator, &col_sums[t.var_id], &prod);
            col_sums[t.var_id].deinit();
            col_sums[t.var_id] = next;
        }
        var rprod = try BigRat.mul(allocator, &e.coeff, &c.rhs);
        defer rprod.deinit();
        const next_r = try BigRat.add(allocator, &rhs_sum, &rprod);
        rhs_sum.deinit();
        rhs_sum = next_r;
    }

    for (col_sums) |*s| {
        if (!s.isZero()) return false;
    }
    if (rhs_sum.isNeg()) return true;
    if (rhs_sum.isZero() and any_strict) return true;
    return false;
}

/// Exact Infinite-Precision Dutertre-de Moura General Simplex with Bland Anti-Cycling,
/// Incremental Push/Pop Warm-Basis Dual Simplex, Row Bound-Tightening Propagation,
/// Verified Concrete Rational Witnesses, Minimal Farkas UNSAT Core Extraction, and Mixed-Integer `LIRA`.
pub const RationalSimplex = struct {
    allocator: Allocator,
    num_vars: usize = 0,
    constraints: std.ArrayList(Constraint) = .empty,
    max_pivots: u32 = 131072,
    scope_marks: std.ArrayList(ScopeMark) = .empty,
    inc: ?IncTableau = null,
    inc_pivots: u64 = 0,
    inc_checks: u64 = 0,

    const ScopeMark = struct {
        constraints_len: usize,
        num_vars: usize,
        has_inc: bool,
        inc_bound_trail_len: usize,
        inc_num_tab_vars: usize,
        inc_num_rows: usize,
        inc_synced_constraints: usize,
        inc_had_direct_conflict: bool,
    };

    pub fn init(allocator: Allocator) RationalSimplex {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *RationalSimplex) void {
        if (self.inc) |*it| it.deinit();
        self.inc = null;
        self.scope_marks.deinit(self.allocator);
        for (self.constraints.items) |*c| c.deinit(self.allocator);
        self.constraints.deinit(self.allocator);
    }

    pub fn scopeDepth(self: *const RationalSimplex) usize {
        return self.scope_marks.items.len;
    }

    pub fn ensureVars(self: *RationalSimplex, count: usize) void {
        if (count > self.num_vars) self.num_vars = count;
    }

    pub fn addVar(self: *RationalSimplex) u32 {
        const id: u32 = @intCast(self.num_vars);
        self.num_vars += 1;
        return id;
    }

    /// Adds `sum(terms) <= rhs` (or `< rhs` when `strict == true`), canonicalizing duplicate vars & zero coeffs!
    pub fn addConstraint(
        self: *RationalSimplex,
        terms: []const Term,
        rhs: *const BigRat,
        strict: bool,
    ) Allocator.Error!void {
        var canon: std.ArrayList(Term) = .empty;
        errdefer {
            for (canon.items) |*t| t.deinit();
            canon.deinit(self.allocator);
        }
        for (terms) |t| {
            if (t.coeff.isZero()) continue;
            if (t.var_id >= self.num_vars) self.num_vars = t.var_id + 1;
            var merged = false;
            for (canon.items, 0..) |*dst, idx| {
                if (dst.var_id == t.var_id) {
                    const sum = try BigRat.add(self.allocator, &dst.coeff, &t.coeff);
                    dst.coeff.deinit();
                    if (sum.isZero()) {
                        _ = canon.orderedRemove(idx);
                    } else {
                        dst.coeff = sum;
                    }
                    merged = true;
                    break;
                }
            }
            if (!merged) {
                var tc = try t.clone(self.allocator);
                errdefer tc.deinit();
                try canon.append(self.allocator, tc);
            }
        }
        std.mem.sort(Term, canon.items, {}, struct {
            fn lt(_: void, a: Term, b: Term) bool {
                return a.var_id < b.var_id;
            }
        }.lt);
        var rhs_copy = try rhs.clone(self.allocator);
        errdefer rhs_copy.deinit();
        const owned_terms = try canon.toOwnedSlice(self.allocator);
        errdefer {
            for (owned_terms) |*t| t.deinit();
            if (owned_terms.len > 0) self.allocator.free(owned_terms);
        }
        try self.constraints.append(self.allocator, .{
            .terms = owned_terms,
            .rhs = rhs_copy,
            .strict = strict,
        });
    }

    pub fn addLe(self: *RationalSimplex, terms: []const Term, rhs: *const BigRat) Allocator.Error!void {
        return self.addConstraint(terms, rhs, false);
    }

    pub fn addLt(self: *RationalSimplex, terms: []const Term, rhs: *const BigRat) Allocator.Error!void {
        return self.addConstraint(terms, rhs, true);
    }

    pub fn addGe(self: *RationalSimplex, terms: []const Term, rhs: *const BigRat) Allocator.Error!void {
        return self.addNegatedConstraint(terms, rhs, false);
    }

    pub fn addGt(self: *RationalSimplex, terms: []const Term, rhs: *const BigRat) Allocator.Error!void {
        return self.addNegatedConstraint(terms, rhs, true);
    }

    pub fn addEq(self: *RationalSimplex, terms: []const Term, rhs: *const BigRat) Allocator.Error!void {
        try self.addLe(terms, rhs);
        try self.addGe(terms, rhs);
    }

    fn addNegatedConstraint(
        self: *RationalSimplex,
        terms: []const Term,
        rhs: *const BigRat,
        strict: bool,
    ) Allocator.Error!void {
        const neg_terms = try self.allocator.alloc(Term, terms.len);
        var built: usize = 0;
        defer {
            for (neg_terms[0..built]) |*t| t.deinit();
            if (neg_terms.len > 0) self.allocator.free(neg_terms);
        }
        for (terms, 0..) |t, i| {
            neg_terms[i] = .{ .var_id = t.var_id, .coeff = try t.coeff.neg(self.allocator) };
            built = i + 1;
        }
        var neg_rhs = try rhs.neg(self.allocator);
        defer neg_rhs.deinit();
        try self.addConstraint(neg_terms, &neg_rhs, strict);
    }

    const RowEntry = struct {
        col: u32,
        coeff: BigRat,
    };

    const TableauState = struct {
        allocator: Allocator,
        n: usize, // structural variables `0..n-1`
        m: usize, // slack variables `n..n+m-1` (one per constraint `0..m-1`)
        total: usize, // `n + m`
        basic_var: []u32, // `basic_var[r]` = variable ID basic in row `r` (`0..m-1`)
        var_row: []?usize, // `var_row[v]` = row index if basic, `null` if non-basic
        rows: []std.ArrayList(RowEntry), // `x_{basic_var[r]} = sum_{e in rows[r]} e.coeff * x_{e.col}`
        col_rows: []std.ArrayList(usize), // column index: rows containing non-basic `col`
        vals: []DeltaRat, // current assignment `val[0..total]`
        upper: []?DeltaRat, // `upper[v] = null` for `v < n`, `DeltaRat(rhs_i, strict ? -1 : 0)` for `v = n + i`

        fn init(allocator: Allocator, n: usize, constraints: []const Constraint) Allocator.Error!TableauState {
            const m = constraints.len;
            const total = n + m;

            const basic_var = try allocator.alloc(u32, m);
            errdefer if (m > 0) allocator.free(basic_var);
            const var_row = try allocator.alloc(?usize, total);
            errdefer if (total > 0) allocator.free(var_row);
            @memset(var_row, null);

            const rows = try allocator.alloc(std.ArrayList(RowEntry), m);
            errdefer {
                for (rows) |*row| {
                    for (row.items) |*e| e.coeff.deinit();
                    row.deinit(allocator);
                }
                if (m > 0) allocator.free(rows);
            }
            for (rows) |*row| row.* = .empty;

            const col_rows = try allocator.alloc(std.ArrayList(usize), total);
            errdefer {
                for (col_rows) |*cr| cr.deinit(allocator);
                if (total > 0) allocator.free(col_rows);
            }
            for (col_rows) |*cr| cr.* = .empty;

            const vals = try allocator.alloc(DeltaRat, total);
            errdefer {
                for (vals) |*v| v.deinit();
                if (total > 0) allocator.free(vals);
            }
            for (vals) |*v| v.* = DeltaRat.zero;

            const upper = try allocator.alloc(?DeltaRat, total);
            errdefer {
                for (upper) |*u| if (u.*) |*dr| dr.deinit();
                if (total > 0) allocator.free(upper);
            }
            @memset(upper, null);

            for (constraints, 0..) |c, r| {
                const slack_id: u32 = @intCast(n + r);
                basic_var[r] = slack_id;
                var_row[slack_id] = r;
                for (c.terms) |t| {
                    if (t.coeff.isZero()) continue;
                    try col_rows[t.var_id].append(allocator, r);
                    var cc = try t.coeff.clone(allocator);
                    errdefer cc.deinit();
                    try rows[r].append(allocator, .{ .col = t.var_id, .coeff = cc });
                }
                const eps_val = if (c.strict) BigRat.neg_one else BigRat.zero;
                upper[slack_id] = .{ .q = try c.rhs.clone(allocator), .eps = eps_val };
            }

            return .{
                .allocator = allocator,
                .n = n,
                .m = m,
                .total = total,
                .basic_var = basic_var,
                .var_row = var_row,
                .rows = rows,
                .col_rows = col_rows,
                .vals = vals,
                .upper = upper,
            };
        }

        fn deinit(self: *TableauState) void {
            for (self.rows) |*row| {
                for (row.items) |*e| e.coeff.deinit();
                row.deinit(self.allocator);
            }
            if (self.m > 0) self.allocator.free(self.rows);
            for (self.col_rows) |*cr| cr.deinit(self.allocator);
            if (self.total > 0) self.allocator.free(self.col_rows);
            for (self.vals) |*v| v.deinit();
            if (self.total > 0) self.allocator.free(self.vals);
            for (self.upper) |*u| if (u.*) |*dr| dr.deinit();
            if (self.total > 0) self.allocator.free(self.upper);
            if (self.total > 0) self.allocator.free(self.var_row);
            if (self.m > 0) self.allocator.free(self.basic_var);
        }

        fn addColRow(self: *TableauState, col: u32, r: usize) Allocator.Error!void {
            for (self.col_rows[col].items) |existing| if (existing == r) return;
            try self.col_rows[col].append(self.allocator, r);
        }

        fn removeColRow(self: *TableauState, col: u32, r: usize) void {
            const list = &self.col_rows[col];
            for (list.items, 0..) |existing, idx| {
                if (existing == r) {
                    _ = list.swapRemove(idx);
                    return;
                }
            }
        }

        /// Update non-basic variable `col` to `new_val` and propagate `delta` to all basic variables containing `col`!
        fn updateNonBasic(self: *TableauState, col: u32, new_val_in: DeltaRat) Allocator.Error!void {
            var new_val = new_val_in;
            errdefer new_val.deinit();
            var delta = try DeltaRat.sub(self.allocator, &new_val, &self.vals[col]);
            defer delta.deinit();
            if (delta.q.isZero() and delta.eps.isZero()) {
                new_val.deinit();
                return;
            }
            // Compute ALL new basic values before mutating `self.vals` so OOM leaves state 100% consistent!
            const affected = self.col_rows[col].items;
            const next_vals = try self.allocator.alloc(DeltaRat, affected.len);
            var built: usize = 0;
            errdefer {
                for (next_vals[0..built]) |*nv| nv.deinit();
                if (affected.len > 0) self.allocator.free(next_vals);
            }
            for (affected, 0..) |r, idx| {
                const bv = self.basic_var[r];
                var coeff_ptr: ?*const BigRat = null;
                for (self.rows[r].items) |*e| {
                    if (e.col == col) {
                        coeff_ptr = &e.coeff;
                        break;
                    }
                }
                if (coeff_ptr) |cp| {
                    next_vals[idx] = try DeltaRat.addMulScalar(self.allocator, &self.vals[bv], cp, &delta);
                } else {
                    next_vals[idx] = try self.vals[bv].clone(self.allocator);
                }
                built = idx + 1;
            }
            self.vals[col].deinit();
            self.vals[col] = new_val;
            for (affected, 0..) |r, idx| {
                const bv = self.basic_var[r];
                self.vals[bv].deinit();
                self.vals[bv] = next_vals[idx];
            }
            if (affected.len > 0) self.allocator.free(next_vals);
        }

        /// Pivot leaving basic variable in row `piv_r` (`leave_v = basic_var[piv_r]`) with entering non-basic `enter_v`,
        /// setting `leave_v` to its upper bound `target_leave_val`!
        fn pivotAndUpdate(self: *TableauState, piv_r: usize, enter_v: u32, target_leave_val: *const DeltaRat) Allocator.Error!void {
            const leave_v = self.basic_var[piv_r];
            // Find `a_pe` (coefficient of `enter_v` in row `piv_r`):
            var piv_idx: ?usize = null;
            for (self.rows[piv_r].items, 0..) |e, idx| {
                if (e.col == enter_v) {
                    piv_idx = idx;
                    break;
                }
            }
            const pi = piv_idx.?;
            var a_pe = try self.rows[piv_r].items[pi].coeff.clone(self.allocator);
            defer a_pe.deinit();

            // First update `enter_v` so `leave_v` hits `target_leave_val` exactly:
            // `delta_leave = target_leave_val - val[leave_v]`, `delta_enter = delta_leave / a_pe`:
            var delta_leave = try DeltaRat.sub(self.allocator, target_leave_val, &self.vals[leave_v]);
            defer delta_leave.deinit();
            var delta_enter = try DeltaRat.divScalar(self.allocator, &delta_leave, &a_pe);
            defer delta_enter.deinit();
            const new_enter_val = try DeltaRat.addMulScalar(self.allocator, &self.vals[enter_v], &BigRat.one, &delta_enter);
            try self.updateNonBasic(enter_v, new_enter_val);

            // Rewrite pivot row `piv_r`:
            // `leave_v = a_pe * enter_v + sum_{j != enter_v} a_{p,j} * x_j`
            // => `enter_v = (1 / a_pe) * leave_v + sum_{j != enter_v} (-a_{p,j} / a_pe) * x_j`
            var new_piv_row: std.ArrayList(RowEntry) = .empty;
            errdefer {
                for (new_piv_row.items) |*e| e.coeff.deinit();
                new_piv_row.deinit(self.allocator);
            }
            {
                var inv_ape = try a_pe.inv(self.allocator);
                errdefer inv_ape.deinit();
                try new_piv_row.append(self.allocator, .{ .col = leave_v, .coeff = inv_ape });
            }
            for (self.rows[piv_r].items) |*e| {
                if (e.col == enter_v) continue;
                var q = try BigRat.div(self.allocator, &e.coeff, &a_pe);
                errdefer q.deinit();
                q.negateInPlace();
                try new_piv_row.append(self.allocator, .{ .col = e.col, .coeff = q });
            }

            // Collect all OTHER rows `r != piv_r` containing `enter_v` and build their substituted rows BEFORE committing!
            var other_rows: std.ArrayList(usize) = .empty;
            defer other_rows.deinit(self.allocator);
            for (self.col_rows[enter_v].items) |r| {
                if (r != piv_r) try other_rows.append(self.allocator, r);
            }

            const new_other_rows = try self.allocator.alloc(std.ArrayList(RowEntry), other_rows.items.len);
            var built_other: usize = 0;
            errdefer {
                for (new_other_rows[0..built_other]) |*nr| {
                    for (nr.items) |*e| e.coeff.deinit();
                    nr.deinit(self.allocator);
                }
                if (other_rows.items.len > 0) self.allocator.free(new_other_rows);
            }
            for (other_rows.items, 0..) |r, oi| {
                var a_re_opt: ?*const BigRat = null;
                for (self.rows[r].items) |*e| {
                    if (e.col == enter_v) {
                        a_re_opt = &e.coeff;
                        break;
                    }
                }
                var dst: std.ArrayList(RowEntry) = .empty;
                errdefer {
                    for (dst.items) |*e| e.coeff.deinit();
                    dst.deinit(self.allocator);
                }
                for (self.rows[r].items) |*e| {
                    if (e.col == enter_v) continue;
                    var ec = try e.coeff.clone(self.allocator);
                    errdefer ec.deinit();
                    try dst.append(self.allocator, .{ .col = e.col, .coeff = ec });
                }
                if (a_re_opt) |a_re| {
                    for (new_piv_row.items) |*pe| {
                        var prod = try BigRat.mul(self.allocator, a_re, &pe.coeff);
                        var prod_owned = true;
                        errdefer if (prod_owned) prod.deinit();
                        if (prod.isZero()) {
                            prod.deinit();
                            prod_owned = false;
                            continue;
                        }
                        var merged = false;
                        for (dst.items, 0..) |*de, didx| {
                            if (de.col == pe.col) {
                                const sum = try BigRat.add(self.allocator, &de.coeff, &prod);
                                prod.deinit();
                                prod_owned = false;
                                de.coeff.deinit();
                                if (sum.isZero()) {
                                    _ = dst.swapRemove(didx);
                                } else {
                                    de.coeff = sum;
                                }
                                merged = true;
                                break;
                            }
                        }
                        if (!merged) {
                            try dst.append(self.allocator, .{ .col = pe.col, .coeff = prod });
                            prod_owned = false;
                        }
                    }
                }
                new_other_rows[oi] = dst;
                built_other = oi + 1;
            }

            // Pre-reserve column-index capacity for all new entries so commit phase is infallible!
            try self.col_rows[leave_v].ensureUnusedCapacity(self.allocator, 1 + other_rows.items.len);
            for (new_piv_row.items) |pe| {
                try self.col_rows[pe.col].ensureUnusedCapacity(self.allocator, other_rows.items.len);
            }

            // Infallible commit phase:
            // Remove `piv_r` from `enter_v`'s column index, swap pivot row:
            self.removeColRow(enter_v, piv_r);
            for (self.rows[piv_r].items) |*e| e.coeff.deinit();
            self.rows[piv_r].deinit(self.allocator);
            self.rows[piv_r] = new_piv_row;
            self.col_rows[leave_v].appendAssumeCapacity(piv_r);

            for (other_rows.items, 0..) |r, oi| {
                for (self.rows[r].items) |*e| {
                    self.removeColRow(e.col, r);
                    e.coeff.deinit();
                }
                self.rows[r].deinit(self.allocator);
                self.rows[r] = new_other_rows[oi];
                for (self.rows[r].items) |e| {
                    var exists = false;
                    for (self.col_rows[e.col].items) |er| if (er == r) {
                        exists = true;
                        break;
                    };
                    if (!exists) self.col_rows[e.col].appendAssumeCapacity(r);
                }
            }
            if (other_rows.items.len > 0) self.allocator.free(new_other_rows);

            self.basic_var[piv_r] = enter_v;
            self.var_row[leave_v] = null;
            self.var_row[enter_v] = piv_r;
        }

        fn runSimplex(self: *TableauState, max_pivots: u32) Allocator.Error!enum { sat, unsat, unknown } {
            var pivots: u32 = 0;
            while (pivots < max_pivots) : (pivots += 1) {
                // Bland's rule: pick smallest basic variable ID `bv` violating its upper bound (`val[bv] > upper[bv]`):
                var leave_r: ?usize = null;
                var best_bv: u32 = std.math.maxInt(u32);
                for (0..self.m) |r| {
                    const bv = self.basic_var[r];
                    if (self.upper[bv]) |*ub| {
                        if ((try DeltaRat.order(self.allocator, &self.vals[bv], ub)) == .gt) {
                            if (bv < best_bv) {
                                best_bv = bv;
                                leave_r = r;
                            }
                        }
                    }
                }
                const piv_r = leave_r orelse return .sat;

                // Bland's rule: pick smallest non-basic variable ID `col` in `rows[piv_r]` that can decrease `bv`:
                // - If `a > 0`: decreasing `col` decreases `bv`. Since NO variable has a lower bound, ANY `a > 0` can decrease freely!
                // - If `a < 0`: increasing `col` decreases `bv`. Legal iff `upper[col] == null` or `val[col] < upper[col]`!
                var enter_col: ?u32 = null;
                for (self.rows[piv_r].items) |*e| {
                    if (e.coeff.isZero()) continue;
                    const can_enter = blk: {
                        if (e.coeff.isPos()) break :blk true;
                        if (self.upper[e.col]) |*ub| {
                            break :blk (try DeltaRat.order(self.allocator, &self.vals[e.col], ub)) == .lt;
                        }
                        break :blk true;
                    };
                    if (can_enter) {
                        if (enter_col == null or e.col < enter_col.?) {
                            enter_col = e.col;
                        }
                    }
                }
                const ev = enter_col orelse return .unsat;
                const target_ub = &self.upper[self.basic_var[piv_r]].?;
                try self.pivotAndUpdate(piv_r, ev, target_ub);
            }
            return .unknown;
        }

        /// Extracts exact Farkas certificate directly from the conflict row (`val[bv] > upper[bv]` with no entering var).
        fn extractFarkas(self: *const TableauState) Allocator.Error!FarkasCertificate {
            var conflict_r: ?usize = null;
            for (0..self.m) |r| {
                const bv = self.basic_var[r];
                if (self.upper[bv]) |*ub| {
                    if ((try DeltaRat.order(self.allocator, &self.vals[bv], ub)) == .gt) {
                        var has_enter = false;
                        for (self.rows[r].items) |*e| {
                            if (e.coeff.isZero()) continue;
                            if (e.coeff.isPos()) {
                                has_enter = true;
                                break;
                            }
                            if (self.upper[e.col]) |*eub| {
                                if ((try DeltaRat.order(self.allocator, &self.vals[e.col], eub)) == .lt) {
                                    has_enter = true;
                                    break;
                                }
                            } else {
                                has_enter = true;
                                break;
                            }
                        }
                        if (!has_enter) {
                            conflict_r = r;
                            break;
                        }
                    }
                }
            }
            const cr = conflict_r orelse return .{ .entries = &.{} };
            const bv = self.basic_var[cr];
            std.debug.assert(bv >= self.n);
            var entries: std.ArrayList(FarkasEntry) = .empty;
            errdefer {
                for (entries.items) |*fe| fe.deinit();
                entries.deinit(self.allocator);
            }
            try entries.append(self.allocator, .{
                .constraint_idx = bv - self.n,
                .coeff = BigRat.one,
            });
            for (self.rows[cr].items) |*e| {
                if (e.coeff.isZero()) continue;
                std.debug.assert(e.col >= self.n and e.coeff.isNeg());
                var nc = try e.coeff.neg(self.allocator);
                errdefer nc.deinit();
                try entries.append(self.allocator, .{
                    .constraint_idx = e.col - self.n,
                    .coeff = nc,
                });
            }
            return .{ .entries = try entries.toOwnedSlice(self.allocator) };
        }

        /// Materializes an explicit strictly-positive `delta > 0` converting `DeltaRat` assignments
        /// `vals[0..n]` into a concrete exact `BigRat` primal witness satisfying ALL strict & non-strict constraints!
        fn materializeWitness(self: *const TableauState) Allocator.Error!PrimalWitness {
            var best_delta = BigRat.one;
            defer best_delta.deinit();

            for (0..self.total) |v| {
                if (self.upper[v]) |*ub| {
                    const cq = try BigRat.order(self.allocator, &self.vals[v].q, &ub.q);
                    if (cq == .lt) {
                        const ce = try BigRat.order(self.allocator, &self.vals[v].eps, &ub.eps);
                        if (ce == .gt) {
                            // Need `vals.q + delta * vals.eps <= ub.q + delta * ub.eps`
                            // <=> `delta <= (ub.q - vals.q) / (vals.eps - ub.eps)` (take half to stay strictly inside!)
                            var num = try BigRat.sub(self.allocator, &ub.q, &self.vals[v].q);
                            defer num.deinit();
                            var den = try BigRat.sub(self.allocator, &self.vals[v].eps, &ub.eps);
                            defer den.deinit();
                            var ratio = try BigRat.div(self.allocator, &num, &den);
                            defer ratio.deinit();
                            var half_num = BigRat.fromSmallInt(2);
                            var cand = try BigRat.div(self.allocator, &ratio, &half_num);
                            errdefer cand.deinit();
                            if ((try BigRat.order(self.allocator, &cand, &best_delta)) == .lt) {
                                best_delta.deinit();
                                best_delta = cand;
                            } else {
                                cand.deinit();
                            }
                        }
                    }
                }
            }

            const out = try self.allocator.alloc(BigRat, self.n);
            var built: usize = 0;
            errdefer {
                for (out[0..built]) |*w| w.deinit();
                if (self.n > 0) self.allocator.free(out);
            }
            for (0..self.n) |j| {
                var prod = try BigRat.mul(self.allocator, &best_delta, &self.vals[j].eps);
                defer prod.deinit();
                out[j] = try BigRat.add(self.allocator, &self.vals[j].q, &prod);
                built = j + 1;
            }
            return .{ .values = out };
        }
    };

    /// Solves the exact rational LP feasibility problem (`<=` & `<`) and independently verifies its own output!
    pub fn solve(self: *const RationalSimplex) Allocator.Error!SolveResult {
        // Fast check for trivial constant constraints (`terms.len == 0`):
        for (self.constraints.items, 0..) |c, ci| {
            if (c.terms.len == 0) {
                const violated = if (c.strict) !c.rhs.isPos() else c.rhs.isNeg();
                if (violated) {
                    const entries = try self.allocator.alloc(FarkasEntry, 1);
                    entries[0] = .{ .constraint_idx = ci, .coeff = BigRat.one };
                    return .{ .unsat = .{ .entries = entries } };
                }
            }
        }
        if (self.constraints.items.len == 0) {
            const vals = try self.allocator.alloc(BigRat, self.num_vars);
            for (vals) |*v| v.* = BigRat.zero;
            return .{ .sat = .{ .values = vals } };
        }

        var tab = try TableauState.init(self.allocator, self.num_vars, self.constraints.items);
        defer tab.deinit();

        const status = try tab.runSimplex(self.max_pivots);
        switch (status) {
            .sat => {
                var witness = try tab.materializeWitness();
                errdefer witness.deinit(self.allocator);
                const ok = try verifyPrimalWitness(self.allocator, self.constraints.items, &witness);
                if (!ok) {
                    witness.deinit(self.allocator);
                    return .unknown;
                }
                return .{ .sat = witness };
            },
            .unsat => {
                var cert = try tab.extractFarkas();
                errdefer cert.deinit(self.allocator);
                const ok = try verifyFarkasCertificate(self.allocator, self.constraints.items, self.num_vars, &cert);
                if (!ok) {
                    cert.deinit(self.allocator);
                    return .unknown;
                }
                return .{ .unsat = cert };
            },
            .unknown => return .unknown,
        }
    }

    // -----------------------------------------------------------------------
    // Phase 19 (`v1.9.0`): Incremental Push/Pop Exact-Rational Dual Simplex,
    // Row Bound-Tightening Propagation & Inclusion-Minimal Farkas Extraction
    // -----------------------------------------------------------------------

    const BoundEntry = struct {
        val: DeltaRat,
        constraint_idx: usize,
        scale: BigRat,

        fn deinit(self: *BoundEntry) void {
            self.val.deinit();
            self.scale.deinit();
        }
    };

    const BoundUndo = struct {
        tab_v: u32,
        is_upper: bool,
        prev: ?BoundEntry,
    };

    const RowDef = struct {
        sv: u32,
        hash: u64,
        terms: []Term,

        fn deinit(self: *RowDef, allocator: Allocator) void {
            for (self.terms) |*t| t.deinit();
            if (self.terms.len > 0) allocator.free(self.terms);
            self.terms = &.{};
        }
    };

    const DirectConflict = union(enum) {
        trivial: usize,
        opposite_bounds: struct {
            lo_idx: usize,
            lo_scale: BigRat,
            hi_idx: usize,
            hi_scale: BigRat,
        },

        fn deinit(self: *DirectConflict) void {
            switch (self.*) {
                .trivial => {},
                .opposite_bounds => |*ob| {
                    ob.lo_scale.deinit();
                    ob.hi_scale.deinit();
                },
            }
        }
    };

    const IncTableau = struct {
        allocator: Allocator,
        orig_to_tab: std.ArrayList(u32) = .empty,
        tab_to_orig: std.ArrayList(?u32) = .empty,
        basic_var: std.ArrayList(u32) = .empty,
        var_row: std.ArrayList(?usize) = .empty,
        rows: std.ArrayList(std.ArrayList(RowEntry)) = .empty,
        col_rows: std.ArrayList(std.ArrayList(usize)) = .empty,
        pending_prune_tab_vars: usize = std.math.maxInt(usize),
        pending_prune_rows: usize = std.math.maxInt(usize),
        pending_prune_orig_vars: usize = std.math.maxInt(usize),
        vals: std.ArrayList(DeltaRat) = .empty,
        lower: std.ArrayList(?BoundEntry) = .empty,
        upper: std.ArrayList(?BoundEntry) = .empty,
        bound_trail: std.ArrayList(BoundUndo) = .empty,
        row_defs: std.ArrayList(RowDef) = .empty,
        synced_constraints: usize = 0,
        direct_conflict: ?DirectConflict = null,

        fn init(allocator: Allocator) IncTableau {
            return .{ .allocator = allocator };
        }

        fn deinit(self: *IncTableau) void {
            if (self.direct_conflict) |*dc| dc.deinit();
            self.direct_conflict = null;
            for (self.bound_trail.items) |*bu| {
                if (bu.prev) |*p| p.deinit();
            }
            self.bound_trail.deinit(self.allocator);
            for (self.row_defs.items) |*rd| rd.deinit(self.allocator);
            self.row_defs.deinit(self.allocator);
            for (self.rows.items) |*row| {
                for (row.items) |*e| e.coeff.deinit();
                row.deinit(self.allocator);
            }
            self.rows.deinit(self.allocator);
            for (self.col_rows.items) |*cr| cr.deinit(self.allocator);
            self.col_rows.deinit(self.allocator);
            for (self.vals.items) |*v| v.deinit();
            self.vals.deinit(self.allocator);
            for (self.lower.items) |*b| if (b.*) |*be| be.deinit();
            self.lower.deinit(self.allocator);
            for (self.upper.items) |*b| if (b.*) |*be| be.deinit();
            self.upper.deinit(self.allocator);
            self.var_row.deinit(self.allocator);
            self.basic_var.deinit(self.allocator);
            self.tab_to_orig.deinit(self.allocator);
            self.orig_to_tab.deinit(self.allocator);
        }

        fn ensureOrigVars(self: *IncTableau, count: usize) Allocator.Error!void {
            if (count <= self.orig_to_tab.items.len) return;
            const add_cnt = count - self.orig_to_tab.items.len;
            try self.orig_to_tab.ensureUnusedCapacity(self.allocator, add_cnt);
            try self.tab_to_orig.ensureUnusedCapacity(self.allocator, add_cnt);
            try self.var_row.ensureUnusedCapacity(self.allocator, add_cnt);
            try self.col_rows.ensureUnusedCapacity(self.allocator, add_cnt);
            try self.vals.ensureUnusedCapacity(self.allocator, add_cnt);
            try self.lower.ensureUnusedCapacity(self.allocator, add_cnt);
            try self.upper.ensureUnusedCapacity(self.allocator, add_cnt);

            while (self.orig_to_tab.items.len < count) {
                const orig_v: u32 = @intCast(self.orig_to_tab.items.len);
                const tab_v: u32 = @intCast(self.tab_to_orig.items.len);
                self.orig_to_tab.appendAssumeCapacity(tab_v);
                self.tab_to_orig.appendAssumeCapacity(orig_v);
                self.var_row.appendAssumeCapacity(null);
                self.col_rows.appendAssumeCapacity(.empty);
                self.vals.appendAssumeCapacity(DeltaRat.zero);
                self.lower.appendAssumeCapacity(null);
                self.upper.appendAssumeCapacity(null);
            }
        }

        fn removeColRow(self: *IncTableau, col: u32, r: usize) void {
            const list = &self.col_rows.items[col];
            for (list.items, 0..) |existing, idx| {
                if (existing == r) {
                    _ = list.swapRemove(idx);
                    return;
                }
            }
        }

        fn updateNonBasic(self: *IncTableau, col: u32, new_val_in: DeltaRat) Allocator.Error!void {
            var new_val = new_val_in;
            errdefer new_val.deinit();
            var delta = try DeltaRat.sub(self.allocator, &new_val, &self.vals.items[col]);
            defer delta.deinit();
            if (delta.q.isZero() and delta.eps.isZero()) {
                new_val.deinit();
                return;
            }
            const affected = self.col_rows.items[col].items;
            const next_vals = try self.allocator.alloc(DeltaRat, affected.len);
            var built: usize = 0;
            errdefer {
                for (next_vals[0..built]) |*nv| nv.deinit();
                if (affected.len > 0) self.allocator.free(next_vals);
            }
            for (affected, 0..) |r, idx| {
                const bv = self.basic_var.items[r];
                var coeff_ptr: ?*const BigRat = null;
                for (self.rows.items[r].items) |*e| {
                    if (e.col == col) {
                        coeff_ptr = &e.coeff;
                        break;
                    }
                }
                if (coeff_ptr) |cp| {
                    next_vals[idx] = try DeltaRat.addMulScalar(self.allocator, &self.vals.items[bv], cp, &delta);
                } else {
                    next_vals[idx] = try self.vals.items[bv].clone(self.allocator);
                }
                built = idx + 1;
            }
            self.vals.items[col].deinit();
            self.vals.items[col] = new_val;
            for (affected, 0..) |r, idx| {
                const bv = self.basic_var.items[r];
                self.vals.items[bv].deinit();
                self.vals.items[bv] = next_vals[idx];
            }
            if (affected.len > 0) self.allocator.free(next_vals);
        }

        fn pivotAndUpdate(self: *IncTableau, piv_r: usize, enter_v: u32, target_leave_val: ?*const DeltaRat) Allocator.Error!void {
            const leave_v = self.basic_var.items[piv_r];
            var piv_idx: ?usize = null;
            for (self.rows.items[piv_r].items, 0..) |e, idx| {
                if (e.col == enter_v) {
                    piv_idx = idx;
                    break;
                }
            }
            const pi = piv_idx.?;
            var a_pe = try self.rows.items[piv_r].items[pi].coeff.clone(self.allocator);
            defer a_pe.deinit();

            // Build rewritten pivot row and all substituted rows BEFORE mutating values or tableau
            // so any OOM leaves `vals` and `rows` 100% unchanged!
            var new_piv_row: std.ArrayList(RowEntry) = .empty;
            errdefer {
                for (new_piv_row.items) |*e| e.coeff.deinit();
                new_piv_row.deinit(self.allocator);
            }
            {
                var inv_ape = try a_pe.inv(self.allocator);
                errdefer inv_ape.deinit();
                try new_piv_row.append(self.allocator, .{ .col = leave_v, .coeff = inv_ape });
            }
            for (self.rows.items[piv_r].items) |*e| {
                if (e.col == enter_v) continue;
                var q = try BigRat.div(self.allocator, &e.coeff, &a_pe);
                errdefer q.deinit();
                q.negateInPlace();
                try new_piv_row.append(self.allocator, .{ .col = e.col, .coeff = q });
            }

            var other_rows: std.ArrayList(usize) = .empty;
            defer other_rows.deinit(self.allocator);
            for (self.col_rows.items[enter_v].items) |r| {
                if (r != piv_r) try other_rows.append(self.allocator, r);
            }

            const new_other_rows = try self.allocator.alloc(std.ArrayList(RowEntry), other_rows.items.len);
            var built_other: usize = 0;
            errdefer {
                for (new_other_rows[0..built_other]) |*nr| {
                    for (nr.items) |*e| e.coeff.deinit();
                    nr.deinit(self.allocator);
                }
                if (other_rows.items.len > 0) self.allocator.free(new_other_rows);
            }
            for (other_rows.items, 0..) |r, oi| {
                var a_re_opt: ?*const BigRat = null;
                for (self.rows.items[r].items) |*e| {
                    if (e.col == enter_v) {
                        a_re_opt = &e.coeff;
                        break;
                    }
                }
                var dst: std.ArrayList(RowEntry) = .empty;
                errdefer {
                    for (dst.items) |*e| e.coeff.deinit();
                    dst.deinit(self.allocator);
                }
                for (self.rows.items[r].items) |*e| {
                    if (e.col == enter_v) continue;
                    var ec = try e.coeff.clone(self.allocator);
                    errdefer ec.deinit();
                    try dst.append(self.allocator, .{ .col = e.col, .coeff = ec });
                }
                if (a_re_opt) |a_re| {
                    for (new_piv_row.items) |*pe| {
                        var prod = try BigRat.mul(self.allocator, a_re, &pe.coeff);
                        var prod_owned = true;
                        errdefer if (prod_owned) prod.deinit();
                        if (prod.isZero()) {
                            prod.deinit();
                            prod_owned = false;
                            continue;
                        }
                        var merged = false;
                        for (dst.items, 0..) |*de, didx| {
                            if (de.col == pe.col) {
                                const sum = try BigRat.add(self.allocator, &de.coeff, &prod);
                                prod.deinit();
                                prod_owned = false;
                                de.coeff.deinit();
                                if (sum.isZero()) {
                                    _ = dst.swapRemove(didx);
                                } else {
                                    de.coeff = sum;
                                }
                                merged = true;
                                break;
                            }
                        }
                        if (!merged) {
                            try dst.append(self.allocator, .{ .col = pe.col, .coeff = prod });
                            prod_owned = false;
                        }
                    }
                }
                new_other_rows[oi] = dst;
                built_other = oi + 1;
            }

            try self.col_rows.items[leave_v].ensureUnusedCapacity(self.allocator, 1 + other_rows.items.len);
            for (new_piv_row.items) |pe| {
                try self.col_rows.items[pe.col].ensureUnusedCapacity(self.allocator, other_rows.items.len);
            }

            // Update variable values BEFORE committing structural pivot so `updateNonBasic` uses current `rows`!
            if (target_leave_val) |tlv| {
                var delta_leave = try DeltaRat.sub(self.allocator, tlv, &self.vals.items[leave_v]);
                defer delta_leave.deinit();
                var delta_enter = try DeltaRat.divScalar(self.allocator, &delta_leave, &a_pe);
                defer delta_enter.deinit();
                const new_enter_val = try DeltaRat.addMulScalar(self.allocator, &self.vals.items[enter_v], &BigRat.one, &delta_enter);
                try self.updateNonBasic(enter_v, new_enter_val);
            }

            // Infallible commit phase:
            self.removeColRow(enter_v, piv_r);
            for (self.rows.items[piv_r].items) |*e| e.coeff.deinit();
            self.rows.items[piv_r].deinit(self.allocator);
            self.rows.items[piv_r] = new_piv_row;
            self.col_rows.items[leave_v].appendAssumeCapacity(piv_r);

            for (other_rows.items, 0..) |r, oi| {
                for (self.rows.items[r].items) |*e| {
                    self.removeColRow(e.col, r);
                    e.coeff.deinit();
                }
                self.rows.items[r].deinit(self.allocator);
                self.rows.items[r] = new_other_rows[oi];
                for (self.rows.items[r].items) |e| {
                    var exists = false;
                    for (self.col_rows.items[e.col].items) |er| if (er == r) {
                        exists = true;
                        break;
                    };
                    if (!exists) self.col_rows.items[e.col].appendAssumeCapacity(r);
                }
            }
            if (other_rows.items.len > 0) self.allocator.free(new_other_rows);

            self.basic_var.items[piv_r] = enter_v;
            self.var_row.items[leave_v] = null;
            self.var_row.items[enter_v] = piv_r;
        }

        fn hashNormTerms(terms: []const Term) u64 {
            var h: u64 = 0xcbf29ce484222325;
            for (terms) |t| {
                h = (h ^ @as(u64, t.var_id)) *% 0x100000001b3;
                const nh: u64 = switch (t.coeff.num) {
                    .small => |v| @truncate(@as(u128, @bitCast(v))),
                    .big => |m| if (m.len() > 0) @as(u64, m.toConst().limbs[0]) ^ @as(u64, m.len()) else 0,
                };
                const dh: u64 = switch (t.coeff.den) {
                    .small => |v| @truncate(@as(u128, @bitCast(v))),
                    .big => |m| if (m.len() > 0) @as(u64, m.toConst().limbs[0]) ^ @as(u64, m.len()) else 1,
                };
                h = (h ^ nh) *% 0x100000001b3;
                h = (h ^ dh) *% 0x100000001b3;
            }
            return h;
        }

        fn termsEqual(a: []const Term, b: []const Term) bool {
            if (a.len != b.len) return false;
            for (a, b) |ta, tb| {
                if (ta.var_id != tb.var_id) return false;
                if (!BigRat.eql(&ta.coeff, &tb.coeff)) return false;
            }
            return true;
        }

        fn internSlackRow(self: *IncTableau, norm_terms: []const Term) Allocator.Error!u32 {
            const h = hashNormTerms(norm_terms);
            for (self.row_defs.items) |rd| {
                if (rd.hash == h and termsEqual(rd.terms, norm_terms)) return rd.sv;
            }

            // Build substituted row expressed in current non-basic variables:
            var new_row: std.ArrayList(RowEntry) = .empty;
            errdefer {
                for (new_row.items) |*e| e.coeff.deinit();
                new_row.deinit(self.allocator);
            }
            for (norm_terms) |nt| {
                const tv = self.orig_to_tab.items[nt.var_id];
                if (self.var_row.items[tv]) |r_tv| {
                    for (self.rows.items[r_tv].items) |*re| {
                        var prod = try BigRat.mul(self.allocator, &nt.coeff, &re.coeff);
                        var prod_owned = true;
                        errdefer if (prod_owned) prod.deinit();
                        if (prod.isZero()) {
                            prod.deinit();
                            prod_owned = false;
                            continue;
                        }
                        var merged = false;
                        for (new_row.items, 0..) |*dst, idx| {
                            if (dst.col == re.col) {
                                const sum = try BigRat.add(self.allocator, &dst.coeff, &prod);
                                prod.deinit();
                                prod_owned = false;
                                dst.coeff.deinit();
                                if (sum.isZero()) {
                                    _ = new_row.swapRemove(idx);
                                } else {
                                    dst.coeff = sum;
                                }
                                merged = true;
                                break;
                            }
                        }
                        if (!merged) {
                            try new_row.append(self.allocator, .{ .col = re.col, .coeff = prod });
                            prod_owned = false;
                        }
                    }
                } else {
                    var merged = false;
                    for (new_row.items, 0..) |*dst, idx| {
                        if (dst.col == tv) {
                            const sum = try BigRat.add(self.allocator, &dst.coeff, &nt.coeff);
                            dst.coeff.deinit();
                            if (sum.isZero()) {
                                _ = new_row.swapRemove(idx);
                            } else {
                                dst.coeff = sum;
                            }
                            merged = true;
                            break;
                        }
                    }
                    if (!merged) {
                        var cc = try nt.coeff.clone(self.allocator);
                        errdefer cc.deinit();
                        try new_row.append(self.allocator, .{ .col = tv, .coeff = cc });
                    }
                }
            }

            // Compute exact initial value `val[sv] = sum_{e in new_row} e.coeff * vals[e.col]`:
            var sv_val = DeltaRat.zero;
            errdefer sv_val.deinit();
            for (new_row.items) |*e| {
                const next = try DeltaRat.addMulScalar(self.allocator, &sv_val, &e.coeff, &self.vals.items[e.col]);
                sv_val.deinit();
                sv_val = next;
            }

            // Clone normalized terms for `row_defs`:
            const rd_terms = try self.allocator.alloc(Term, norm_terms.len);
            var rd_built: usize = 0;
            errdefer {
                for (rd_terms[0..rd_built]) |*t| t.deinit();
                if (norm_terms.len > 0) self.allocator.free(rd_terms);
            }
            for (norm_terms, 0..) |nt, idx| {
                rd_terms[idx] = try nt.clone(self.allocator);
                rd_built = idx + 1;
            }

            // Reserve ALL array capacities BEFORE committing so commit is infallible!
            try self.tab_to_orig.ensureUnusedCapacity(self.allocator, 1);
            try self.var_row.ensureUnusedCapacity(self.allocator, 1);
            try self.col_rows.ensureUnusedCapacity(self.allocator, 1);
            try self.vals.ensureUnusedCapacity(self.allocator, 1);
            try self.lower.ensureUnusedCapacity(self.allocator, 1);
            try self.upper.ensureUnusedCapacity(self.allocator, 1);
            try self.basic_var.ensureUnusedCapacity(self.allocator, 1);
            try self.rows.ensureUnusedCapacity(self.allocator, 1);
            try self.row_defs.ensureUnusedCapacity(self.allocator, 1);
            for (new_row.items) |e| {
                try self.col_rows.items[e.col].ensureUnusedCapacity(self.allocator, 1);
            }

            const sv: u32 = @intCast(self.tab_to_orig.items.len);
            const r_idx: usize = self.rows.items.len;
            self.tab_to_orig.appendAssumeCapacity(null);
            self.var_row.appendAssumeCapacity(r_idx);
            self.col_rows.appendAssumeCapacity(.empty);
            self.vals.appendAssumeCapacity(sv_val);
            self.lower.appendAssumeCapacity(null);
            self.upper.appendAssumeCapacity(null);
            self.basic_var.appendAssumeCapacity(sv);
            self.rows.appendAssumeCapacity(new_row);
            for (self.rows.items[r_idx].items) |e| {
                self.col_rows.items[e.col].appendAssumeCapacity(r_idx);
            }
            self.row_defs.appendAssumeCapacity(.{ .sv = sv, .hash = h, .terms = rd_terms });
            return sv;
        }

        fn assertTabBound(
            self: *IncTableau,
            tab_v: u32,
            is_upper: bool,
            bound_val_in: DeltaRat,
            constraint_idx: usize,
            scale_in: BigRat,
        ) Allocator.Error!void {
            var bound_val = bound_val_in;
            var scale = scale_in;
            var owned = true;
            errdefer if (owned) {
                bound_val.deinit();
                scale.deinit();
            };

            if (is_upper) {
                if (self.upper.items[tab_v]) |*prev_u| {
                    if ((try DeltaRat.order(self.allocator, &prev_u.val, &bound_val)) != .gt) {
                        bound_val.deinit();
                        scale.deinit();
                        owned = false;
                        return;
                    }
                }
                if (self.lower.items[tab_v]) |*lb| {
                    if ((try DeltaRat.order(self.allocator, &bound_val, &lb.val)) == .lt) {
                        if (self.direct_conflict == null) {
                            var lo_sc = try lb.scale.clone(self.allocator);
                            errdefer lo_sc.deinit();
                            self.direct_conflict = .{ .opposite_bounds = .{
                                .lo_idx = lb.constraint_idx,
                                .lo_scale = lo_sc,
                                .hi_idx = constraint_idx,
                                .hi_scale = scale,
                            } };
                            bound_val.deinit();
                            owned = false;
                            return;
                        }
                        bound_val.deinit();
                        scale.deinit();
                        owned = false;
                        return;
                    }
                }
                // Update non-basic value BEFORE committing bound if needed (so OOM rolls back cleanly!):
                if (self.var_row.items[tab_v] == null) {
                    if ((try DeltaRat.order(self.allocator, &self.vals.items[tab_v], &bound_val)) == .gt) {
                        try self.updateNonBasic(tab_v, try bound_val.clone(self.allocator));
                    }
                }
                try self.bound_trail.ensureUnusedCapacity(self.allocator, 1);
                const prev = self.upper.items[tab_v];
                self.bound_trail.appendAssumeCapacity(.{ .tab_v = tab_v, .is_upper = true, .prev = prev });
                self.upper.items[tab_v] = .{ .val = bound_val, .constraint_idx = constraint_idx, .scale = scale };
                owned = false;
            } else {
                if (self.lower.items[tab_v]) |*prev_l| {
                    if ((try DeltaRat.order(self.allocator, &prev_l.val, &bound_val)) != .lt) {
                        bound_val.deinit();
                        scale.deinit();
                        owned = false;
                        return;
                    }
                }
                if (self.upper.items[tab_v]) |*ub| {
                    if ((try DeltaRat.order(self.allocator, &bound_val, &ub.val)) == .gt) {
                        if (self.direct_conflict == null) {
                            var hi_sc = try ub.scale.clone(self.allocator);
                            errdefer hi_sc.deinit();
                            self.direct_conflict = .{ .opposite_bounds = .{
                                .lo_idx = constraint_idx,
                                .lo_scale = scale,
                                .hi_idx = ub.constraint_idx,
                                .hi_scale = hi_sc,
                            } };
                            bound_val.deinit();
                            owned = false;
                            return;
                        }
                        bound_val.deinit();
                        scale.deinit();
                        owned = false;
                        return;
                    }
                }
                if (self.var_row.items[tab_v] == null) {
                    if ((try DeltaRat.order(self.allocator, &self.vals.items[tab_v], &bound_val)) == .lt) {
                        try self.updateNonBasic(tab_v, try bound_val.clone(self.allocator));
                    }
                }
                try self.bound_trail.ensureUnusedCapacity(self.allocator, 1);
                const prev = self.lower.items[tab_v];
                self.bound_trail.appendAssumeCapacity(.{ .tab_v = tab_v, .is_upper = false, .prev = prev });
                self.lower.items[tab_v] = .{ .val = bound_val, .constraint_idx = constraint_idx, .scale = scale };
                owned = false;
            }
        }

        fn syncConstraints(self: *IncTableau, num_vars: usize, constraints: []const Constraint) Allocator.Error!void {
            try self.ensureOrigVars(num_vars);
            while (self.synced_constraints < constraints.len) {
                if (self.direct_conflict != null) break;
                const ci = self.synced_constraints;
                const c = constraints[ci];
                if (c.terms.len == 0) {
                    const violated = if (c.strict) !c.rhs.isPos() else c.rhs.isNeg();
                    if (violated and self.direct_conflict == null) {
                        self.direct_conflict = .{ .trivial = ci };
                    }
                    self.synced_constraints += 1;
                    continue;
                }
                if (c.terms.len == 1) {
                    const t = c.terms[0];
                    const tab_v = self.orig_to_tab.items[t.var_id];
                    const is_upper = t.coeff.isPos();
                    var q = try BigRat.div(self.allocator, &c.rhs, &t.coeff);
                    var q_owned = true;
                    errdefer if (q_owned) q.deinit();
                    const eps = if (!c.strict) BigRat.zero else if (is_upper) BigRat.neg_one else BigRat.one;
                    var abs_c = try t.coeff.abs(self.allocator);
                    defer abs_c.deinit();
                    const scale = try abs_c.inv(self.allocator);
                    q_owned = false;
                    try self.assertTabBound(tab_v, is_upper, .{ .q = q, .eps = eps }, ci, scale);
                    self.synced_constraints += 1;
                    continue;
                }

                // Multi-term constraint: normalize by `lead = c.terms[0].coeff` so `norm_terms[0].coeff == 1`!
                const lead = &c.terms[0].coeff;
                const norm_terms = try self.allocator.alloc(Term, c.terms.len);
                var built: usize = 0;
                defer {
                    for (norm_terms[0..built]) |*nt| nt.deinit();
                    self.allocator.free(norm_terms);
                }
                for (c.terms, 0..) |t, i| {
                    norm_terms[i] = .{
                        .var_id = t.var_id,
                        .coeff = if (i == 0) BigRat.one else try BigRat.div(self.allocator, &t.coeff, lead),
                    };
                    built = i + 1;
                }
                const sv = try self.internSlackRow(norm_terms);
                const is_upper = lead.isPos();
                var q = try BigRat.div(self.allocator, &c.rhs, lead);
                var q_owned = true;
                errdefer if (q_owned) q.deinit();
                const eps = if (!c.strict) BigRat.zero else if (is_upper) BigRat.neg_one else BigRat.one;
                var abs_l = try lead.abs(self.allocator);
                defer abs_l.deinit();
                const scale = try abs_l.inv(self.allocator);
                q_owned = false;
                try self.assertTabBound(sv, is_upper, .{ .q = q, .eps = eps }, ci, scale);
                self.synced_constraints += 1;
            }
        }

        const SimplexOutcome = union(enum) {
            sat,
            unsat: struct { conflict_r: usize, violated_upper: bool },
            unknown,
        };

        fn runSimplex(self: *IncTableau, max_pivots: u32, pivot_counter: *u64) Allocator.Error!SimplexOutcome {
            var pivots: u32 = 0;
            while (pivots < max_pivots) : (pivots += 1) {
                var leave_r: ?usize = null;
                var best_bv: u32 = std.math.maxInt(u32);
                var violated_upper = true;
                for (0..self.rows.items.len) |r| {
                    const bv = self.basic_var.items[r];
                    if (self.upper.items[bv]) |*ub| {
                        if ((try DeltaRat.order(self.allocator, &self.vals.items[bv], &ub.val)) == .gt) {
                            if (bv < best_bv) {
                                best_bv = bv;
                                leave_r = r;
                                violated_upper = true;
                            }
                            continue;
                        }
                    }
                    if (self.lower.items[bv]) |*lb| {
                        if ((try DeltaRat.order(self.allocator, &self.vals.items[bv], &lb.val)) == .lt) {
                            if (bv < best_bv) {
                                best_bv = bv;
                                leave_r = r;
                                violated_upper = false;
                            }
                        }
                    }
                }
                const piv_r = leave_r orelse return .sat;

                var enter_col: ?u32 = null;
                for (self.rows.items[piv_r].items) |*e| {
                    if (e.coeff.isZero()) continue;
                    const need_inc_col = if (violated_upper) e.coeff.isNeg() else e.coeff.isPos();
                    const can_enter = blk: {
                        if (need_inc_col) {
                            if (self.upper.items[e.col]) |*ub| {
                                break :blk (try DeltaRat.order(self.allocator, &self.vals.items[e.col], &ub.val)) == .lt;
                            }
                            break :blk true;
                        } else {
                            if (self.lower.items[e.col]) |*lb| {
                                break :blk (try DeltaRat.order(self.allocator, &self.vals.items[e.col], &lb.val)) == .gt;
                            }
                            break :blk true;
                        }
                    };
                    if (can_enter) {
                        if (enter_col == null or e.col < enter_col.?) {
                            enter_col = e.col;
                        }
                    }
                }
                const ev = enter_col orelse return .{ .unsat = .{ .conflict_r = piv_r, .violated_upper = violated_upper } };
                const bv = self.basic_var.items[piv_r];
                const target = if (violated_upper) &self.upper.items[bv].?.val else &self.lower.items[bv].?.val;
                try self.pivotAndUpdate(piv_r, ev, target);
                pivot_counter.* += 1;
            }
            return .unknown;
        }

        fn addFarkasWeight(allocator: Allocator, list: *std.ArrayList(FarkasEntry), ci: usize, w_in: BigRat) Allocator.Error!void {
            var w = w_in;
            var owned = true;
            errdefer if (owned) w.deinit();
            if (w.isZero()) {
                w.deinit();
                owned = false;
                return;
            }
            for (list.items) |*fe| {
                if (fe.constraint_idx == ci) {
                    const sum = try BigRat.add(allocator, &fe.coeff, &w);
                    w.deinit();
                    owned = false;
                    fe.coeff.deinit();
                    fe.coeff = sum;
                    return;
                }
            }
            try list.append(allocator, .{ .constraint_idx = ci, .coeff = w });
            owned = false;
        }

        fn extractDirectFarkas(self: *const IncTableau, dc: *const DirectConflict) Allocator.Error!FarkasCertificate {
            var entries: std.ArrayList(FarkasEntry) = .empty;
            errdefer {
                for (entries.items) |*fe| fe.deinit();
                entries.deinit(self.allocator);
            }
            switch (dc.*) {
                .trivial => |ci| {
                    try addFarkasWeight(self.allocator, &entries, ci, BigRat.one);
                },
                .opposite_bounds => |*ob| {
                    try addFarkasWeight(self.allocator, &entries, ob.lo_idx, try ob.lo_scale.clone(self.allocator));
                    try addFarkasWeight(self.allocator, &entries, ob.hi_idx, try ob.hi_scale.clone(self.allocator));
                },
            }
            return .{ .entries = try entries.toOwnedSlice(self.allocator) };
        }

        fn extractRowFarkas(self: *const IncTableau, conflict_r: usize, violated_upper: bool) Allocator.Error!FarkasCertificate {
            const bv = self.basic_var.items[conflict_r];
            var entries: std.ArrayList(FarkasEntry) = .empty;
            errdefer {
                for (entries.items) |*fe| fe.deinit();
                entries.deinit(self.allocator);
            }
            const bv_bound = if (violated_upper) &self.upper.items[bv].? else &self.lower.items[bv].?;
            try addFarkasWeight(self.allocator, &entries, bv_bound.constraint_idx, try bv_bound.scale.clone(self.allocator));

            for (self.rows.items[conflict_r].items) |*e| {
                if (e.coeff.isZero()) continue;
                const uses_lower = if (violated_upper) e.coeff.isPos() else e.coeff.isNeg();
                const col_bound = if (uses_lower) &self.lower.items[e.col].? else &self.upper.items[e.col].?;
                var abs_a = try e.coeff.abs(self.allocator);
                defer abs_a.deinit();
                const w = try BigRat.mul(self.allocator, &abs_a, &col_bound.scale);
                try addFarkasWeight(self.allocator, &entries, col_bound.constraint_idx, w);
            }
            return .{ .entries = try entries.toOwnedSlice(self.allocator) };
        }

        fn materializeWitness(self: *const IncTableau) Allocator.Error!PrimalWitness {
            var best_delta = BigRat.one;
            defer best_delta.deinit();

            const total = self.tab_to_orig.items.len;
            for (0..total) |v| {
                if (self.upper.items[v]) |*ub| {
                    const cq = try BigRat.order(self.allocator, &self.vals.items[v].q, &ub.val.q);
                    if (cq == .lt) {
                        const ce = try BigRat.order(self.allocator, &self.vals.items[v].eps, &ub.val.eps);
                        if (ce == .gt) {
                            var num = try BigRat.sub(self.allocator, &ub.val.q, &self.vals.items[v].q);
                            defer num.deinit();
                            var den = try BigRat.sub(self.allocator, &self.vals.items[v].eps, &ub.val.eps);
                            defer den.deinit();
                            var ratio = try BigRat.div(self.allocator, &num, &den);
                            defer ratio.deinit();
                            var two = BigRat.fromSmallInt(2);
                            var cand = try BigRat.div(self.allocator, &ratio, &two);
                            errdefer cand.deinit();
                            if ((try BigRat.order(self.allocator, &cand, &best_delta)) == .lt) {
                                best_delta.deinit();
                                best_delta = cand;
                            } else {
                                cand.deinit();
                            }
                        }
                    }
                }
                if (self.lower.items[v]) |*lb| {
                    const cq = try BigRat.order(self.allocator, &self.vals.items[v].q, &lb.val.q);
                    if (cq == .gt) {
                        const ce = try BigRat.order(self.allocator, &self.vals.items[v].eps, &lb.val.eps);
                        if (ce == .lt) {
                            var num = try BigRat.sub(self.allocator, &self.vals.items[v].q, &lb.val.q);
                            defer num.deinit();
                            var den = try BigRat.sub(self.allocator, &lb.val.eps, &self.vals.items[v].eps);
                            defer den.deinit();
                            var ratio = try BigRat.div(self.allocator, &num, &den);
                            defer ratio.deinit();
                            var two = BigRat.fromSmallInt(2);
                            var cand = try BigRat.div(self.allocator, &ratio, &two);
                            errdefer cand.deinit();
                            if ((try BigRat.order(self.allocator, &cand, &best_delta)) == .lt) {
                                best_delta.deinit();
                                best_delta = cand;
                            } else {
                                cand.deinit();
                            }
                        }
                    }
                }
            }

            const n = self.orig_to_tab.items.len;
            const out = try self.allocator.alloc(BigRat, n);
            var built: usize = 0;
            errdefer {
                for (out[0..built]) |*w| w.deinit();
                if (n > 0) self.allocator.free(out);
            }
            for (0..n) |j| {
                const tv = self.orig_to_tab.items[j];
                var prod = try BigRat.mul(self.allocator, &best_delta, &self.vals.items[tv].eps);
                defer prod.deinit();
                out[j] = try BigRat.add(self.allocator, &self.vals.items[tv].q, &prod);
                built = j + 1;
            }
            return .{ .values = out };
        }

        fn unwindBounds(self: *IncTableau, target_len: usize) void {
            while (self.bound_trail.items.len > target_len) {
                const undo = self.bound_trail.pop().?;
                if (undo.is_upper) {
                    if (self.upper.items[undo.tab_v]) |*cur| cur.deinit();
                    self.upper.items[undo.tab_v] = undo.prev;
                } else {
                    if (self.lower.items[undo.tab_v]) |*cur| cur.deinit();
                    self.lower.items[undo.tab_v] = undo.prev;
                }
            }
        }

        fn swapRows(self: *IncTableau, r1: usize, r2: usize) void {
            if (r1 == r2) return;
            for (self.rows.items[r1].items) |e| {
                for (self.col_rows.items[e.col].items) |*rp| {
                    if (rp.* == r1) {
                        rp.* = std.math.maxInt(usize);
                        break;
                    }
                }
            }
            for (self.rows.items[r2].items) |e| {
                for (self.col_rows.items[e.col].items) |*rp| {
                    if (rp.* == r2) {
                        rp.* = r1;
                        break;
                    }
                }
            }
            for (self.rows.items[r1].items) |e| {
                for (self.col_rows.items[e.col].items) |*rp| {
                    if (rp.* == std.math.maxInt(usize)) {
                        rp.* = r2;
                        break;
                    }
                }
            }
            const bv1 = self.basic_var.items[r1];
            const bv2 = self.basic_var.items[r2];
            self.basic_var.items[r1] = bv2;
            self.basic_var.items[r2] = bv1;
            self.var_row.items[bv1] = r2;
            self.var_row.items[bv2] = r1;
            const tmp = self.rows.items[r1];
            self.rows.items[r1] = self.rows.items[r2];
            self.rows.items[r2] = tmp;
        }

        fn isTransientSlack(self: *const IncTableau, tab_v: u32, mark_tab_vars: usize) bool {
            return tab_v >= mark_tab_vars and self.tab_to_orig.items[tab_v] == null;
        }

        /// Zero-allocation scope unwind (`pop()`): restores exact bound trail & records lazy Steinitz prune!
        fn popScopeZeroAlloc(self: *IncTableau, mark: ScopeMark) void {
            self.unwindBounds(mark.inc_bound_trail_len);
            if (!mark.inc_had_direct_conflict) {
                if (self.direct_conflict) |*dc| dc.deinit();
                self.direct_conflict = null;
            }
            if (self.synced_constraints > mark.constraints_len) {
                self.synced_constraints = mark.constraints_len;
            }
            if (mark.inc_num_tab_vars < self.pending_prune_tab_vars) {
                self.pending_prune_tab_vars = mark.inc_num_tab_vars;
                self.pending_prune_rows = mark.inc_num_rows;
                self.pending_prune_orig_vars = mark.num_vars;
            }
        }

        /// Flushes any pending transient slack-row Steinitz exchange & pruning (propagates `OutOfMemory` cleanly!).
        fn flushPendingPrune(self: *IncTableau) Allocator.Error!void {
            if (self.pending_prune_tab_vars >= self.tab_to_orig.items.len) {
                self.pending_prune_tab_vars = std.math.maxInt(usize);
                self.pending_prune_rows = std.math.maxInt(usize);
                self.pending_prune_orig_vars = std.math.maxInt(usize);
                return;
            }
            const target_tab_vars = self.pending_prune_tab_vars;
            const target_rows = self.pending_prune_rows;
            const target_orig_vars = self.pending_prune_orig_vars;

            // Steinitz exchange: pivot every non-basic transient slack back into the basis
            // with zero delta (`target = null`) so all permanent rows & values remain exact!
            while (true) {
                var pair: ?struct { r: usize, sv: u32 } = null;
                var v: usize = target_tab_vars;
                outer: while (v < self.tab_to_orig.items.len) : (v += 1) {
                    const sv: u32 = @intCast(v);
                    if (!self.isTransientSlack(sv, target_tab_vars)) continue;
                    if (self.var_row.items[sv] != null) continue;
                    for (self.col_rows.items[sv].items) |r| {
                        if (!self.isTransientSlack(self.basic_var.items[r], target_tab_vars)) {
                            pair = .{ .r = r, .sv = sv };
                            break :outer;
                        }
                    }
                }
                if (pair) |pp| {
                    try self.pivotAndUpdate(pp.r, pp.sv, null);
                } else {
                    break;
                }
            }

            // Move all transient-slack rows into `target_rows .. self.rows.items.len`:
            var back = self.rows.items.len;
            var front: usize = 0;
            while (front < target_rows) : (front += 1) {
                if (self.isTransientSlack(self.basic_var.items[front], target_tab_vars)) {
                    while (back > target_rows and self.isTransientSlack(self.basic_var.items[back - 1], target_tab_vars)) {
                        back -= 1;
                    }
                    if (back > target_rows) {
                        back -= 1;
                        self.swapRows(front, back);
                    }
                }
            }

            // Drop all transient rows from the tail:
            while (self.rows.items.len > target_rows) {
                const r = self.rows.items.len - 1;
                const bv = self.basic_var.pop().?;
                self.var_row.items[bv] = null;
                var row = self.rows.pop().?;
                for (row.items) |*e| {
                    self.removeColRow(e.col, r);
                    e.coeff.deinit();
                }
                row.deinit(self.allocator);
            }

            // Drop transient `row_defs`:
            while (self.row_defs.items.len > 0 and self.row_defs.items[self.row_defs.items.len - 1].sv >= target_tab_vars) {
                var rd = self.row_defs.pop().?;
                rd.deinit(self.allocator);
            }

            // Shrink transient tableau variables:
            while (self.tab_to_orig.items.len > target_tab_vars) {
                _ = self.tab_to_orig.pop();
                _ = self.var_row.pop();
                var cr = self.col_rows.pop().?;
                cr.deinit(self.allocator);
                var val = self.vals.pop().?;
                val.deinit();
                var popped_lo = self.lower.pop().?;
                if (popped_lo) |*lb| lb.deinit();
                var popped_hi = self.upper.pop().?;
                if (popped_hi) |*ub| ub.deinit();
            }
            self.orig_to_tab.shrinkRetainingCapacity(target_orig_vars);
            self.pending_prune_tab_vars = std.math.maxInt(usize);
            self.pending_prune_rows = std.math.maxInt(usize);
            self.pending_prune_orig_vars = std.math.maxInt(usize);

            // Restore the Dutertre-de Moura invariant: every non-basic variable must lie within its bounds!
            for (0..self.tab_to_orig.items.len) |v_idx| {
                const tv: u32 = @intCast(v_idx);
                if (self.var_row.items[tv] != null) continue;
                if (self.lower.items[tv]) |*lb| {
                    if ((try DeltaRat.order(self.allocator, &self.vals.items[tv], &lb.val)) == .lt) {
                        try self.updateNonBasic(tv, try lb.val.clone(self.allocator));
                    }
                }
                if (self.upper.items[tv]) |*ub| {
                    if ((try DeltaRat.order(self.allocator, &self.vals.items[tv], &ub.val)) == .gt) {
                        try self.updateNonBasic(tv, try ub.val.clone(self.allocator));
                    }
                }
            }
        }
    };

    /// Saves an incremental checkpoint (`push()`), preserving the warm factored Dual Simplex basis
    /// and bound trail so subsequent `push`/`assert`/`checkIncremental`/`pop` reuse the basis in `O(Δ)`!
    pub fn push(self: *RationalSimplex) Allocator.Error!void {
        // Lazily initialize & sync outer-scope constraints into `self.inc` BEFORE capturing the
        // checkpoint so outer constraints remain permanently factored across repeated inner `push`/`pop` cycles!
        const it = try self.ensureIncSynced();
        try self.scope_marks.append(self.allocator, .{
            .constraints_len = self.constraints.items.len,
            .num_vars = self.num_vars,
            .has_inc = true,
            .inc_bound_trail_len = it.bound_trail.items.len,
            .inc_num_tab_vars = it.tab_to_orig.items.len,
            .inc_num_rows = it.rows.items.len,
            .inc_synced_constraints = it.synced_constraints,
            .inc_had_direct_conflict = it.direct_conflict != null,
        });
    }

    /// Restores the most recent incremental checkpoint (`pop()`) with ZERO heap allocations,
    /// unwinding the bound trail and scheduling lazy Steinitz exchange on the next synced call!
    pub fn pop(self: *RationalSimplex) void {
        const mark = self.scope_marks.pop() orelse return;
        while (self.constraints.items.len > mark.constraints_len) {
            var popped = self.constraints.pop().?;
            popped.deinit(self.allocator);
        }
        self.num_vars = mark.num_vars;
        if (self.inc) |*it| {
            if (!mark.has_inc) {
                it.deinit();
                self.inc = null;
            } else {
                it.popScopeZeroAlloc(mark);
            }
        }
    }

    fn ensureIncSynced(self: *RationalSimplex) Allocator.Error!*IncTableau {
        if (self.inc == null) {
            self.inc = IncTableau.init(self.allocator);
        }
        const it = &self.inc.?;
        it.flushPendingPrune() catch |err| {
            it.deinit();
            self.inc = null;
            return err;
        };
        try it.syncConstraints(self.num_vars, self.constraints.items);
        return it;
    }

    /// Incremental exact-rational Dual Simplex check reusing the persistent warm basis across
    /// `push()`/`pop()` and new constraint assertions, independently verifying every SAT witness & Farkas proof!
    pub fn checkIncremental(self: *RationalSimplex) Allocator.Error!SolveResult {
        self.inc_checks += 1;
        if (self.constraints.items.len == 0) {
            const vals = try self.allocator.alloc(BigRat, self.num_vars);
            for (vals) |*v| v.* = BigRat.zero;
            return .{ .sat = .{ .values = vals } };
        }
        const it = try self.ensureIncSynced();
        if (it.direct_conflict) |*dc| {
            var cert = try it.extractDirectFarkas(dc);
            errdefer cert.deinit(self.allocator);
            const ok = try verifyFarkasCertificate(self.allocator, self.constraints.items, self.num_vars, &cert);
            if (!ok) {
                cert.deinit(self.allocator);
                return .unknown;
            }
            return .{ .unsat = cert };
        }

        const outcome = try it.runSimplex(self.max_pivots, &self.inc_pivots);
        switch (outcome) {
            .sat => {
                var witness = try it.materializeWitness();
                errdefer witness.deinit(self.allocator);
                const ok = try verifyPrimalWitness(self.allocator, self.constraints.items, &witness);
                if (!ok) {
                    witness.deinit(self.allocator);
                    return .unknown;
                }
                return .{ .sat = witness };
            },
            .unsat => |u| {
                var cert = try it.extractRowFarkas(u.conflict_r, u.violated_upper);
                errdefer cert.deinit(self.allocator);
                const ok = try verifyFarkasCertificate(self.allocator, self.constraints.items, self.num_vars, &cert);
                if (!ok) {
                    cert.deinit(self.allocator);
                    return .unknown;
                }
                return .{ .unsat = cert };
            },
            .unknown => return .unknown,
        }
    }

    fn appendUniqueReason(allocator: Allocator, list: *std.ArrayList(usize), ci: usize) Allocator.Error!void {
        for (list.items) |existing| if (existing == ci) return;
        try list.append(allocator, ci);
    }

    fn mergeReasonLists(allocator: Allocator, dst: *std.ArrayList(usize), src: []const usize) Allocator.Error!void {
        for (src) |ci| try appendUniqueReason(allocator, dst, ci);
    }

    /// Exact-rational row-level bound-tightening theory propagation (FBBT over the incremental Simplex tableau).
    /// Returns either newly tightened `DerivedBound`s (with exact original constraint reasons) or a verified
    /// `FarkasCertificate` if propagation detects infeasibility!
    pub fn propagateBounds(self: *RationalSimplex, max_rounds: u32) Allocator.Error!PropagateResult {
        const it = try self.ensureIncSynced();
        if (it.direct_conflict) |*dc| {
            var cert = try it.extractDirectFarkas(dc);
            errdefer cert.deinit(self.allocator);
            if (try verifyFarkasCertificate(self.allocator, self.constraints.items, self.num_vars, &cert)) {
                return .{ .conflict = cert };
            }
            cert.deinit(self.allocator);
        }

        const total = it.tab_to_orig.items.len;
        if (total == 0 or it.rows.items.len == 0) return .{ .ok = &.{} };

        const prop_lo = try self.allocator.alloc(?DeltaRat, total);
        defer {
            for (prop_lo) |*v| if (v.*) |*dr| dr.deinit();
            self.allocator.free(prop_lo);
        }
        @memset(prop_lo, null);

        const prop_hi = try self.allocator.alloc(?DeltaRat, total);
        defer {
            for (prop_hi) |*v| if (v.*) |*dr| dr.deinit();
            self.allocator.free(prop_hi);
        }
        @memset(prop_hi, null);

        const lo_reasons = try self.allocator.alloc(std.ArrayList(usize), total);
        defer {
            for (lo_reasons) |*r| r.deinit(self.allocator);
            self.allocator.free(lo_reasons);
        }
        for (lo_reasons) |*r| r.* = .empty;

        const hi_reasons = try self.allocator.alloc(std.ArrayList(usize), total);
        defer {
            for (hi_reasons) |*r| r.deinit(self.allocator);
            self.allocator.free(hi_reasons);
        }
        for (hi_reasons) |*r| r.* = .empty;

        for (0..total) |v| {
            if (it.lower.items[v]) |*lb| {
                prop_lo[v] = try lb.val.clone(self.allocator);
                try lo_reasons[v].append(self.allocator, lb.constraint_idx);
            }
            if (it.upper.items[v]) |*ub| {
                prop_hi[v] = try ub.val.clone(self.allocator);
                try hi_reasons[v].append(self.allocator, ub.constraint_idx);
            }
        }

        var round: u32 = 0;
        var detected_conflict = false;
        while (round < max_rounds and !detected_conflict) : (round += 1) {
            var changed = false;
            for (0..it.rows.items.len) |r| {
                const bv = it.basic_var.items[r];
                const row = it.rows.items[r].items;
                if (row.len == 0) continue;

                // 1. Forward propagation onto basic var `x_bv = sum_j a_j x_j`:
                {
                    var all_hi = true;
                    for (row) |e| {
                        const need_hi = e.coeff.isPos();
                        if ((need_hi and prop_hi[e.col] == null) or (!need_hi and prop_lo[e.col] == null)) {
                            all_hi = false;
                            break;
                        }
                    }
                    if (all_hi) {
                        var sum = DeltaRat.zero;
                        defer sum.deinit();
                        for (row) |*e| {
                            const bnd = if (e.coeff.isPos()) &prop_hi[e.col].? else &prop_lo[e.col].?;
                            const nxt = try DeltaRat.addMulScalar(self.allocator, &sum, &e.coeff, bnd);
                            sum.deinit();
                            sum = nxt;
                        }
                        const tighter = if (prop_hi[bv]) |*cur|
                            (try DeltaRat.order(self.allocator, &sum, cur)) == .lt
                        else
                            true;
                        if (tighter) {
                            var new_r: std.ArrayList(usize) = .empty;
                            errdefer new_r.deinit(self.allocator);
                            for (row) |e| {
                                const src = if (e.coeff.isPos()) hi_reasons[e.col].items else lo_reasons[e.col].items;
                                try mergeReasonLists(self.allocator, &new_r, src);
                            }
                            const cloned = try sum.clone(self.allocator);
                            if (prop_hi[bv]) |*old| old.deinit();
                            prop_hi[bv] = cloned;
                            hi_reasons[bv].deinit(self.allocator);
                            hi_reasons[bv] = new_r;
                            changed = true;
                            if (prop_lo[bv]) |*lb| {
                                if ((try DeltaRat.order(self.allocator, &prop_hi[bv].?, lb)) == .lt) {
                                    detected_conflict = true;
                                    break;
                                }
                            }
                        }
                    }

                    var all_lo = true;
                    for (row) |e| {
                        const need_lo = e.coeff.isPos();
                        if ((need_lo and prop_lo[e.col] == null) or (!need_lo and prop_hi[e.col] == null)) {
                            all_lo = false;
                            break;
                        }
                    }
                    if (all_lo) {
                        var sum = DeltaRat.zero;
                        defer sum.deinit();
                        for (row) |*e| {
                            const bnd = if (e.coeff.isPos()) &prop_lo[e.col].? else &prop_hi[e.col].?;
                            const nxt = try DeltaRat.addMulScalar(self.allocator, &sum, &e.coeff, bnd);
                            sum.deinit();
                            sum = nxt;
                        }
                        const tighter = if (prop_lo[bv]) |*cur|
                            (try DeltaRat.order(self.allocator, &sum, cur)) == .gt
                        else
                            true;
                        if (tighter) {
                            var new_r: std.ArrayList(usize) = .empty;
                            errdefer new_r.deinit(self.allocator);
                            for (row) |e| {
                                const src = if (e.coeff.isPos()) lo_reasons[e.col].items else hi_reasons[e.col].items;
                                try mergeReasonLists(self.allocator, &new_r, src);
                            }
                            const cloned = try sum.clone(self.allocator);
                            if (prop_lo[bv]) |*old| old.deinit();
                            prop_lo[bv] = cloned;
                            lo_reasons[bv].deinit(self.allocator);
                            lo_reasons[bv] = new_r;
                            changed = true;
                            if (prop_hi[bv]) |*ub| {
                                if ((try DeltaRat.order(self.allocator, &prop_lo[bv].?, ub)) == .gt) {
                                    detected_conflict = true;
                                    break;
                                }
                            }
                        }
                    }
                }

                // 2. Backward propagation onto each non-basic `x_k` in `row`:
                //    `a_k * x_k = x_bv - sum_{j != k} a_j * x_j`
                if (prop_hi[bv] != null) {
                    // Upper bound on `a_k * x_k`: needs `prop_hi[bv]` and minimizing bound on every `j != k`!
                    var miss_cnt: usize = 0;
                    var miss_idx: usize = 0;
                    for (row, 0..) |e, ei| {
                        const need_lo = e.coeff.isPos();
                        if ((need_lo and prop_lo[e.col] == null) or (!need_lo and prop_hi[e.col] == null)) {
                            miss_cnt += 1;
                            miss_idx = ei;
                            if (miss_cnt > 1) break;
                        }
                    }
                    if (miss_cnt <= 1) {
                        const start_i = if (miss_cnt == 1) miss_idx else 0;
                        const end_i = if (miss_cnt == 1) miss_idx + 1 else row.len;
                        for (start_i..end_i) |ki| {
                            const ek = &row[ki];
                            var rhs_acc = try prop_hi[bv].?.clone(self.allocator);
                            defer rhs_acc.deinit();
                            for (row, 0..) |*ej, ji| {
                                if (ji == ki) continue;
                                var neg_aj = try ej.coeff.neg(self.allocator);
                                defer neg_aj.deinit();
                                const bnd = if (ej.coeff.isPos()) &prop_lo[ej.col].? else &prop_hi[ej.col].?;
                                const nxt = try DeltaRat.addMulScalar(self.allocator, &rhs_acc, &neg_aj, bnd);
                                rhs_acc.deinit();
                                rhs_acc = nxt;
                            }
                            // `ek.coeff * x_k <= rhs_acc`:
                            var cand = try DeltaRat.divScalar(self.allocator, &rhs_acc, &ek.coeff);
                            var cand_owned = true;
                            defer if (cand_owned) cand.deinit();
                            const derives_upper = ek.coeff.isPos();
                            if (derives_upper) {
                                const tighter = if (prop_hi[ek.col]) |*cur|
                                    (try DeltaRat.order(self.allocator, &cand, cur)) == .lt
                                else
                                    true;
                                if (tighter) {
                                    var new_r: std.ArrayList(usize) = .empty;
                                    errdefer new_r.deinit(self.allocator);
                                    try mergeReasonLists(self.allocator, &new_r, hi_reasons[bv].items);
                                    for (row, 0..) |ej, ji| {
                                        if (ji == ki) continue;
                                        const src = if (ej.coeff.isPos()) lo_reasons[ej.col].items else hi_reasons[ej.col].items;
                                        try mergeReasonLists(self.allocator, &new_r, src);
                                    }
                                    if (prop_hi[ek.col]) |*old| old.deinit();
                                    prop_hi[ek.col] = cand;
                                    cand_owned = false;
                                    hi_reasons[ek.col].deinit(self.allocator);
                                    hi_reasons[ek.col] = new_r;
                                    changed = true;
                                    if (prop_lo[ek.col]) |*lb| {
                                        if ((try DeltaRat.order(self.allocator, &prop_hi[ek.col].?, lb)) == .lt) {
                                            detected_conflict = true;
                                            break;
                                        }
                                    }
                                }
                            } else {
                                const tighter = if (prop_lo[ek.col]) |*cur|
                                    (try DeltaRat.order(self.allocator, &cand, cur)) == .gt
                                else
                                    true;
                                if (tighter) {
                                    var new_r: std.ArrayList(usize) = .empty;
                                    errdefer new_r.deinit(self.allocator);
                                    try mergeReasonLists(self.allocator, &new_r, hi_reasons[bv].items);
                                    for (row, 0..) |ej, ji| {
                                        if (ji == ki) continue;
                                        const src = if (ej.coeff.isPos()) lo_reasons[ej.col].items else hi_reasons[ej.col].items;
                                        try mergeReasonLists(self.allocator, &new_r, src);
                                    }
                                    if (prop_lo[ek.col]) |*old| old.deinit();
                                    prop_lo[ek.col] = cand;
                                    cand_owned = false;
                                    lo_reasons[ek.col].deinit(self.allocator);
                                    lo_reasons[ek.col] = new_r;
                                    changed = true;
                                    if (prop_hi[ek.col]) |*ub| {
                                        if ((try DeltaRat.order(self.allocator, &prop_lo[ek.col].?, ub)) == .gt) {
                                            detected_conflict = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if (detected_conflict) break;

                if (prop_lo[bv] != null) {
                    // Lower bound on `a_k * x_k`: needs `prop_lo[bv]` and maximizing bound on every `j != k`!
                    var miss_cnt: usize = 0;
                    var miss_idx: usize = 0;
                    for (row, 0..) |e, ei| {
                        const need_hi = e.coeff.isPos();
                        if ((need_hi and prop_hi[e.col] == null) or (!need_hi and prop_lo[e.col] == null)) {
                            miss_cnt += 1;
                            miss_idx = ei;
                            if (miss_cnt > 1) break;
                        }
                    }
                    if (miss_cnt <= 1) {
                        const start_i = if (miss_cnt == 1) miss_idx else 0;
                        const end_i = if (miss_cnt == 1) miss_idx + 1 else row.len;
                        for (start_i..end_i) |ki| {
                            const ek = &row[ki];
                            var rhs_acc = try prop_lo[bv].?.clone(self.allocator);
                            defer rhs_acc.deinit();
                            for (row, 0..) |*ej, ji| {
                                if (ji == ki) continue;
                                var neg_aj = try ej.coeff.neg(self.allocator);
                                defer neg_aj.deinit();
                                const bnd = if (ej.coeff.isPos()) &prop_hi[ej.col].? else &prop_lo[ej.col].?;
                                const nxt = try DeltaRat.addMulScalar(self.allocator, &rhs_acc, &neg_aj, bnd);
                                rhs_acc.deinit();
                                rhs_acc = nxt;
                            }
                            // `ek.coeff * x_k >= rhs_acc`:
                            var cand = try DeltaRat.divScalar(self.allocator, &rhs_acc, &ek.coeff);
                            var cand_owned = true;
                            defer if (cand_owned) cand.deinit();
                            const derives_lower = ek.coeff.isPos();
                            if (derives_lower) {
                                const tighter = if (prop_lo[ek.col]) |*cur|
                                    (try DeltaRat.order(self.allocator, &cand, cur)) == .gt
                                else
                                    true;
                                if (tighter) {
                                    var new_r: std.ArrayList(usize) = .empty;
                                    errdefer new_r.deinit(self.allocator);
                                    try mergeReasonLists(self.allocator, &new_r, lo_reasons[bv].items);
                                    for (row, 0..) |ej, ji| {
                                        if (ji == ki) continue;
                                        const src = if (ej.coeff.isPos()) hi_reasons[ej.col].items else lo_reasons[ej.col].items;
                                        try mergeReasonLists(self.allocator, &new_r, src);
                                    }
                                    if (prop_lo[ek.col]) |*old| old.deinit();
                                    prop_lo[ek.col] = cand;
                                    cand_owned = false;
                                    lo_reasons[ek.col].deinit(self.allocator);
                                    lo_reasons[ek.col] = new_r;
                                    changed = true;
                                    if (prop_hi[ek.col]) |*ub| {
                                        if ((try DeltaRat.order(self.allocator, &prop_lo[ek.col].?, ub)) == .gt) {
                                            detected_conflict = true;
                                            break;
                                        }
                                    }
                                }
                            } else {
                                const tighter = if (prop_hi[ek.col]) |*cur|
                                    (try DeltaRat.order(self.allocator, &cand, cur)) == .lt
                                else
                                    true;
                                if (tighter) {
                                    var new_r: std.ArrayList(usize) = .empty;
                                    errdefer new_r.deinit(self.allocator);
                                    try mergeReasonLists(self.allocator, &new_r, lo_reasons[bv].items);
                                    for (row, 0..) |ej, ji| {
                                        if (ji == ki) continue;
                                        const src = if (ej.coeff.isPos()) hi_reasons[ej.col].items else lo_reasons[ej.col].items;
                                        try mergeReasonLists(self.allocator, &new_r, src);
                                    }
                                    if (prop_hi[ek.col]) |*old| old.deinit();
                                    prop_hi[ek.col] = cand;
                                    cand_owned = false;
                                    hi_reasons[ek.col].deinit(self.allocator);
                                    hi_reasons[ek.col] = new_r;
                                    changed = true;
                                    if (prop_lo[ek.col]) |*lb| {
                                        if ((try DeltaRat.order(self.allocator, &prop_hi[ek.col].?, lb)) == .lt) {
                                            detected_conflict = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if (detected_conflict) break;
            }
            if (!changed) break;
        }

        if (detected_conflict) {
            if (try self.extractMinimalFarkasConflict()) |cert| {
                return .{ .conflict = cert };
            }
        }

        // Collect all newly tightened bounds on structural variables `0..num_vars`:
        var out: std.ArrayList(DerivedBound) = .empty;
        errdefer {
            for (out.items) |*b| b.deinit(self.allocator);
            out.deinit(self.allocator);
        }
        for (0..it.orig_to_tab.items.len) |orig_v| {
            const tv = it.orig_to_tab.items[orig_v];
            if (prop_hi[tv]) |*ph| {
                const strictly_new = if (it.upper.items[tv]) |*old_u|
                    (try DeltaRat.order(self.allocator, ph, &old_u.val)) == .lt
                else
                    true;
                if (strictly_new) {
                    var b_copy = try ph.q.clone(self.allocator);
                    errdefer b_copy.deinit();
                    const r_copy = try self.allocator.dupe(usize, hi_reasons[tv].items);
                    errdefer self.allocator.free(r_copy);
                    try out.append(self.allocator, .{
                        .var_id = @intCast(orig_v),
                        .is_upper = true,
                        .bound = b_copy,
                        .strict = ph.eps.isNeg(),
                        .reasons = r_copy,
                    });
                }
            }
            if (prop_lo[tv]) |*pl| {
                const strictly_new = if (it.lower.items[tv]) |*old_l|
                    (try DeltaRat.order(self.allocator, pl, &old_l.val)) == .gt
                else
                    true;
                if (strictly_new) {
                    var b_copy = try pl.q.clone(self.allocator);
                    errdefer b_copy.deinit();
                    const r_copy = try self.allocator.dupe(usize, lo_reasons[tv].items);
                    errdefer self.allocator.free(r_copy);
                    try out.append(self.allocator, .{
                        .var_id = @intCast(orig_v),
                        .is_upper = false,
                        .bound = b_copy,
                        .strict = pl.eps.isPos(),
                        .reasons = r_copy,
                    });
                }
            }
        }
        return .{ .ok = try out.toOwnedSlice(self.allocator) };
    }

    /// Extracts an inclusion-minimal (IIS) Farkas UNSAT core strictly verified via exact `BigRat`
    /// `verifyFarkasCertificate` (`y > 0`, `y^T A = 0`, `y^T b < 0` or `y^T b == 0` with strict).
    /// Returns `null` if the current constraint set is satisfiable or unknown.
    pub fn extractMinimalFarkasConflict(self: *RationalSimplex) Allocator.Error!?FarkasCertificate {
        var init_res = try self.checkIncremental();
        switch (init_res) {
            .sat, .unknown => {
                init_res.deinit(self.allocator);
                return null;
            },
            .unsat => {},
        }
        var best_cert = init_res.unsat;
        errdefer best_cert.deinit(self.allocator);

        if (best_cert.entries.len <= 1) return best_cert;

        // Check if any constraint in `best_cert` is trivially UNSAT by itself:
        for (best_cert.entries) |fe| {
            const c = self.constraints.items[fe.constraint_idx];
            if (c.terms.len == 0) {
                const violated = if (c.strict) !c.rhs.isPos() else c.rhs.isNeg();
                if (violated) {
                    const one_e = try self.allocator.alloc(FarkasEntry, 1);
                    one_e[0] = .{ .constraint_idx = fe.constraint_idx, .coeff = BigRat.one };
                    best_cert.deinit(self.allocator);
                    best_cert = .{ .entries = one_e };
                    return best_cert;
                }
            }
        }
        if (best_cert.entries.len == 2) return best_cert;

        // Deletion-based IIS minimization over ONLY the small Farkas support (`<= dim + 1` constraints):
        var support: std.ArrayList(usize) = .empty;
        defer support.deinit(self.allocator);
        for (best_cert.entries) |fe| {
            try appendUniqueReason(self.allocator, &support, fe.constraint_idx);
        }
        const kept = try self.allocator.alloc(bool, support.items.len);
        defer self.allocator.free(kept);
        @memset(kept, true);

        for (0..support.items.len) |drop_i| {
            if (!kept[drop_i]) continue;
            kept[drop_i] = false;

            var sub = RationalSimplex.init(self.allocator);
            defer sub.deinit();
            sub.max_pivots = self.max_pivots;
            sub.ensureVars(self.num_vars);

            var sub_to_pos: std.ArrayList(usize) = .empty;
            defer sub_to_pos.deinit(self.allocator);
            for (support.items, 0..) |orig_ci, pos| {
                if (!kept[pos]) continue;
                const c = self.constraints.items[orig_ci];
                try sub.addConstraint(c.terms, &c.rhs, c.strict);
                try sub_to_pos.append(self.allocator, pos);
            }
            if (sub_to_pos.items.len == 0) {
                kept[drop_i] = true;
                continue;
            }

            var sub_res = try sub.solve();
            switch (sub_res) {
                .unsat => |*sub_cert| {
                    defer sub_cert.deinit(self.allocator);
                    // Remap `sub_cert` back to original constraint indices and shrink `kept` to its exact support!
                    const remapped = try self.allocator.alloc(FarkasEntry, sub_cert.entries.len);
                    var built: usize = 0;
                    errdefer {
                        for (remapped[0..built]) |*re| re.deinit();
                        if (sub_cert.entries.len > 0) self.allocator.free(remapped);
                    }
                    for (sub_cert.entries, 0..) |se, idx| {
                        const orig_pos = sub_to_pos.items[se.constraint_idx];
                        remapped[idx] = .{
                            .constraint_idx = support.items[orig_pos],
                            .coeff = try se.coeff.clone(self.allocator),
                        };
                        built = idx + 1;
                    }
                    var cand_cert: FarkasCertificate = .{ .entries = remapped };
                    if (try verifyFarkasCertificate(self.allocator, self.constraints.items, self.num_vars, &cand_cert)) {
                        @memset(kept, false);
                        for (sub_cert.entries) |se| {
                            kept[sub_to_pos.items[se.constraint_idx]] = true;
                        }
                        best_cert.deinit(self.allocator);
                        best_cert = cand_cert;
                    } else {
                        cand_cert.deinit(self.allocator);
                        kept[drop_i] = true;
                    }
                },
                .sat, .unknown => {
                    sub_res.deinit(self.allocator);
                    kept[drop_i] = true;
                },
            }
        }

        if (!(try verifyFarkasCertificate(self.allocator, self.constraints.items, self.num_vars, &best_cert))) {
            best_cert.deinit(self.allocator);
            return null;
        }
        return best_cert;
    }

    /// Generates an exact Gomory Mixed-Integer (GMI) cut from basic integer row `r` when ALL non-basic
    /// variables in `rows[r]` are slack variables currently at their upper bounds (`y_k = u_k - s_k >= 0`)!
    /// Returns `true` and appends the valid cut to `cuts_out` if a strict cutting plane was generated.
    fn tryDeriveGmiCut(
        allocator: Allocator,
        tab: *const TableauState,
        constraints: []const Constraint,
        r: usize,
        cuts_out: *std.ArrayList(Constraint),
    ) Allocator.Error!bool {
        const bv = tab.basic_var[r];
        if (bv >= tab.n) return false;
        // Require `val[bv].eps == 0` and fractional `val[bv].q`:
        if (!tab.vals[bv].eps.isZero() or tab.vals[bv].q.isInt()) return false;
        // Check EVERY non-basic entry `e` in `rows[r]` is a non-strict slack `e.col >= tab.n` at its upper bound!
        for (tab.rows[r].items) |*e| {
            if (e.coeff.isZero()) continue;
            if (e.col < tab.n) return false;
            const ci = e.col - tab.n;
            if (ci >= constraints.len or constraints[ci].strict) return false;
            const ub = &(tab.upper[e.col] orelse return false);
            if ((try DeltaRat.order(allocator, &tab.vals[e.col], ub)) != .eq) return false;
        }
        // `x_b = sum a_j s_j` with `y_j = u_j - s_j >= 0` => `x_b + sum a_j y_j = val(x_b) = floor + f0` (`0 < f0 < 1`).
        // Valid GMI cut for ANY continuous `y_j >= 0`:
        //   `sum_{a_j > 0} (a_j / f0) * (u_j - s_j) + sum_{a_j < 0} (-a_j / (1 - f0)) * (u_j - s_j) >= 1`
        // Equivalently (`sum w_j s_j <= (sum w_j u_j) - 1`, where `w_j = a_j/f0` if `a_j > 0`, `-a_j/(1-f0)` if `a_j < 0`)!
        var f0 = try tab.vals[bv].q.frac(allocator);
        defer f0.deinit();
        if (f0.isZero()) return false;
        var one_minus_f0 = try BigRat.sub(allocator, &BigRat.one, &f0);
        defer one_minus_f0.deinit();
        if (one_minus_f0.isZero()) return false;

        const lhs_coeffs = try allocator.alloc(BigRat, tab.n);
        defer {
            for (lhs_coeffs) |*c| c.deinit();
            if (tab.n > 0) allocator.free(lhs_coeffs);
        }
        for (lhs_coeffs) |*c| c.* = BigRat.zero;

        var rhs_acc = BigRat.neg_one; // starts at `-1`
        defer rhs_acc.deinit();

        for (tab.rows[r].items) |*e| {
            if (e.coeff.isZero()) continue;
            var w = if (e.coeff.isPos())
                try BigRat.div(allocator, &e.coeff, &f0)
            else blk: {
                var neg_a = try e.coeff.neg(allocator);
                defer neg_a.deinit();
                break :blk try BigRat.div(allocator, &neg_a, &one_minus_f0);
            };
            defer w.deinit();

            const c = constraints[e.col - tab.n];
            for (c.terms) |t| {
                var prod = try BigRat.mul(allocator, &w, &t.coeff);
                defer prod.deinit();
                const next = try BigRat.add(allocator, &lhs_coeffs[t.var_id], &prod);
                lhs_coeffs[t.var_id].deinit();
                lhs_coeffs[t.var_id] = next;
            }
            var rprod = try BigRat.mul(allocator, &w, &c.rhs);
            defer rprod.deinit();
            const next_r = try BigRat.add(allocator, &rhs_acc, &rprod);
            rhs_acc.deinit();
            rhs_acc = next_r;
        }

        var cut_terms: std.ArrayList(Term) = .empty;
        errdefer {
            for (cut_terms.items) |*t| t.deinit();
            cut_terms.deinit(allocator);
        }
        for (lhs_coeffs, 0..) |*c, vid| {
            if (!c.isZero()) {
                var cc = try c.clone(allocator);
                errdefer cc.deinit();
                try cut_terms.append(allocator, .{ .var_id = @intCast(vid), .coeff = cc });
            }
        }
        var rhs_copy = try rhs_acc.clone(allocator);
        errdefer rhs_copy.deinit();
        const owned = try cut_terms.toOwnedSlice(allocator);
        errdefer {
            for (owned) |*t| t.deinit();
            if (owned.len > 0) allocator.free(owned);
        }
        try cuts_out.append(allocator, .{ .terms = owned, .rhs = rhs_copy, .strict = false });
        return true;
    }

    /// Exact Mixed-Integer `QF_LIRA` Feasibility Solver (`Int` + `Real` variables) combining
    /// exact `RationalSimplex` LP relaxations, exact Gomory Mixed-Integer (GMI) cuts, and Branch-and-Bound!
    /// - Returns `.sat(witness)` ONLY when `verifyPrimalWitness` passes AND every `is_int[v]` is an exact integer.
    /// - Returns `.unsat` ONLY when EVERY branch in the complete search tree is proved LP-infeasible with verified Farkas certificates.
    /// - Returns `.unknown` whenever the cut/branch/pivot budget is exhausted without a complete refutation.
    pub fn solveMixedInteger(
        self: *const RationalSimplex,
        is_int: []const bool,
        max_gmi_rounds: u32,
        max_branch_nodes: u32,
    ) Allocator.Error!MixedResult {
        var any_int = false;
        for (0..@min(self.num_vars, is_int.len)) |v| {
            if (is_int[v]) {
                any_int = true;
                break;
            }
        }
        if (!any_int) {
            var res = try self.solve();
            return switch (res) {
                .sat => |w| .{ .sat = w },
                .unsat => {
                    res.deinit(self.allocator);
                    return .unsat;
                },
                .unknown => .unknown,
            };
        }

        // Phase 1: Exact root GMI cutting-plane rounds before Branch-and-Bound!
        var work = RationalSimplex.init(self.allocator);
        defer work.deinit();
        work.ensureVars(self.num_vars);
        work.max_pivots = self.max_pivots;
        for (self.constraints.items) |c| {
            try work.addConstraint(c.terms, &c.rhs, c.strict);
        }

        var gmi_round: u32 = 0;
        while (gmi_round < max_gmi_rounds) : (gmi_round += 1) {
            var tab = try TableauState.init(self.allocator, work.num_vars, work.constraints.items);
            defer tab.deinit();
            const st = try tab.runSimplex(work.max_pivots);
            switch (st) {
                .unknown => return .unknown,
                .unsat => {
                    var cert = try tab.extractFarkas();
                    defer cert.deinit(self.allocator);
                    if (try verifyFarkasCertificate(self.allocator, work.constraints.items, work.num_vars, &cert)) {
                        return .unsat;
                    }
                    return .unknown;
                },
                .sat => {
                    var w = try tab.materializeWitness();
                    var w_owned = true;
                    errdefer if (w_owned) w.deinit(self.allocator);
                    if (!(try verifyPrimalWitness(self.allocator, self.constraints.items, &w))) {
                        w.deinit(self.allocator);
                        w_owned = false;
                        return .unknown;
                    }
                    var all_int = true;
                    for (0..@min(work.num_vars, is_int.len)) |v| {
                        if (is_int[v] and !w.values[v].isInt()) {
                            all_int = false;
                            break;
                        }
                    }
                    if (all_int) {
                        w_owned = false;
                        return .{ .sat = w };
                    }
                    w.deinit(self.allocator);
                    w_owned = false;

                    var new_cuts: std.ArrayList(Constraint) = .empty;
                    defer {
                        for (new_cuts.items) |*nc| nc.deinit(self.allocator);
                        new_cuts.deinit(self.allocator);
                    }
                    for (0..tab.m) |r| {
                        const bv = tab.basic_var[r];
                        if (bv < work.num_vars and bv < is_int.len and is_int[bv]) {
                            _ = try tryDeriveGmiCut(self.allocator, &tab, work.constraints.items, r, &new_cuts);
                        }
                    }
                    if (new_cuts.items.len == 0) break;
                    for (new_cuts.items) |nc| {
                        try work.addConstraint(nc.terms, &nc.rhs, nc.strict);
                    }
                },
            }
        }

        // Phase 2: Exact Depth-First Branch-and-Bound over `work`!
        const BranchBound = struct {
            var_id: u32,
            is_upper: bool,
            bound: BigInt,
        };
        const Node = struct {
            bounds: []BranchBound,
            fn deinit(nd: *@This(), alloc: Allocator) void {
                for (nd.bounds) |*b| b.bound.deinit();
                if (nd.bounds.len > 0) alloc.free(nd.bounds);
            }
        };

        var stack: std.ArrayList(Node) = .empty;
        defer {
            for (stack.items) |*nd| nd.deinit(self.allocator);
            stack.deinit(self.allocator);
        }
        try stack.append(self.allocator, .{ .bounds = &.{} });

        var nodes_explored: u32 = 0;
        var hit_incomplete = false;

        while (stack.items.len > 0) {
            if (nodes_explored >= max_branch_nodes) {
                hit_incomplete = true;
                break;
            }
            var cur = stack.pop().?;
            defer cur.deinit(self.allocator);
            nodes_explored += 1;

            // Push branch bounds incrementally onto `work`'s warm Dual Simplex basis and pop via `defer`:
            try work.push();
            defer work.pop();
            for (cur.bounds) |b| {
                const coeff = if (b.is_upper) BigRat.one else BigRat.neg_one;
                const t = [_]Term{.{ .var_id = b.var_id, .coeff = coeff }};
                var rhs = if (b.is_upper)
                    BigRat{ .num = try b.bound.clone(self.allocator), .den = BigInt.one }
                else
                    BigRat{ .num = try b.bound.neg(self.allocator), .den = BigInt.one };
                defer rhs.deinit();
                try work.addLe(&t, &rhs);
            }

            var lp_res = try work.checkIncremental();
            switch (lp_res) {
                .unsat => {
                    lp_res.deinit(self.allocator);
                    continue;
                },
                .unknown => {
                    hit_incomplete = true;
                    continue;
                },
                .sat => |*w| {
                    var w_owned = true;
                    errdefer if (w_owned) w.deinit(self.allocator);
                    // Pick first fractional integer variable:
                    var frac_v: ?usize = null;
                    for (0..@min(work.num_vars, is_int.len)) |v| {
                        if (is_int[v] and !w.values[v].isInt()) {
                            frac_v = v;
                            break;
                        }
                    }
                    if (frac_v == null) {
                        const verified = try verifyPrimalWitness(self.allocator, self.constraints.items, w);
                        if (verified) {
                            const out_w = w.*;
                            w_owned = false;
                            return .{ .sat = out_w };
                        }
                        w.deinit(self.allocator);
                        w_owned = false;
                        hit_incomplete = true;
                        continue;
                    }
                    const fv = frac_v.?;
                    var fl = try w.values[fv].floor(self.allocator);
                    defer fl.deinit();
                    var cl = try w.values[fv].ceil(self.allocator);
                    defer cl.deinit();
                    w.deinit(self.allocator);
                    w_owned = false;

                    // Push right child (`x_fv >= ceil`) and left child (`x_fv <= floor`):
                    for ([_]struct { is_up: bool, val: *const BigInt }{
                        .{ .is_up = false, .val = &cl },
                        .{ .is_up = true, .val = &fl },
                    }) |br| {
                        const nb = try self.allocator.alloc(BranchBound, cur.bounds.len + 1);
                        var built_b: usize = 0;
                        errdefer {
                            for (nb[0..built_b]) |*bb| bb.bound.deinit();
                            self.allocator.free(nb);
                        }
                        for (cur.bounds, 0..) |cb, bi| {
                            nb[bi] = .{
                                .var_id = cb.var_id,
                                .is_upper = cb.is_upper,
                                .bound = try cb.bound.clone(self.allocator),
                            };
                            built_b = bi + 1;
                        }
                        nb[cur.bounds.len] = .{
                            .var_id = @intCast(fv),
                            .is_upper = br.is_up,
                            .bound = try br.val.clone(self.allocator),
                        };
                        built_b = cur.bounds.len + 1;
                        try stack.append(self.allocator, .{ .bounds = nb });
                    }
                },
            }
        }

        if (hit_incomplete) return .unknown;
        return .unsat;
    }

    // -----------------------------------------------------------------------
    // Phase 20 (`v1.10.0`): Exact Incremental `QF_LIA` / `QF_LIRA` Generalized
    // GMI Cuts + Integer FBBT + Push/Pop Branch-and-Bound with Minimal Farkas IIS
    // -----------------------------------------------------------------------

    const ProvEntry = struct {
        orig_deps: []usize,
        branch_mask: u64,
        deep_branch: bool,

        fn deinit(self: *ProvEntry, alloc: Allocator) void {
            if (self.orig_deps.len > 0) alloc.free(self.orig_deps);
            self.orig_deps = &.{};
        }
    };

    const IncGmiCut = struct {
        terms: []Term,
        rhs: BigRat,
        reason_cidxs: []usize,

        fn deinit(self: *IncGmiCut, alloc: Allocator) void {
            for (self.terms) |*t| t.deinit();
            if (self.terms.len > 0) alloc.free(self.terms);
            self.terms = &.{};
            self.rhs.deinit();
            if (self.reason_cidxs.len > 0) alloc.free(self.reason_cidxs);
            self.reason_cidxs = &.{};
        }
    };

    /// Generalized exact Gomory Mixed-Integer (GMI) cut directly from the live `IncTableau` row `r`!
    /// Handles BOTH structural & slack non-basic variables at EITHER lower OR upper non-strict bounds,
    /// applies Balas-Cornuéjols exact integer variable strengthening (`f_j/f_0` vs `(1-f_j)/(1-f_0)`),
    /// primitive-normalizes the resulting cut to coprime integer coefficients, enforces a coefficient
    /// bit-width cap, and records exact active-bound constraint provenance for Farkas/IIS core tracking!
    fn tryDeriveIncGmiCut(
        allocator: Allocator,
        it: *const IncTableau,
        num_vars: usize,
        is_int: []const bool,
        r: usize,
        max_coeff_bits: usize,
    ) Allocator.Error!?IncGmiCut {
        const bv = it.basic_var.items[r];
        const orig_b = it.tab_to_orig.items[bv] orelse return null;
        if (orig_b >= num_vars or orig_b >= is_int.len or !is_int[orig_b]) return null;
        if (!it.vals.items[bv].eps.isZero() or it.vals.items[bv].q.isInt()) return null;

        var f0 = try it.vals.items[bv].q.frac(allocator);
        defer f0.deinit();
        if (f0.isZero()) return null;
        var one_minus_f0 = try BigRat.sub(allocator, &BigRat.one, &f0);
        defer one_minus_f0.deinit();
        if (one_minus_f0.isZero()) return null;

        const row = it.rows.items[r].items;
        const lhs_coeffs = try allocator.alloc(BigRat, num_vars);
        defer {
            for (lhs_coeffs) |*c| c.deinit();
            if (num_vars > 0) allocator.free(lhs_coeffs);
        }
        for (lhs_coeffs) |*c| c.* = BigRat.zero;

        var rhs_acc = BigRat.neg_one; // starts at `-1`
        defer rhs_acc.deinit();

        var reasons: std.ArrayList(usize) = .empty;
        defer reasons.deinit(allocator);

        for (row) |*e| {
            if (e.coeff.isZero()) continue;
            const col = e.col;

            var at_lower = false;
            var at_upper = false;
            var bound_ptr: ?*const BoundEntry = null;
            if (it.lower.items[col]) |*lb| {
                if (lb.val.eps.isZero() and (try DeltaRat.order(allocator, &it.vals.items[col], &lb.val)) == .eq) {
                    at_lower = true;
                    bound_ptr = lb;
                }
            }
            if (!at_lower) {
                if (it.upper.items[col]) |*ub| {
                    if (ub.val.eps.isZero() and (try DeltaRat.order(allocator, &it.vals.items[col], &ub.val)) == .eq) {
                        at_upper = true;
                        bound_ptr = ub;
                    }
                }
            }
            if (!at_lower and !at_upper) return null;
            const be = bound_ptr.?;

            // Look up `col`'s structural form (`orig_v` or `row_defs` slack) and check integrality of `y_j`:
            var rd_ptr: ?*const RowDef = null;
            var col_is_int = false;
            if (it.tab_to_orig.items[col]) |oj| {
                col_is_int = (oj < is_int.len and is_int[oj]);
            } else {
                for (it.row_defs.items) |*rd| {
                    if (rd.sv == col) {
                        rd_ptr = rd;
                        break;
                    }
                }
                if (rd_ptr == null) return null;
                col_is_int = true;
                for (rd_ptr.?.terms) |t| {
                    if (t.var_id >= is_int.len or !is_int[t.var_id] or !t.coeff.isInt()) {
                        col_is_int = false;
                        break;
                    }
                }
            }
            const y_is_int = col_is_int and be.val.q.isInt();

            try appendUniqueReason(allocator, &reasons, be.constraint_idx);

            // `x_b + sum g_j y_j = b_0`: `g_j = -a_j` if lower bound (`x_j = l_j + y_j`), `+a_j` if upper (`x_j = u_j - y_j`)!
            var g_j = if (at_lower) try e.coeff.neg(allocator) else try e.coeff.clone(allocator);
            defer g_j.deinit();

            var pi_j = BigRat.zero;
            defer pi_j.deinit();
            if (y_is_int) {
                var f_j = try g_j.frac(allocator);
                defer f_j.deinit();
                if (!f_j.isZero()) {
                    if ((try BigRat.order(allocator, &f_j, &f0)) != .gt) {
                        pi_j = try BigRat.div(allocator, &f_j, &f0);
                    } else {
                        var one_m_fj = try BigRat.sub(allocator, &BigRat.one, &f_j);
                        defer one_m_fj.deinit();
                        pi_j = try BigRat.div(allocator, &one_m_fj, &one_minus_f0);
                    }
                }
            } else {
                if (g_j.isPos()) {
                    pi_j = try BigRat.div(allocator, &g_j, &f0);
                } else if (g_j.isNeg()) {
                    var neg_g = try g_j.neg(allocator);
                    defer neg_g.deinit();
                    pi_j = try BigRat.div(allocator, &neg_g, &one_minus_f0);
                }
            }

            if (pi_j.isZero()) continue;

            // `-sum pi_j y_j <= -1`:
            //   lower (`y_j = x_j - l_j`): `-pi_j * x_j` on LHS, `-pi_j * l_j` on RHS!
            //   upper (`y_j = u_j - x_j`): `+pi_j * x_j` on LHS, `+pi_j * u_j` on RHS!
            var signed_pi = if (at_lower) try pi_j.neg(allocator) else try pi_j.clone(allocator);
            defer signed_pi.deinit();

            if (it.tab_to_orig.items[col]) |oj| {
                const nxt = try BigRat.add(allocator, &lhs_coeffs[oj], &signed_pi);
                lhs_coeffs[oj].deinit();
                lhs_coeffs[oj] = nxt;
            } else {
                for (rd_ptr.?.terms) |t| {
                    var prod = try BigRat.mul(allocator, &signed_pi, &t.coeff);
                    defer prod.deinit();
                    const nxt = try BigRat.add(allocator, &lhs_coeffs[t.var_id], &prod);
                    lhs_coeffs[t.var_id].deinit();
                    lhs_coeffs[t.var_id] = nxt;
                }
            }
            var rprod = try BigRat.mul(allocator, &signed_pi, &be.val.q);
            defer rprod.deinit();
            const nxt_r = try BigRat.add(allocator, &rhs_acc, &rprod);
            rhs_acc.deinit();
            rhs_acc = nxt_r;
        }

        // Verify strict violation at the current fractional LP point (`lhs(x*) > rhs`)!
        {
            var cur_lhs = BigRat.zero;
            defer cur_lhs.deinit();
            for (lhs_coeffs, 0..) |*c, vid| {
                if (c.isZero()) continue;
                const tv = it.orig_to_tab.items[vid];
                var prod = try BigRat.mul(allocator, c, &it.vals.items[tv].q);
                defer prod.deinit();
                const nxt = try BigRat.add(allocator, &cur_lhs, &prod);
                cur_lhs.deinit();
                cur_lhs = nxt;
            }
            if ((try BigRat.order(allocator, &cur_lhs, &rhs_acc)) != .gt) return null;
        }

        // Primitive integer normalization: clear denominators via LCM, divide by positive GCD of numerators!
        var scale_lcm = try rhs_acc.den.clone(allocator);
        defer scale_lcm.deinit();
        for (lhs_coeffs) |*c| {
            if (c.isZero()) continue;
            var g = try BigInt.gcd(allocator, &scale_lcm, &c.den);
            defer g.deinit();
            var q = try BigInt.divExact(allocator, &scale_lcm, &g);
            defer q.deinit();
            const nxt = try BigInt.mul(allocator, &q, &c.den);
            scale_lcm.deinit();
            scale_lcm = nxt;
            if (scale_lcm.bitCountAbs() > max_coeff_bits) return null;
        }

        var scale_rat = BigRat{ .num = try scale_lcm.clone(allocator), .den = BigInt.one };
        defer scale_rat.deinit();

        var norm_rhs = try BigRat.mul(allocator, &rhs_acc, &scale_rat);
        defer norm_rhs.deinit();
        if (norm_rhs.num.bitCountAbs() > max_coeff_bits) return null;

        var g_num = BigInt.zero;
        defer g_num.deinit();
        for (lhs_coeffs) |*c| {
            if (c.isZero()) continue;
            const sc = try BigRat.mul(allocator, c, &scale_rat);
            c.deinit();
            c.* = sc;
            if (c.num.bitCountAbs() > max_coeff_bits) return null;
            var ca = try c.num.abs(allocator);
            defer ca.deinit();
            if (g_num.isZero()) {
                g_num.deinit();
                g_num = try ca.clone(allocator);
            } else {
                const ng = try BigInt.gcd(allocator, &g_num, &ca);
                g_num.deinit();
                g_num = ng;
            }
        }
        // Divide out positive GCD of LHS numerators (and tighten RHS to `floor(norm_rhs / g_num)` when all LHS vars are integer!):
        if (!g_num.isZero() and !g_num.isOne()) {
            var all_cut_vars_int = true;
            for (lhs_coeffs, 0..) |*c, vid| {
                if (!c.isZero() and (vid >= is_int.len or !is_int[vid])) {
                    all_cut_vars_int = false;
                    break;
                }
            }
            var g_rat = BigRat{ .num = try g_num.clone(allocator), .den = BigInt.one };
            defer g_rat.deinit();
            if (all_cut_vars_int) {
                for (lhs_coeffs) |*c| {
                    if (c.isZero()) continue;
                    const divd = try BigRat.div(allocator, c, &g_rat);
                    c.deinit();
                    c.* = divd;
                }
                var rdiv = try BigRat.div(allocator, &norm_rhs, &g_rat);
                defer rdiv.deinit();
                const rfl = try rdiv.floor(allocator);
                norm_rhs.deinit();
                norm_rhs = BigRat{ .num = rfl, .den = BigInt.one };
            } else if (norm_rhs.isInt()) {
                var rabs = try norm_rhs.num.abs(allocator);
                defer rabs.deinit();
                var g_all = try BigInt.gcd(allocator, &g_num, &rabs);
                defer g_all.deinit();
                if (!g_all.isZero() and !g_all.isOne()) {
                    var ga_rat = BigRat{ .num = try g_all.clone(allocator), .den = BigInt.one };
                    defer ga_rat.deinit();
                    for (lhs_coeffs) |*c| {
                        if (c.isZero()) continue;
                        const divd = try BigRat.div(allocator, c, &ga_rat);
                        c.deinit();
                        c.* = divd;
                    }
                    const rdiv = try BigRat.div(allocator, &norm_rhs, &ga_rat);
                    norm_rhs.deinit();
                    norm_rhs = rdiv;
                }
            }
        }

        var cut_terms: std.ArrayList(Term) = .empty;
        errdefer {
            for (cut_terms.items) |*t| t.deinit();
            cut_terms.deinit(allocator);
        }
        for (lhs_coeffs, 0..) |*c, vid| {
            if (!c.isZero()) {
                var cc = try c.clone(allocator);
                errdefer cc.deinit();
                try cut_terms.append(allocator, .{ .var_id = @intCast(vid), .coeff = cc });
            }
        }
        const owned_terms = try cut_terms.toOwnedSlice(allocator);
        errdefer {
            for (owned_terms) |*t| t.deinit();
            if (owned_terms.len > 0) allocator.free(owned_terms);
        }
        var rhs_out = try norm_rhs.clone(allocator);
        errdefer rhs_out.deinit();
        const owned_reasons = try reasons.toOwnedSlice(allocator);
        return .{
            .terms = owned_terms,
            .rhs = rhs_out,
            .reason_cidxs = owned_reasons,
        };
    }

    const BnbUnsatInfo = struct {
        orig_deps: []usize,
        branch_mask: u64,
        deep_branch: bool,

        fn deinit(self: *BnbUnsatInfo, alloc: Allocator) void {
            if (self.orig_deps.len > 0) alloc.free(self.orig_deps);
            self.orig_deps = &.{};
        }
    };

    const BnbOutcome = union(enum) {
        sat: PrimalWitness,
        unsat: BnbUnsatInfo,
        unknown,

        fn deinit(self: *BnbOutcome, alloc: Allocator) void {
            switch (self.*) {
                .sat => |*w| w.deinit(alloc),
                .unsat => |*u| u.deinit(alloc),
                .unknown => {},
            }
            self.* = .unknown;
        }
    };

    const IncBnbCtx = struct {
        rs: *RationalSimplex,
        is_int: []const bool,
        orig_len: usize,
        cfg: MixedConfig,
        prov: std.ArrayList(ProvEntry) = .empty,
        nodes_explored: u32 = 0,
        gmi_cuts_added: u32 = 0,
        backjumps: u32 = 0,

        fn deinit(self: *IncBnbCtx) void {
            for (self.prov.items) |*pe| pe.deinit(self.rs.allocator);
            self.prov.deinit(self.rs.allocator);
        }

        fn popTo(self: *IncBnbCtx) void {
            self.rs.pop();
            const target_prov = if (self.rs.constraints.items.len > self.orig_len)
                self.rs.constraints.items.len - self.orig_len
            else
                0;
            while (self.prov.items.len > target_prov) {
                var popped = self.prov.pop().?;
                popped.deinit(self.rs.allocator);
            }
        }

        fn combineProv(self: *const IncBnbCtx, cidxs: []const usize) Allocator.Error!ProvEntry {
            var deps: std.ArrayList(usize) = .empty;
            errdefer deps.deinit(self.rs.allocator);
            var bmask: u64 = 0;
            var deep = false;
            for (cidxs) |ci| {
                if (ci < self.orig_len) {
                    try appendUniqueReason(self.rs.allocator, &deps, ci);
                } else {
                    const pe = self.prov.items[ci - self.orig_len];
                    bmask |= pe.branch_mask;
                    deep = deep or pe.deep_branch;
                    try mergeReasonLists(self.rs.allocator, &deps, pe.orig_deps);
                }
            }
            std.mem.sort(usize, deps.items, {}, std.sort.asc(usize));
            return .{
                .orig_deps = try deps.toOwnedSlice(self.rs.allocator),
                .branch_mask = bmask,
                .deep_branch = deep,
            };
        }

        fn farkasToUnsatInfo(self: *const IncBnbCtx, cert: *const FarkasCertificate) Allocator.Error!BnbUnsatInfo {
            var cidxs = try self.rs.allocator.alloc(usize, cert.entries.len);
            defer if (cert.entries.len > 0) self.rs.allocator.free(cidxs);
            for (cert.entries, 0..) |fe, i| cidxs[i] = fe.constraint_idx;
            const pe = try self.combineProv(cidxs);
            return .{
                .orig_deps = pe.orig_deps,
                .branch_mask = pe.branch_mask,
                .deep_branch = pe.deep_branch,
            };
        }

        fn addConstraintWithProv(
            self: *IncBnbCtx,
            terms: []const Term,
            rhs: *const BigRat,
            strict: bool,
            pe: ProvEntry,
        ) Allocator.Error!void {
            try self.prov.ensureUnusedCapacity(self.rs.allocator, 1);
            try self.rs.addConstraint(terms, rhs, strict);
            self.prov.appendAssumeCapacity(pe);
        }

        fn pickMostFractionalInt(self: *const IncBnbCtx, w: *const PrimalWitness) Allocator.Error!?struct {
            var_id: usize,
            prefer_floor_first: bool,
        } {
            var best_v: ?usize = null;
            var best_dist = BigRat.zero; // `min(f, 1 - f)` in `(0, 1/2]`; maximize!
            defer best_dist.deinit();
            var best_floor_first = true;
            var half = try BigRat.fromRatio(self.rs.allocator, 1, 2);
            defer half.deinit();

            const limit = @min(self.rs.num_vars, self.is_int.len);
            for (0..limit) |v| {
                if (!self.is_int[v] or w.values[v].isInt()) continue;
                var f = try w.values[v].frac(self.rs.allocator);
                defer f.deinit();
                var one_m_f = try BigRat.sub(self.rs.allocator, &BigRat.one, &f);
                defer one_m_f.deinit();
                const floor_first = (try BigRat.order(self.rs.allocator, &f, &half)) != .gt;
                const d_ptr = if (floor_first) &f else &one_m_f;
                if (best_v == null or (try BigRat.order(self.rs.allocator, d_ptr, &best_dist)) == .gt) {
                    const dc = try d_ptr.clone(self.rs.allocator);
                    best_dist.deinit();
                    best_dist = dc;
                    best_v = v;
                    best_floor_first = floor_first;
                }
            }
            if (best_v) |bv| return .{ .var_id = bv, .prefer_floor_first = best_floor_first };
            return null;
        }

        fn runIntegerFbbt(self: *IncBnbCtx) Allocator.Error!?BnbUnsatInfo {
            var prop = try self.rs.propagateBounds(4);
            defer prop.deinit(self.rs.allocator);
            switch (prop) {
                .conflict => |*cert| {
                    return try self.farkasToUnsatInfo(cert);
                },
                .ok => |bounds| {
                    for (bounds) |*b| {
                        if (b.var_id >= self.is_int.len or !self.is_int[b.var_id]) continue;
                        if (!b.strict and b.bound.isInt()) continue;
                        var int_bnd = if (b.is_upper) blk: {
                            if (b.strict and b.bound.isInt()) {
                                const sub1 = try BigInt.sub(self.rs.allocator, &b.bound.num, &BigInt.one);
                                break :blk BigRat{ .num = sub1, .den = BigInt.one };
                            } else {
                                break :blk BigRat{ .num = try b.bound.floor(self.rs.allocator), .den = BigInt.one };
                            }
                        } else blk: {
                            if (b.strict and b.bound.isInt()) {
                                const add1 = try BigInt.add(self.rs.allocator, &b.bound.num, &BigInt.one);
                                break :blk BigRat{ .num = add1, .den = BigInt.one };
                            } else {
                                break :blk BigRat{ .num = try b.bound.ceil(self.rs.allocator), .den = BigInt.one };
                            }
                        };
                        defer int_bnd.deinit();

                        var pe = try self.combineProv(b.reasons);
                        errdefer pe.deinit(self.rs.allocator);
                        if (b.is_upper) {
                            const t = [_]Term{.{ .var_id = b.var_id, .coeff = BigRat.one }};
                            try self.addConstraintWithProv(&t, &int_bnd, false, pe);
                        } else {
                            var neg_b = try int_bnd.neg(self.rs.allocator);
                            defer neg_b.deinit();
                            const t = [_]Term{.{ .var_id = b.var_id, .coeff = BigRat.neg_one }};
                            try self.addConstraintWithProv(&t, &neg_b, false, pe);
                        }
                    }
                    return null;
                },
            }
        }

        fn searchNode(self: *IncBnbCtx, depth: u32) Allocator.Error!BnbOutcome {
            if (self.nodes_explored >= self.cfg.max_branch_nodes) return .unknown;
            self.nodes_explored += 1;

            // Optional exact integer FBBT bound tightening before LP solve:
            if (self.cfg.enable_fbbt and depth <= self.cfg.max_node_gmi_depth) {
                if (try self.runIntegerFbbt()) |uinfo| {
                    return .{ .unsat = uinfo };
                }
            }

            const gmi_limit: u32 = if (depth == 0)
                self.cfg.max_root_gmi_rounds
            else if (depth <= self.cfg.max_node_gmi_depth)
                self.cfg.max_node_gmi_rounds
            else
                0;

            var gmi_round: u32 = 0;
            while (true) {
                var lp_res = try self.rs.checkIncremental();
                switch (lp_res) {
                    .unknown => return .unknown,
                    .unsat => |*cert| {
                        defer cert.deinit(self.rs.allocator);
                        // Minimize the exact Farkas support before projecting it through cut
                        // provenance. This also removes branch bounds unnecessary to the IIS.
                        if (cert.entries.len > 2) {
                            if (try self.rs.extractMinimalFarkasConflict()) |minimal| {
                                var mc = minimal;
                                defer mc.deinit(self.rs.allocator);
                                return .{ .unsat = try self.farkasToUnsatInfo(&mc) };
                            }
                        }
                        return .{ .unsat = try self.farkasToUnsatInfo(cert) };
                    },
                    .sat => |*w| {
                        var w_owned = true;
                        errdefer if (w_owned) w.deinit(self.rs.allocator);

                        const pick = try self.pickMostFractionalInt(w);
                        if (pick == null) {
                            // Independently certify against ALL ORIGINAL constraints!
                            const ok = try verifyPrimalWitness(self.rs.allocator, self.rs.constraints.items[0..self.orig_len], w);
                            if (ok) {
                                const out_w = w.*;
                                w_owned = false;
                                return .{ .sat = out_w };
                            }
                            w.deinit(self.rs.allocator);
                            w_owned = false;
                            return .unknown;
                        }

                        // Attempt generalized exact GMI cuts directly from live `self.rs.inc`!
                        if (gmi_round < gmi_limit and self.rs.inc != null) {
                            const it = &self.rs.inc.?;
                            var added_any = false;
                            var cuts_this_round: usize = 0;
                            var pending_cuts: std.ArrayList(IncGmiCut) = .empty;
                            defer {
                                for (pending_cuts.items) |*pc| pc.deinit(self.rs.allocator);
                                pending_cuts.deinit(self.rs.allocator);
                            }
                            for (0..it.rows.items.len) |r| {
                                if (cuts_this_round >= self.cfg.max_cuts_per_round) break;
                                if (try tryDeriveIncGmiCut(self.rs.allocator, it, self.rs.num_vars, self.is_int, r, self.cfg.max_cut_coeff_bits)) |cut| {
                                    var c_tmp = cut;
                                    errdefer c_tmp.deinit(self.rs.allocator);
                                    try pending_cuts.append(self.rs.allocator, c_tmp);
                                    cuts_this_round += 1;
                                }
                            }
                            for (pending_cuts.items) |*pc| {
                                var pe = try self.combineProv(pc.reason_cidxs);
                                errdefer pe.deinit(self.rs.allocator);
                                try self.addConstraintWithProv(pc.terms, &pc.rhs, false, pe);
                                self.gmi_cuts_added += 1;
                                added_any = true;
                            }
                            if (added_any) {
                                w.deinit(self.rs.allocator);
                                w_owned = false;
                                gmi_round += 1;
                                continue;
                            }
                        }

                        // Branch on most-fractional integer variable `fv` using TRUE incremental `push`/`pop`!
                        const fv = pick.?.var_id;
                        var fl = try w.values[fv].floor(self.rs.allocator);
                        defer fl.deinit();
                        var cl = try w.values[fv].ceil(self.rs.allocator);
                        defer cl.deinit();
                        w.deinit(self.rs.allocator);
                        w_owned = false;

                        const bit: u64 = if (depth < 64) (@as(u64, 1) << @intCast(depth)) else 0;
                        const is_deep = (depth >= 64);

                        const BranchSpec = struct { is_upper: bool, bound: *const BigInt };
                        const order = if (pick.?.prefer_floor_first)
                            [2]BranchSpec{ .{ .is_upper = true, .bound = &fl }, .{ .is_upper = false, .bound = &cl } }
                        else
                            [2]BranchSpec{ .{ .is_upper = false, .bound = &cl }, .{ .is_upper = true, .bound = &fl } };

                        // Explore Child 1:
                        var uns1: ?BnbUnsatInfo = null;
                        defer if (uns1) |*x| x.deinit(self.rs.allocator);
                        var c1_unknown = false;
                        {
                            try self.rs.push();
                            defer self.popTo();
                            const pe: ProvEntry = .{ .orig_deps = &.{}, .branch_mask = bit, .deep_branch = is_deep };
                            if (order[0].is_upper) {
                                var r_val = BigRat{ .num = try order[0].bound.clone(self.rs.allocator), .den = BigInt.one };
                                defer r_val.deinit();
                                const t = [_]Term{.{ .var_id = @intCast(fv), .coeff = BigRat.one }};
                                try self.addConstraintWithProv(&t, &r_val, false, pe);
                            } else {
                                var r_val = BigRat{ .num = try order[0].bound.neg(self.rs.allocator), .den = BigInt.one };
                                defer r_val.deinit();
                                const t = [_]Term{.{ .var_id = @intCast(fv), .coeff = BigRat.neg_one }};
                                try self.addConstraintWithProv(&t, &r_val, false, pe);
                            }
                            const res1 = try self.searchNode(depth + 1);
                            switch (res1) {
                                .sat => |sat_w| return .{ .sat = sat_w },
                                .unknown => c1_unknown = true,
                                .unsat => |info1| {
                                    // Farkas Conflict-Directed Backjumping: if Child 1 NEVER used this depth's branch bound,
                                    // then Child 2 is ALREADY refuted by the exact same Farkas proof! Skip Child 2!
                                    if (self.cfg.enable_backjump and !is_deep and !info1.deep_branch and (info1.branch_mask & bit) == 0) {
                                        self.backjumps += 1;
                                        return .{ .unsat = info1 };
                                    }
                                    uns1 = info1;
                                },
                            }
                        }

                        // Explore Child 2:
                        var uns2: ?BnbUnsatInfo = null;
                        defer if (uns2) |*x| x.deinit(self.rs.allocator);
                        var c2_unknown = false;
                        {
                            try self.rs.push();
                            defer self.popTo();
                            const pe: ProvEntry = .{ .orig_deps = &.{}, .branch_mask = bit, .deep_branch = is_deep };
                            if (order[1].is_upper) {
                                var r_val = BigRat{ .num = try order[1].bound.clone(self.rs.allocator), .den = BigInt.one };
                                defer r_val.deinit();
                                const t = [_]Term{.{ .var_id = @intCast(fv), .coeff = BigRat.one }};
                                try self.addConstraintWithProv(&t, &r_val, false, pe);
                            } else {
                                var r_val = BigRat{ .num = try order[1].bound.neg(self.rs.allocator), .den = BigInt.one };
                                defer r_val.deinit();
                                const t = [_]Term{.{ .var_id = @intCast(fv), .coeff = BigRat.neg_one }};
                                try self.addConstraintWithProv(&t, &r_val, false, pe);
                            }
                            const res2 = try self.searchNode(depth + 1);
                            switch (res2) {
                                .sat => |sat_w| return .{ .sat = sat_w },
                                .unknown => c2_unknown = true,
                                .unsat => |info2| {
                                    if (self.cfg.enable_backjump and !is_deep and !info2.deep_branch and (info2.branch_mask & bit) == 0) {
                                        self.backjumps += 1;
                                        return .{ .unsat = info2 };
                                    }
                                    uns2 = info2;
                                },
                            }
                        }

                        if (c1_unknown or c2_unknown) return .unknown;

                        // Both branches proved UNSAT -> discharge `x_fv <= fl \/ x_fv >= cl` and merge original cores!
                        var merged: std.ArrayList(usize) = .empty;
                        errdefer merged.deinit(self.rs.allocator);
                        try mergeReasonLists(self.rs.allocator, &merged, uns1.?.orig_deps);
                        try mergeReasonLists(self.rs.allocator, &merged, uns2.?.orig_deps);
                        std.mem.sort(usize, merged.items, {}, std.sort.asc(usize));
                        return .{
                            .unsat = .{
                                .orig_deps = try merged.toOwnedSlice(self.rs.allocator),
                                .branch_mask = (uns1.?.branch_mask | uns2.?.branch_mask) & ~bit,
                                .deep_branch = uns1.?.deep_branch or uns2.?.deep_branch,
                            },
                        };
                    },
                }
            }
        }
    };

    /// Exact Incremental `QF_LIA` / `QF_LIRA` Solver directly on `RationalSimplex`'s live warm Dual Simplex tableau!
    /// Combines generalized integer-strengthened GMI cuts, exact integer FBBT, incremental `push`/`pop`
    /// most-fractional Branch-and-Bound, Farkas conflict-directed backjumping, and minimal Farkas IIS UNSAT cores!
    /// Restores `self`'s constraint list and warm basis cleanly via `push`/`pop` before returning.
    pub fn solveMixedIntegerIncremental(
        self: *RationalSimplex,
        is_int: []const bool,
        cfg: MixedConfig,
    ) Allocator.Error!MixedDetailedResult {
        var any_int = false;
        for (0..@min(self.num_vars, is_int.len)) |v| {
            if (is_int[v]) {
                any_int = true;
                break;
            }
        }
        if (!any_int) {
            var res = try self.checkIncremental();
            switch (res) {
                .sat => |w| return .{ .sat = w },
                .unknown => return .unknown,
                .unsat => |*cert| {
                    defer cert.deinit(self.allocator);
                    var min_cert = (try self.extractMinimalFarkasConflict()) orelse blk: {
                        const cloned = try self.allocator.alloc(FarkasEntry, cert.entries.len);
                        var built: usize = 0;
                        errdefer {
                            for (cloned[0..built]) |*fe| fe.deinit();
                            if (cert.entries.len > 0) self.allocator.free(cloned);
                        }
                        for (cert.entries, 0..) |fe, i| {
                            cloned[i] = .{ .constraint_idx = fe.constraint_idx, .coeff = try fe.coeff.clone(self.allocator) };
                            built = i + 1;
                        }
                        break :blk FarkasCertificate{ .entries = cloned };
                    };
                    errdefer min_cert.deinit(self.allocator);
                    const idxs = try self.allocator.alloc(usize, min_cert.entries.len);
                    for (min_cert.entries, 0..) |fe, i| idxs[i] = fe.constraint_idx;
                    std.mem.sort(usize, idxs, {}, std.sort.asc(usize));
                    return .{ .unsat = .{ .orig_indices = idxs, .root_farkas = min_cert } };
                },
            }
        }

        // Fast root LP check first: if the continuous LP relaxation is ALREADY infeasible,
        // extract a verified inclusion-minimal Farkas IIS directly with 0 cuts and 0 B&B nodes!
        {
            var root_lp = try self.checkIncremental();
            switch (root_lp) {
                .unknown => return .unknown,
                .unsat => |*cert| {
                    defer cert.deinit(self.allocator);
                    var min_cert = (try self.extractMinimalFarkasConflict()) orelse blk: {
                        const cloned = try self.allocator.alloc(FarkasEntry, cert.entries.len);
                        var built: usize = 0;
                        errdefer {
                            for (cloned[0..built]) |*fe| fe.deinit();
                            if (cert.entries.len > 0) self.allocator.free(cloned);
                        }
                        for (cert.entries, 0..) |fe, i| {
                            cloned[i] = .{ .constraint_idx = fe.constraint_idx, .coeff = try fe.coeff.clone(self.allocator) };
                            built = i + 1;
                        }
                        break :blk FarkasCertificate{ .entries = cloned };
                    };
                    errdefer min_cert.deinit(self.allocator);
                    const idxs = try self.allocator.alloc(usize, min_cert.entries.len);
                    for (min_cert.entries, 0..) |fe, i| idxs[i] = fe.constraint_idx;
                    std.mem.sort(usize, idxs, {}, std.sort.asc(usize));
                    return .{ .unsat = .{ .orig_indices = idxs, .root_farkas = min_cert } };
                },
                .sat => |*w| {
                    var all_int = true;
                    for (0..@min(self.num_vars, is_int.len)) |v| {
                        if (is_int[v] and !w.values[v].isInt()) {
                            all_int = false;
                            break;
                        }
                    }
                    if (all_int) {
                        return .{ .sat = w.* };
                    }
                    w.deinit(self.allocator);
                },
            }
        }

        const orig_len = self.constraints.items.len;
        try self.push();
        var ctx: IncBnbCtx = .{
            .rs = self,
            .is_int = is_int,
            .orig_len = orig_len,
            .cfg = cfg,
        };
        defer {
            ctx.popTo();
            ctx.deinit();
        }

        var outcome = try ctx.searchNode(0);
        switch (outcome) {
            .sat => |w| return .{ .sat = w },
            .unknown => return .unknown,
            .unsat => |*uinfo| {
                const orig_idxs = uinfo.orig_deps;
                uinfo.orig_deps = &.{};
                return .{
                    .unsat = .{
                        .orig_indices = orig_idxs,
                        .root_farkas = null,
                        .nodes_explored = ctx.nodes_explored,
                        .gmi_cuts_added = ctx.gmi_cuts_added,
                        .backjumps = ctx.backjumps,
                    },
                };
            },
        }
    }
};

// ===========================================================================
// Built-in Self-Tests (Arithmetic Promotion, Farkas, Hilbert, GMI/LIRA & OOM)
// ===========================================================================

test "rational_simplex: BigInt/BigRat i128 promotion, exact decimals, strict Simplex, Farkas, Hilbert & OOM" {
    const alloc = std.testing.allocator;

    // 1. `0.1 + 0.2 == 0.3` and `1/3 + 1/6 == 1/2`:
    {
        var r1 = try BigRat.parseDecimal(alloc, "0.1");
        defer r1.deinit();
        var r2 = try BigRat.parseDecimal(alloc, "0.2");
        defer r2.deinit();
        var r3 = try BigRat.parseDecimal(alloc, "0.3");
        defer r3.deinit();
        var s = try BigRat.add(alloc, &r1, &r2);
        defer s.deinit();
        try std.testing.expect(BigRat.eql(&s, &r3));
    }

    // 2. Forced `i128 -> BigInt` limb promotion & auto-demotion via GCD:
    {
        var huge = try BigInt.fromInt(alloc, std.math.maxInt(i128));
        defer huge.deinit();
        var sq = try BigInt.mul(alloc, &huge, &huge);
        defer sq.deinit();
        try std.testing.expect(sq == .big);
        var ratio = try BigRat.fromBigIntsOwned(alloc, try sq.clone(alloc), try sq.clone(alloc));
        defer ratio.deinit();
        try std.testing.expect(ratio.isOne());
        try std.testing.expect(ratio.num == .small and ratio.den == .small);
    }

    // 3. Exact strict/non-strict Simplex + Farkas verification (`x > 0, x < 1e-300` SAT; `x > 0, x <= 0` UNSAT):
    {
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const x = rs.addVar();
        const t_pos = [_]Term{.{ .var_id = x, .coeff = BigRat.one }};
        try rs.addGt(&t_pos, &BigRat.zero);
        var tiny = try BigRat.parseDecimal(alloc, "0." ++ ("0" ** 299) ++ "1");
        defer tiny.deinit();
        try rs.addLt(&t_pos, &tiny);
        var res = try rs.solve();
        defer res.deinit(alloc);
        try std.testing.expect(res == .sat);
        try std.testing.expect(res.sat.values[x].isPos());
        try std.testing.expect((try BigRat.order(alloc, &res.sat.values[x], &tiny)) == .lt);
    }
    {
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const x = rs.addVar();
        const t_pos = [_]Term{.{ .var_id = x, .coeff = BigRat.one }};
        try rs.addGt(&t_pos, &BigRat.zero);
        try rs.addLe(&t_pos, &BigRat.zero);
        var res = try rs.solve();
        defer res.deinit(alloc);
        try std.testing.expect(res == .unsat);
        try std.testing.expect(try verifyFarkasCertificate(alloc, rs.constraints.items, rs.num_vars, &res.unsat));
    }

    // 4. Ill-conditioned 6x6 Hilbert matrix system `H_6 * x == b` (triggers huge exact denominators -> `BigInt` promotion mid-pivot!):
    {
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const dim: usize = 6;
        rs.ensureVars(dim);
        for (0..dim) |i| {
            var terms: [dim]Term = undefined;
            var rhs = BigRat.zero;
            defer rhs.deinit();
            for (0..dim) |j| {
                const c = try BigRat.fromRatio(alloc, 1, @intCast(i + j + 1));
                terms[j] = .{ .var_id = @intCast(j), .coeff = c };
                // True solution `x_j = j + 1`!
                var xj = BigRat.fromSmallInt(@intCast(j + 1));
                var p = try BigRat.mul(alloc, &c, &xj);
                defer p.deinit();
                const nr = try BigRat.add(alloc, &rhs, &p);
                rhs.deinit();
                rhs = nr;
            }
            defer for (&terms) |*t| t.deinit();
            try rs.addEq(&terms, &rhs);
        }
        var res = try rs.solve();
        defer res.deinit(alloc);
        try std.testing.expect(res == .sat);
        for (0..dim) |j| {
            const exp = BigRat.fromSmallInt(@intCast(j + 1));
            try std.testing.expect(BigRat.eql(&res.sat.values[j], &exp));
        }
    }

    // 5. Mixed-Integer `QF_LIRA` (`k` Int, `x` Real):
    {
        // UNSAT: `k + x > 0.5`, `x < 0.25`, `k <= 0.5` => `k <= 0` & `k > 0.25` => UNSAT!
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const k = rs.addVar();
        const x = rs.addVar();
        var half = try BigRat.fromRatio(alloc, 1, 2);
        defer half.deinit();
        var quarter = try BigRat.fromRatio(alloc, 1, 4);
        defer quarter.deinit();
        const t_kx = [_]Term{ .{ .var_id = k, .coeff = BigRat.one }, .{ .var_id = x, .coeff = BigRat.one } };
        const t_x = [_]Term{.{ .var_id = x, .coeff = BigRat.one }};
        const t_k = [_]Term{.{ .var_id = k, .coeff = BigRat.one }};
        try rs.addGt(&t_kx, &half);
        try rs.addLt(&t_x, &quarter);
        try rs.addLe(&t_k, &half);
        const mask = [_]bool{ true, false };
        var res = try rs.solveMixedInteger(&mask, 4, 64);
        defer res.deinit(alloc);
        try std.testing.expect(res == .unsat);
    }

    // 6. Exhaustive OOM including mid-pivot `i128 -> BigInt` limb promotion!
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var rs = RationalSimplex.init(a);
            defer rs.deinit();
            const x = rs.addVar();
            const y = rs.addVar();
            var big_c = try BigInt.fromInt(a, 1_000_000_000_000_000_000_000_000);
            defer big_c.deinit();
            var c_sq = try BigInt.mul(a, &big_c, &big_c);
            defer c_sq.deinit();
            var coeff_big = BigRat{ .num = try c_sq.clone(a), .den = BigInt.one };
            defer coeff_big.deinit();
            var coeff_p1 = try BigRat.add(a, &coeff_big, &BigRat.one);
            defer coeff_p1.deinit();

            const t1 = [_]Term{
                .{ .var_id = x, .coeff = coeff_big },
                .{ .var_id = y, .coeff = coeff_p1 },
            };
            const t2 = [_]Term{
                .{ .var_id = x, .coeff = coeff_p1 },
                .{ .var_id = y, .coeff = coeff_big },
            };
            var rhs1 = try BigRat.add(a, &coeff_big, &coeff_p1);
            defer rhs1.deinit();
            try rs.addEq(&t1, &rhs1);
            try rs.addEq(&t2, &rhs1);
            var res = try rs.solve();
            defer res.deinit(a);
            try std.testing.expect(res == .sat);
        }
    }.run, .{});

    // 7. Exhaustive OOM on Mixed-Integer GMI + Branch-and-Bound!
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var rs = RationalSimplex.init(a);
            defer rs.deinit();
            const k = rs.addVar();
            const x = rs.addVar();
            var half = try BigRat.fromRatio(a, 1, 2);
            defer half.deinit();
            var quarter = try BigRat.fromRatio(a, 1, 4);
            defer quarter.deinit();
            const t_kx = [_]Term{ .{ .var_id = k, .coeff = BigRat.one }, .{ .var_id = x, .coeff = BigRat.one } };
            const t_x = [_]Term{.{ .var_id = x, .coeff = BigRat.one }};
            const t_k = [_]Term{.{ .var_id = k, .coeff = BigRat.one }};
            try rs.addGt(&t_kx, &half);
            try rs.addLt(&t_x, &quarter);
            try rs.addLe(&t_k, &half);
            const mask = [_]bool{ true, false };
            var res = try rs.solveMixedInteger(&mask, 2, 16);
            defer res.deinit(a);
            try std.testing.expect(res == .unsat);
        }
    }.run, .{});
}

test "rational_simplex v2 audit fixes: toRealInterval enclosure & OOM, toString/writeSmtlib, parseDecimal edge cases" {
    const alloc = std.testing.allocator;

    // 1. Blocker 4: Exact outward-rounded `BigRat.toRealInterval` enclosure on multi-rounding counterexample
    //    `r = (2^100 + 2^47 - 1) / (2^100 + 2^47 + 1)` plus underflow, overflow, exact dyadics, and non-dyadics!
    {
        var p100 = try BigInt.shiftLeft(alloc, &BigInt.one, 100);
        defer p100.deinit();
        var p47 = try BigInt.shiftLeft(alloc, &BigInt.one, 47);
        defer p47.deinit();
        var base = try BigInt.add(alloc, &p100, &p47);
        defer base.deinit();
        var num = try BigInt.sub(alloc, &base, &BigInt.one);
        defer num.deinit();
        var den = try BigInt.add(alloc, &base, &BigInt.one);
        defer den.deinit();
        var ce = try BigRat.fromBigIntsOwned(alloc, try num.clone(alloc), try den.clone(alloc));
        defer ce.deinit();

        const iv = try ce.toRealInterval(alloc);
        try std.testing.expect(!iv.empty and std.math.isFinite(iv.lo) and std.math.isFinite(iv.hi));
        var r_lo = try BigRat.fromF64Exact(alloc, iv.lo);
        defer r_lo.deinit();
        var r_hi = try BigRat.fromF64Exact(alloc, iv.hi);
        defer r_hi.deinit();
        try std.testing.expect((try BigRat.order(alloc, &r_lo, &ce)) != .gt);
        try std.testing.expect((try BigRat.order(alloc, &ce, &r_hi)) != .gt);

        // Negated counterexample `-ce`:
        var neg_ce = try ce.neg(alloc);
        defer neg_ce.deinit();
        const neg_iv = try neg_ce.toRealInterval(alloc);
        var nr_lo = try BigRat.fromF64Exact(alloc, neg_iv.lo);
        defer nr_lo.deinit();
        var nr_hi = try BigRat.fromF64Exact(alloc, neg_iv.hi);
        defer nr_hi.deinit();
        try std.testing.expect((try BigRat.order(alloc, &nr_lo, &neg_ce)) != .gt);
        try std.testing.expect((try BigRat.order(alloc, &neg_ce, &nr_hi)) != .gt);

        // Positive & negative subnormal underflow (`±1 / 2^2000`):
        var p2000 = try BigInt.shiftLeft(alloc, &BigInt.one, 2000);
        defer p2000.deinit();
        var tiny = BigRat{ .num = BigInt.one, .den = try p2000.clone(alloc) };
        defer tiny.deinit();
        const tiny_iv = try tiny.toRealInterval(alloc);
        try std.testing.expectEqual(@as(f64, 0.0), tiny_iv.lo);
        try std.testing.expectEqual(std.math.floatTrueMin(f64), tiny_iv.hi);

        var neg_tiny = try tiny.neg(alloc);
        defer neg_tiny.deinit();
        const neg_tiny_iv = try neg_tiny.toRealInterval(alloc);
        try std.testing.expectEqual(-std.math.floatTrueMin(f64), neg_tiny_iv.lo);
        try std.testing.expectEqual(@as(f64, 0.0), neg_tiny_iv.hi);

        // Positive & negative overflow (`±2^2000`):
        var huge = BigRat{ .num = try p2000.clone(alloc), .den = BigInt.one };
        defer huge.deinit();
        const huge_iv = try huge.toRealInterval(alloc);
        try std.testing.expectEqual(std.math.floatMax(f64), huge_iv.lo);
        try std.testing.expect(std.math.isPositiveInf(huge_iv.hi));

        var neg_huge = try huge.neg(alloc);
        defer neg_huge.deinit();
        const neg_huge_iv = try neg_huge.toRealInterval(alloc);
        try std.testing.expect(std.math.isNegativeInf(neg_huge_iv.lo));
        try std.testing.expectEqual(-std.math.floatMax(f64), neg_huge_iv.hi);

        // Exact binary64 floatMax:
        var r_fmax = try BigRat.fromF64Exact(alloc, std.math.floatMax(f64));
        defer r_fmax.deinit();
        const fmax_iv = try r_fmax.toRealInterval(alloc);
        try std.testing.expectEqual(std.math.floatMax(f64), fmax_iv.lo);
        try std.testing.expectEqual(std.math.floatMax(f64), fmax_iv.hi);

        // Exhaustive OOM on `toRealInterval` for `1 / 2^200` and counterexample `ce` (ZERO panics, ZERO leaks):
        try std.testing.checkAllAllocationFailures(alloc, struct {
            fn run(a: Allocator) !void {
                var p200 = try BigInt.shiftLeft(a, &BigInt.one, 200);
                defer p200.deinit();
                var r200 = BigRat{ .num = BigInt.one, .den = try p200.clone(a) };
                defer r200.deinit();
                const iv200 = try r200.toRealInterval(a);
                try std.testing.expectEqual(iv200.lo, iv200.hi);
                try std.testing.expect(iv200.lo > 0.0);

                var q100 = try BigInt.shiftLeft(a, &BigInt.one, 100);
                defer q100.deinit();
                var q47 = try BigInt.shiftLeft(a, &BigInt.one, 47);
                defer q47.deinit();
                var qb = try BigInt.add(a, &q100, &q47);
                defer qb.deinit();
                var qn = try BigInt.sub(a, &qb, &BigInt.one);
                errdefer qn.deinit();
                var qd = try BigInt.add(a, &qb, &BigInt.one);
                errdefer qd.deinit();
                var qr = try BigRat.fromBigIntsOwned(a, qn, qd);
                defer qr.deinit();
                const qiv = try qr.toRealInterval(a);
                try std.testing.expect(qiv.lo < qiv.hi and qiv.hi == 1.0);
            }
        }.run, .{});
    }

    // 2. Blocker 6: `BigInt.toString` and `BigRat.writeSmtlib` compile and format `.small` and `.big` values accurately!
    {
        const SmallBufWriter = struct {
            allocator: Allocator,
            list: *std.ArrayList(u8),
            pub fn writeAll(self: *@This(), bytes: []const u8) Allocator.Error!void {
                try self.list.appendSlice(self.allocator, bytes);
            }
            pub fn print(self: *@This(), comptime fmt: []const u8, args: anytype) Allocator.Error!void {
                const s = try std.fmt.allocPrint(self.allocator, fmt, args);
                defer self.allocator.free(s);
                try self.list.appendSlice(self.allocator, s);
            }
        };

        var s_pos = BigInt{ .small = 42 };
        const str_s = try s_pos.toString(alloc);
        defer alloc.free(str_s);
        try std.testing.expectEqualStrings("42", str_s);

        var b_big = try BigInt.parseDecimal(alloc, "10000000000000000000000000000000000000000");
        defer b_big.deinit();
        try std.testing.expect(b_big == .big);
        const str_b = try b_big.toString(alloc);
        defer alloc.free(str_b);
        try std.testing.expectEqualStrings("10000000000000000000000000000000000000000", str_b);

        var r_neg_big = BigRat{ .num = try b_big.neg(alloc), .den = BigInt{ .small = 3 } };
        defer r_neg_big.deinit();
        var buf: std.ArrayList(u8) = .empty;
        defer buf.deinit(alloc);
        var w = SmallBufWriter{ .allocator = alloc, .list = &buf };
        try r_neg_big.writeSmtlib(alloc, &w);
        try std.testing.expectEqualStrings("(- (/ 10000000000000000000000000000000000000000.0 3.0))", buf.items);

        buf.clearRetainingCapacity();
        var r_zero = BigRat.zero;
        try r_zero.writeSmtlib(alloc, &w);
        try std.testing.expectEqualStrings("0.0", buf.items);
    }

    // 3. Blocker 7b: `BigRat.parseDecimal` & `BigInt.parseDecimal` edge cases (`".0"`, `"+10^41"`, malformed rejections)!
    {
        for ([_][]const u8{ ".0", ".000", "-.0", "+.0", "0.", "-0.", "+0.", "0.0" }) |z_txt| {
            var z = try BigRat.parseDecimal(alloc, z_txt);
            defer z.deinit();
            try std.testing.expect(z.isZero());
        }
        var p_half = try BigRat.parseDecimal(alloc, "+.5");
        defer p_half.deinit();
        var half = try BigRat.fromRatio(alloc, 1, 2);
        defer half.deinit();
        try std.testing.expect(BigRat.eql(&p_half, &half));

        var plus_huge = try BigRat.parseDecimal(alloc, "+100000000000000000000000000000000000000000");
        defer plus_huge.deinit();
        var plain_huge = try BigRat.parseDecimal(alloc, "100000000000000000000000000000000000000000");
        defer plain_huge.deinit();
        try std.testing.expect(BigRat.eql(&plus_huge, &plain_huge));

        var bi_plus = try BigInt.parseDecimal(alloc, "+100000000000000000000000000000000000000000");
        defer bi_plus.deinit();
        try std.testing.expect(BigInt.eql(&bi_plus, &plain_huge.num));

        for ([_][]const u8{ "", ".", "+", "-", "+-5", "--5", "++5", ".a", "1.2.3" }) |bad| {
            try std.testing.expectError(error.InvalidNumber, BigRat.parseDecimal(alloc, bad));
        }
        for ([_][]const u8{ "", "+", "-", "+-5", "--5", "++5" }) |bad_i| {
            try std.testing.expectError(error.InvalidNumber, BigInt.parseDecimal(alloc, bad_i));
        }
    }
}

test "v1.9.0 rational_simplex: scientific BigRat, incremental push/pop dual simplex, propagateBounds, minimal Farkas IIS & exhaustive OOM" {
    const alloc = std.testing.allocator;

    // 1. Exact scientific-notation BigRat parsing (`1.0e-400`, `1e-17`, `-2.5e350`):
    {
        var tiny = try BigRat.parseDecimal(alloc, "1.0e-400");
        defer tiny.deinit();
        try std.testing.expect(tiny.isPos());
        try std.testing.expect(BigInt.eql(&tiny.num, &BigInt.one));

        var e17 = try BigRat.parseDecimal(alloc, "1e-17");
        defer e17.deinit();
        var one_plus = try BigRat.add(alloc, &BigRat.one, &e17);
        defer one_plus.deinit();
        try std.testing.expect((try BigRat.order(alloc, &one_plus, &BigRat.one)) == .gt);

        var neg_huge = try BigRat.parseDecimal(alloc, "-2.5e350");
        defer neg_huge.deinit();
        try std.testing.expect(neg_huge.isNeg());
        try std.testing.expect(BigInt.eql(&neg_huge.den, &BigInt.one));

        for ([_][]const u8{ "1e", "1e+", "1e-", "1e1.5", "e5", ".e5", "1e9999999" }) |bad| {
            try std.testing.expectError(error.InvalidNumber, BigRat.parseDecimal(alloc, bad));
        }
    }

    // 2. Incremental `push`/`pop` warm-basis Dual Simplex + `propagateBounds` + `extractMinimalFarkasConflict`:
    {
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const x = rs.addVar();
        const y = rs.addVar();
        const z = rs.addVar();
        const w = rs.addVar();

        var c0 = BigRat.zero;
        var c10 = try BigRat.fromInt(alloc, 10);
        defer c10.deinit();
        var c30 = try BigRat.fromInt(alloc, 30);
        defer c30.deinit();
        var c100 = try BigRat.fromInt(alloc, 100);
        defer c100.deinit();
        var cm1 = try BigRat.fromInt(alloc, -1);
        defer cm1.deinit();
        var cm2 = try BigRat.fromInt(alloc, -2);
        defer cm2.deinit();

        try rs.addGe(&.{.{ .var_id = x, .coeff = BigRat.one }}, &c0);
        try rs.addLe(&.{.{ .var_id = x, .coeff = BigRat.one }}, &c10);
        try rs.addGe(&.{.{ .var_id = y, .coeff = BigRat.one }}, &c0);
        try rs.addLe(&.{.{ .var_id = y, .coeff = BigRat.one }}, &c10);
        try rs.addEq(&.{ .{ .var_id = z, .coeff = BigRat.one }, .{ .var_id = x, .coeff = cm1 }, .{ .var_id = y, .coeff = cm2 } }, &c0);
        try rs.addGe(&.{.{ .var_id = w, .coeff = BigRat.one }}, &c0);
        try rs.addLe(&.{.{ .var_id = w, .coeff = BigRat.one }}, &c100);

        // Bound-tightening propagation infers `z <= 30`!
        var prop = try rs.propagateBounds(8);
        defer prop.deinit(alloc);
        try std.testing.expect(prop == .ok);
        var found_z_ub = false;
        for (prop.ok) |db| {
            if (db.var_id == z and db.is_upper and BigRat.eql(&db.bound, &c30)) found_z_ub = true;
        }
        try std.testing.expect(found_z_ub);

        // Base solve initializes warm basis:
        var r0 = try rs.checkIncremental();
        defer r0.deinit(alloc);
        try std.testing.expect(r0 == .sat);

        // Scoped UNSAT query: `z > 30` -> minimal Farkas IIS excludes `w` & lower bounds!
        try rs.push();
        try rs.addGt(&.{.{ .var_id = z, .coeff = BigRat.one }}, &c30);
        var r1 = try rs.checkIncremental();
        defer r1.deinit(alloc);
        try std.testing.expect(r1 == .unsat);
        try std.testing.expect(try verifyFarkasCertificate(alloc, rs.constraints.items, rs.num_vars, &r1.unsat));

        var min_cert = (try rs.extractMinimalFarkasConflict()).?;
        defer min_cert.deinit(alloc);
        try std.testing.expect(try verifyFarkasCertificate(alloc, rs.constraints.items, rs.num_vars, &min_cert));
        try std.testing.expectEqual(@as(usize, 4), min_cert.entries.len);
        rs.pop();

        // After `pop()`, warm basis is intact and `z == 30` is SAT!
        try rs.push();
        try rs.addEq(&.{.{ .var_id = z, .coeff = BigRat.one }}, &c30);
        var r2 = try rs.checkIncremental();
        defer r2.deinit(alloc);
        try std.testing.expect(r2 == .sat);
        try std.testing.expect(BigRat.eql(&r2.sat.values[z], &c30));
        rs.pop();
    }

    // 3. Exhaustive OOM safety on incremental `push`/`pop`, `propagateBounds`, `extractMinimalFarkasConflict`, & scientific `BigRat.parseDecimal`:
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var sci = try BigRat.parseDecimal(a, "-2.5e-20");
            defer sci.deinit();

            var rs = RationalSimplex.init(a);
            defer rs.deinit();
            const x = rs.addVar();
            const y = rs.addVar();
            var c0 = BigRat.zero;
            var c5 = try BigRat.fromInt(a, 5);
            defer c5.deinit();
            var c12 = try BigRat.fromInt(a, 12);
            defer c12.deinit();
            try rs.addGe(&.{.{ .var_id = x, .coeff = BigRat.one }}, &c0);
            try rs.addLe(&.{.{ .var_id = x, .coeff = BigRat.one }}, &c5);
            try rs.addGe(&.{.{ .var_id = y, .coeff = BigRat.one }}, &c0);
            try rs.addLe(&.{.{ .var_id = y, .coeff = BigRat.one }}, &c5);

            var pr = try rs.propagateBounds(4);
            defer pr.deinit(a);
            try std.testing.expect(pr == .ok);

            try rs.push();
            defer rs.pop();
            try rs.addGt(&.{ .{ .var_id = x, .coeff = BigRat.one }, .{ .var_id = y, .coeff = BigRat.one } }, &c12);
            var inc_res = try rs.checkIncremental();
            defer inc_res.deinit(a);
            try std.testing.expect(inc_res == .unsat);
            var iis = (try rs.extractMinimalFarkasConflict()).?;
            defer iis.deinit(a);
            try std.testing.expectEqual(@as(usize, 3), iis.entries.len);
        }
    }.run, .{});
}

test "v1.10.0 rational_simplex Pillar C: incremental generalized GMI cuts, FBBT, push/pop B&B, Farkas IIS & OOM" {
    const alloc = std.testing.allocator;

    // 1. Parity / Modular infeasibility (`2*x + 2*y + 2*z == 1`) embedded inside 10 irrelevant constraints!
    //    Integer-strengthened GMI cut refutes in 1 cut, 1 node, AND returns a surgical 2-constraint UNSAT core!
    {
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const x = rs.addVar();
        const y = rs.addVar();
        const z = rs.addVar();
        const w = rs.addVar();
        const is_int = [_]bool{ true, true, true, true };

        const c0 = BigRat.zero;
        const c1 = BigRat.one;
        const c2 = BigRat.fromSmallInt(2);
        const c100 = BigRat.fromSmallInt(100);

        // Irrelevant distractors at indices 0..5:
        try rs.addGe(&.{.{ .var_id = w, .coeff = c1 }}, &c0);
        try rs.addLe(&.{.{ .var_id = w, .coeff = c1 }}, &c100);
        try rs.addGe(&.{.{ .var_id = x, .coeff = c1 }}, &c0);
        try rs.addLe(&.{.{ .var_id = x, .coeff = c1 }}, &c100);
        try rs.addGe(&.{.{ .var_id = y, .coeff = c1 }}, &c0);
        try rs.addLe(&.{.{ .var_id = y, .coeff = c1 }}, &c100);
        // Core parity contradiction at indices 6, 7: `2x + 2y + 2z == 1`!
        const parity_terms = [_]Term{
            .{ .var_id = x, .coeff = c2 },
            .{ .var_id = y, .coeff = c2 },
            .{ .var_id = z, .coeff = c2 },
        };
        try rs.addEq(&parity_terms, &c1);

        var res = try rs.solveMixedIntegerIncremental(&is_int, .{});
        defer res.deinit(alloc);
        try std.testing.expect(res == .unsat);
        try std.testing.expect(res.unsat.gmi_cuts_added >= 1);
        try std.testing.expectEqual(@as(u32, 1), res.unsat.nodes_explored);
        // Core must NOT contain irrelevant `w` bounds (indices 0, 1)!
        for (res.unsat.orig_indices) |ci| {
            try std.testing.expect(ci >= 2);
        }
        // `rs` must be cleanly restored to its exact 8 original constraints after `solveMixedIntegerIncremental`!
        try std.testing.expectEqual(@as(usize, 8), rs.constraints.items.len);
    }

    // 2. Mixed-integer GPU tiling / register-budget scheduling (`Int` tile sizes + `Real` occupancy slack):
    //    `32*warps + 16*spills <= 192`, `warps >= 4`, `spills >= 0`, `3*warps + 2*spills >= 19`,
    //    `occ <= (1/6)*warps - (1/10)*spills`, `occ >= 3/4`!
    {
        var rs = RationalSimplex.init(alloc);
        defer rs.deinit();
        const warps = rs.addVar(); // Int
        const spills = rs.addVar(); // Int
        const occ = rs.addVar(); // Real
        const is_int = [_]bool{ true, true, false };

        const c0 = BigRat.zero;
        const c1 = BigRat.one;
        const c2 = BigRat.fromSmallInt(2);
        const c3 = BigRat.fromSmallInt(3);
        const c4 = BigRat.fromSmallInt(4);
        const c16 = BigRat.fromSmallInt(16);
        const c19 = BigRat.fromSmallInt(19);
        const c32 = BigRat.fromSmallInt(32);
        const c192 = BigRat.fromSmallInt(192);
        var sixth = try BigRat.fromRatio(alloc, -1, 6);
        defer sixth.deinit();
        var tenth = try BigRat.fromRatio(alloc, 1, 10);
        defer tenth.deinit();
        var three_quarters = try BigRat.fromRatio(alloc, 3, 4);
        defer three_quarters.deinit();
        var nine_tenths = try BigRat.fromRatio(alloc, 9, 10);
        defer nine_tenths.deinit();

        try rs.addLe(&.{ .{ .var_id = warps, .coeff = c32 }, .{ .var_id = spills, .coeff = c16 } }, &c192);
        try rs.addGe(&.{.{ .var_id = warps, .coeff = c1 }}, &c4);
        try rs.addGe(&.{.{ .var_id = spills, .coeff = c1 }}, &c0);
        try rs.addGe(&.{ .{ .var_id = warps, .coeff = c3 }, .{ .var_id = spills, .coeff = c2 } }, &c19);
        // `occ - (1/6)*warps + (1/10)*spills <= 0`
        try rs.addLe(&.{
            .{ .var_id = occ, .coeff = c1 },
            .{ .var_id = warps, .coeff = sixth },
            .{ .var_id = spills, .coeff = tenth },
        }, &c0);

        // Incremental push/pop query 1: `occ >= 3/4` -> SAT (`warps=5, spills=2` => `occ <= 5/6 - 2/10 = 19/30`? Wait `warps=6, spills=0` -> `3*6=18 < 19`! Let's check: `warps=5, spills=2`: `32*5+16*2=192`, `15+4=19`, `occ <= 5/6 - 1/5 = 19/30 = 0.633 < 0.75` => UNSAT! `occ >= 3/5` -> SAT!)
        try rs.push();
        try rs.addGe(&.{.{ .var_id = occ, .coeff = c1 }}, &three_quarters);
        var r_unsat = try rs.solveMixedIntegerIncremental(&is_int, .{});
        defer r_unsat.deinit(alloc);
        try std.testing.expect(r_unsat == .unsat);
        rs.pop();

        // Incremental push/pop query 2: `occ >= 3/5` -> SAT (`warps=5, spills=2, occ in [3/5, 19/30]`)!
        var three_fifths = try BigRat.fromRatio(alloc, 3, 5);
        defer three_fifths.deinit();
        try rs.push();
        try rs.addGe(&.{.{ .var_id = occ, .coeff = c1 }}, &three_fifths);
        var r_sat = try rs.solveMixedIntegerIncremental(&is_int, .{});
        defer r_sat.deinit(alloc);
        try std.testing.expect(r_sat == .sat);
        try std.testing.expect(r_sat.sat.values[warps].isInt());
        try std.testing.expect(r_sat.sat.values[spills].isInt());
        try std.testing.expect(try verifyPrimalWitness(alloc, rs.constraints.items, &r_sat.sat));
        rs.pop();

        // Incremental push/pop query 3: `occ >= 9/10` -> UNSAT (reusing exact same warm basis!)
        try rs.push();
        try rs.addGe(&.{.{ .var_id = occ, .coeff = c1 }}, &nine_tenths);
        var r_u2 = try rs.solveMixedIntegerIncremental(&is_int, .{});
        defer r_u2.deinit(alloc);
        try std.testing.expect(r_u2 == .unsat);
        rs.pop();
    }

    // 3. Exhaustive OOM safety sweep on `solveMixedIntegerIncremental` (GMI cuts + FBBT + push/pop B&B + Farkas IIS)!
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var rs = RationalSimplex.init(a);
            defer rs.deinit();
            const x = rs.addVar();
            const y = rs.addVar();
            const is_int = [_]bool{ true, true };

            const c1 = BigRat.one;
            const c2 = BigRat.fromSmallInt(2);
            const c3 = BigRat.fromSmallInt(3);
            const c4 = BigRat.fromSmallInt(4);
            const c5 = BigRat.fromSmallInt(5);
            // Tight mixed-integer polytope requiring GMI/B&B: `2x + 2y <= 5`, `2x + 2y >= 3`, `x >= 0`, `y >= 0`, `x <= 1`, `y <= 1`
            // Wait: `x+y = 2` (`(1,1)`) gives `2x+2y=4`, SAT! Add `2x + 3y == 4` -> `(2,0)` violates `x<=1` -> UNSAT!
            try rs.addGe(&.{.{ .var_id = x, .coeff = c1 }}, &BigRat.zero);
            try rs.addLe(&.{.{ .var_id = x, .coeff = c1 }}, &c1);
            try rs.addGe(&.{.{ .var_id = y, .coeff = c1 }}, &BigRat.zero);
            try rs.addLe(&.{.{ .var_id = y, .coeff = c1 }}, &c1);
            try rs.addLe(&.{ .{ .var_id = x, .coeff = c2 }, .{ .var_id = y, .coeff = c2 } }, &c5);
            try rs.addGe(&.{ .{ .var_id = x, .coeff = c2 }, .{ .var_id = y, .coeff = c2 } }, &c3);

            try rs.push();
            try rs.addEq(&.{ .{ .var_id = x, .coeff = c2 }, .{ .var_id = y, .coeff = c3 } }, &c4);
            var ru = try rs.solveMixedIntegerIncremental(&is_int, .{});
            defer ru.deinit(a);
            try std.testing.expect(ru == .unsat);
            rs.pop();

            var rs_sat = try rs.solveMixedIntegerIncremental(&is_int, .{});
            defer rs_sat.deinit(a);
            try std.testing.expect(rs_sat == .sat);
            try std.testing.expect(rs_sat.sat.values[x].isInt());
            try std.testing.expect(rs_sat.sat.values[y].isInt());
        }
    }.run, .{});
}
