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

    /// Exact decimal string (`"0.1"`, `"524288.0"`, `"-12.345"`, `"42"`) -> reduced `BigRat`.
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
        if (std.mem.indexOfScalar(u8, s, '.')) |dot| {
            const int_part = s[0..dot];
            const frac_part = s[dot + 1 ..];
            if (int_part.len == 0 and frac_part.len == 0) return error.InvalidNumber;
            // Strip trailing zeros from fractional part to keep `10^k` minimal!
            var frac_len = frac_part.len;
            while (frac_len > 0 and frac_part[frac_len - 1] == '0') frac_len -= 1;
            const trimmed_frac = frac_part[0..frac_len];
            for (int_part) |ch| if (ch < '0' or ch > '9') return error.InvalidNumber;
            for (frac_part) |ch| if (ch < '0' or ch > '9') return error.InvalidNumber;

            const digits_len = int_part.len + trimmed_frac.len;
            if (digits_len == 0) return zero;
            const buf = try allocator.alloc(u8, digits_len + @as(usize, @intFromBool(is_neg)));
            defer allocator.free(buf);
            var pos: usize = 0;
            if (is_neg) {
                buf[pos] = '-';
                pos += 1;
            }
            @memcpy(buf[pos .. pos + int_part.len], int_part);
            pos += int_part.len;
            @memcpy(buf[pos .. pos + trimmed_frac.len], trimmed_frac);

            var num = try BigInt.parseDecimal(allocator, buf);
            if (trimmed_frac.len == 0 or num.isZero()) {
                if (num.isZero()) {
                    num.deinit();
                    return zero;
                }
                return .{ .num = num, .den = BigInt.one };
            }
            const ten: BigInt = .{ .small = 10 };
            const den = BigInt.powU32(allocator, &ten, @intCast(trimmed_frac.len)) catch |err| {
                num.deinit();
                return err;
            };
            return fromBigIntsOwned(allocator, num, den);
        }
        for (s) |ch| if (ch < '0' or ch > '9') return error.InvalidNumber;
        const num = try BigInt.parseDecimal(allocator, if (is_neg) text else s);
        if (num.isZero()) return zero;
        return .{ .num = num, .den = BigInt.one };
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
/// Verified Concrete Rational Witnesses, Verified Farkas UNSAT Certificates, and Mixed-Integer `LIRA`.
pub const RationalSimplex = struct {
    allocator: Allocator,
    num_vars: usize = 0,
    constraints: std.ArrayList(Constraint) = .empty,
    max_pivots: u32 = 131072,

    pub fn init(allocator: Allocator) RationalSimplex {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *RationalSimplex) void {
        for (self.constraints.items) |*c| c.deinit(self.allocator);
        self.constraints.deinit(self.allocator);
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

            // Append branch bounds temporarily to `work.constraints` and truncate back via `defer`:
            const base_len = work.constraints.items.len;
            defer {
                while (work.constraints.items.len > base_len) {
                    var popped = work.constraints.pop().?;
                    popped.deinit(self.allocator);
                }
            }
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

            var lp_res = try work.solve();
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
