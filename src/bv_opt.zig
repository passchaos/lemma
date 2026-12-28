const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const bv = @import("bv.zig");

pub const WordId = u32;
pub const BvError = bv.BvError;

pub inline fn widthMask(width: u8) u64 {
    if (width >= 64) return std.math.maxInt(u64);
    return (@as(u64, 1) << @intCast(width)) - 1;
}

/// Word-level abstract domain: exact per-bit known-zeros/known-ones + unsigned interval `[umin, umax]`.
/// Invariant: `(known_zero & known_one) == 0`, `(known_zero | known_one) <= widthMask(width)`,
/// and `known_one <= umin <= umax <= (widthMask(width) & ~known_zero)`.
pub const WordInfo = struct {
    width: u8,
    known_zero: u64,
    known_one: u64,
    umin: u64,
    umax: u64,

    pub fn top(width: u8) WordInfo {
        const m = widthMask(width);
        return .{ .width = width, .known_zero = 0, .known_one = 0, .umin = 0, .umax = m };
    }

    pub fn constant(width: u8, raw_val: u64) WordInfo {
        const m = widthMask(width);
        const v = raw_val & m;
        return .{
            .width = width,
            .known_zero = (~v) & m,
            .known_one = v,
            .umin = v,
            .umax = v,
        };
    }

    /// Tightens `known_zero`/`known_one` and `[umin, umax]` mutually until fixpoint.
    pub fn normalize(self: WordInfo) WordInfo {
        const m = widthMask(self.width);
        var kz = self.known_zero & m;
        var k1 = self.known_one & m;
        var lo = @max(self.umin & m, k1);
        var hi = @min(self.umax & m, m & ~kz);

        // Common high-bit prefix of `lo` and `hi` fixes top known bits!
        const diff = lo ^ hi;
        const prefix_mask: u64 = if (diff == 0)
            m
        else blk: {
            const lz = @clz(diff);
            // All bits strictly above the highest differing bit are identical in `lo` and `hi`.
            const shift_amt: u7 = @intCast(64 - @as(u32, lz));
            const low_mask: u64 = if (shift_amt >= 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(shift_amt)) - 1;
            break :blk (~low_mask) & m;
        };
        k1 |= (lo & prefix_mask);
        kz |= ((~lo) & prefix_mask);
        lo = @max(lo, k1);
        hi = @min(hi, m & ~kz);
        return .{ .width = self.width, .known_zero = kz, .known_one = k1, .umin = lo, .umax = hi };
    }

    pub fn isConst(self: WordInfo) ?u64 {
        if (self.umin == self.umax) return self.umin;
        const m = widthMask(self.width);
        if ((self.known_zero | self.known_one) == m) return self.known_one;
        return null;
    }

    pub fn evalNot(a: WordInfo) WordInfo {
        const m = widthMask(a.width);
        return (WordInfo{
            .width = a.width,
            .known_zero = a.known_one,
            .known_one = a.known_zero,
            .umin = m - a.umax,
            .umax = m - a.umin,
        }).normalize();
    }

    pub fn evalAnd(a: WordInfo, b: WordInfo) WordInfo {
        const m = widthMask(a.width);
        const kz = (a.known_zero | b.known_zero) & m;
        const k1 = (a.known_one & b.known_one) & m;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = k1,
            .umax = @min(a.umax, b.umax) & ~kz,
        }).normalize();
    }

    pub fn evalOr(a: WordInfo, b: WordInfo) WordInfo {
        const m = widthMask(a.width);
        const kz = (a.known_zero & b.known_zero) & m;
        const k1 = (a.known_one | b.known_one) & m;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = @max(a.umin, b.umin) | k1,
            .umax = @min(m & ~kz, a.umax | b.umax),
        }).normalize();
    }

    pub fn evalXor(a: WordInfo, b: WordInfo) WordInfo {
        const m = widthMask(a.width);
        const kz = ((a.known_zero & b.known_zero) | (a.known_one & b.known_one)) & m;
        const k1 = ((a.known_zero & b.known_one) | (a.known_one & b.known_zero)) & m;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = k1,
            .umax = m & ~kz,
        }).normalize();
    }

    pub fn evalAdd(a: WordInfo, b: WordInfo) WordInfo {
        const m = widthMask(a.width);
        // Exact per-bit known-bits ripple-carry abstract transformer.
        var kz: u64 = 0;
        var k1: u64 = 0;
        var cmin: u2 = 0;
        var cmax: u2 = 0;
        for (0..a.width) |bit| {
            const bm: u64 = @as(u64, 1) << @intCast(bit);
            const amin: u2 = if ((a.known_one & bm) != 0) 1 else 0;
            const amax: u2 = if ((a.known_zero & bm) != 0) 0 else 1;
            const bmin: u2 = if ((b.known_one & bm) != 0) 1 else 0;
            const bmax: u2 = if ((b.known_zero & bm) != 0) 0 else 1;
            const smin: u3 = @as(u3, amin) + @as(u3, bmin) + @as(u3, cmin);
            const smax: u3 = @as(u3, amax) + @as(u3, bmax) + @as(u3, cmax);
            if (smin == smax) {
                if ((smin & 1) != 0) k1 |= bm else kz |= bm;
            }
            cmin = @intCast(smin >> 1);
            cmax = @intCast(smax >> 1);
        }
        const sum_lo: u128 = @as(u128, a.umin) + @as(u128, b.umin);
        const sum_hi: u128 = @as(u128, a.umax) + @as(u128, b.umax);
        const cap: u128 = @as(u128, m) + 1;
        const no_wrap = sum_hi < cap;
        const both_wrap = sum_lo >= cap;
        const umin: u64 = if (no_wrap or both_wrap) @intCast(sum_lo & m) else 0;
        const umax: u64 = if (no_wrap or both_wrap) @intCast(sum_hi & m) else m;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = umin,
            .umax = umax,
        }).normalize();
    }

    pub fn evalSub(a: WordInfo, b: WordInfo) WordInfo {
        const neg_b = evalAdd(evalNot(b), constant(b.width, 1));
        var res = evalAdd(a, neg_b);
        if (a.umin >= b.umax) {
            res.umin = @max(res.umin, a.umin - b.umax);
            res.umax = @min(res.umax, a.umax - b.umin);
        }
        return res.normalize();
    }

    pub fn evalMul(a: WordInfo, b: WordInfo) WordInfo {
        const m = widthMask(a.width);
        // Trailing zeros add under multiplication: ctz(a*b) >= ctz(a) + ctz(b).
        const tz_a: u8 = @intCast(@min(@as(u32, a.width), @ctz(~a.known_zero)));
        const tz_b: u8 = @intCast(@min(@as(u32, b.width), @ctz(~b.known_zero)));
        const tz = @min(a.width, tz_a +| tz_b);
        const kz: u64 = if (tz == 0) 0 else widthMask(tz);

        const prod_lo: u128 = @as(u128, a.umin) * @as(u128, b.umin);
        const prod_hi: u128 = @as(u128, a.umax) * @as(u128, b.umax);
        const cap: u128 = @as(u128, m) + 1;
        const umin: u64 = if (prod_hi < cap) @intCast(prod_lo) else 0;
        const umax: u64 = if (prod_hi < cap) @intCast(prod_hi) else m;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = 0,
            .umin = umin,
            .umax = umax,
        }).normalize();
    }

    pub fn evalShlConst(a: WordInfo, shift: u64) WordInfo {
        const m = widthMask(a.width);
        if (shift >= a.width) return constant(a.width, 0);
        const sh: u6 = @intCast(shift);
        const low_zeros = widthMask(@intCast(shift));
        const kz = ((a.known_zero << sh) | low_zeros) & m;
        const k1 = (a.known_one << sh) & m;
        const cap: u128 = @as(u128, m) + 1;
        const hi: u128 = @as(u128, a.umax) << sh;
        const lo: u128 = @as(u128, a.umin) << sh;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = if (hi < cap) @intCast(lo) else 0,
            .umax = if (hi < cap) @intCast(hi) else m,
        }).normalize();
    }

    pub fn evalLshrConst(a: WordInfo, shift: u64) WordInfo {
        const m = widthMask(a.width);
        if (shift >= a.width) return constant(a.width, 0);
        const sh: u6 = @intCast(shift);
        const high_zeros = m & ~widthMask(@intCast(a.width - @as(u8, @intCast(shift))));
        const kz = ((a.known_zero >> sh) | high_zeros) & m;
        const k1 = (a.known_one >> sh) & m;
        return (WordInfo{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = a.umin >> sh,
            .umax = a.umax >> sh,
        }).normalize();
    }

    pub fn evalExtract(a: WordInfo, hi: u8, lo: u8) WordInfo {
        const w: u8 = hi - lo + 1;
        const m = widthMask(w);
        const sh: u6 = @intCast(lo);
        return (WordInfo{
            .width = w,
            .known_zero = (a.known_zero >> sh) & m,
            .known_one = (a.known_one >> sh) & m,
            .umin = 0,
            .umax = m,
        }).normalize();
    }

    pub fn evalConcat(hi_info: WordInfo, lo_info: WordInfo) WordInfo {
        const w = hi_info.width + lo_info.width;
        const sh: u6 = @intCast(lo_info.width);
        return (WordInfo{
            .width = w,
            .known_zero = (hi_info.known_zero << sh) | lo_info.known_zero,
            .known_one = (hi_info.known_one << sh) | lo_info.known_one,
            .umin = (hi_info.umin << sh) | lo_info.umin,
            .umax = (hi_info.umax << sh) | lo_info.umax,
        }).normalize();
    }
};

pub const WordOp = enum(u8) {
    const_,
    var_,
    not_,
    neg,
    and_,
    or_,
    xor,
    add,
    sub,
    mul,
    shl,
    lshr,
    ashr,
    concat,
    extract,
};

pub const WordNode = struct {
    op: WordOp,
    width: u8,
    a: WordId = 0, // or var_id for `.var_`
    b: WordId = 0, // or `(hi << 8) | lo` for `.extract`
    imm: u64 = 0, // constant value for `.const_`
    info: WordInfo,
};

pub const TriVerdict = enum(u8) {
    proved_true,
    proved_false,
    unknown,
};

pub const ProofVerdict = union(enum) {
    /// Proved unsatisfiable (universal property holds for all bit patterns!).
    unsat,
    /// Satisfiable with concrete variable assignment (counterexample found).
    sat,
    unknown,
};

/// Word-Level Bit-Vector Simplifier, Known-Bits/Interval Propagator, Algebraic Normalizer,
/// Bit-Width Slicer, and Structural AIG SAT-Sweeper (`proveAigUnsatSwept`).
pub const WordBvOpt = struct {
    allocator: Allocator,
    nodes: std.ArrayList(WordNode) = .empty,
    intern: std.AutoHashMapUnmanaged(u64, WordId) = .empty,
    num_vars: u32 = 0,

    // Statistics (for diagnostics & benchmarks)
    word_level_proofs: usize = 0,
    sat_fallback_proofs: usize = 0,
    swept_merges: usize = 0,

    pub fn init(allocator: Allocator) WordBvOpt {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *WordBvOpt) void {
        self.nodes.deinit(self.allocator);
        self.intern.deinit(self.allocator);
    }

    pub fn nodeOf(self: *const WordBvOpt, id: WordId) WordNode {
        return self.nodes.items[id];
    }

    pub fn infoOf(self: *const WordBvOpt, id: WordId) WordInfo {
        return self.nodes.items[id].info;
    }

    fn hashKey(op: WordOp, width: u8, a: WordId, b: WordId, imm: u64) u64 {
        var h = std.hash.Wyhash.init(0x9e3779b97f4a7c15);
        const tag = @intFromEnum(op);
        h.update(std.mem.asBytes(&tag));
        h.update(std.mem.asBytes(&width));
        h.update(std.mem.asBytes(&a));
        h.update(std.mem.asBytes(&b));
        h.update(std.mem.asBytes(&imm));
        return h.final();
    }

    fn internNode(self: *WordBvOpt, node: WordNode) BvError!WordId {
        if (node.op != .const_) {
            if (node.info.isConst()) |c| {
                return self.mkConst(node.width, c);
            }
        }
        const k = hashKey(node.op, node.width, node.a, node.b, node.imm);
        if (self.intern.get(k)) |existing| {
            const ex = self.nodes.items[existing];
            if (ex.op == node.op and ex.width == node.width and ex.a == node.a and ex.b == node.b and ex.imm == node.imm) {
                return existing;
            }
        }
        const id: WordId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, node);
        errdefer _ = self.nodes.pop();
        try self.intern.put(self.allocator, k, id);
        return id;
    }

    pub fn mkConst(self: *WordBvOpt, width: u8, raw_val: u64) BvError!WordId {
        if (width == 0 or width > 64) return error.InvalidWidth;
        const v = raw_val & widthMask(width);
        return self.internNode(.{
            .op = .const_,
            .width = width,
            .imm = v,
            .info = WordInfo.constant(width, v),
        });
    }

    pub fn mkVar(self: *WordBvOpt, width: u8) BvError!WordId {
        if (width == 0 or width > 64) return error.InvalidWidth;
        const vid = self.num_vars;
        self.num_vars += 1;
        return self.internNode(.{
            .op = .var_,
            .width = width,
            .a = vid,
            .info = WordInfo.top(width),
        });
    }

    pub fn mkNot(self: *WordBvOpt, x: WordId) BvError!WordId {
        const xn = self.nodes.items[x];
        if (xn.info.isConst()) |c| return self.mkConst(xn.width, ~c);
        if (xn.op == .not_) return xn.a;
        return self.internNode(.{
            .op = .not_,
            .width = xn.width,
            .a = x,
            .info = WordInfo.evalNot(xn.info),
        });
    }

    pub fn mkNeg(self: *WordBvOpt, x: WordId) BvError!WordId {
        const xn = self.nodes.items[x];
        if (xn.info.isConst()) |c| return self.mkConst(xn.width, 0 -% c);
        if (xn.op == .neg) return xn.a;
        const nx = try self.mkNot(x);
        const one = try self.mkConst(xn.width, 1);
        return self.mkAdd(nx, one);
    }

    pub fn mkAnd(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        const m = widthMask(w);
        if (a_in == b_in) return a_in;
        if (an.info.isConst()) |c| {
            if (c == 0) return a_in;
            if (c == m) return b_in;
        }
        if (bn.info.isConst()) |c| {
            if (c == 0) return b_in;
            if (c == m) return a_in;
        }
        // `x & ~x == 0`
        if ((an.op == .not_ and an.a == b_in) or (bn.op == .not_ and bn.a == a_in)) {
            return self.mkConst(w, 0);
        }
        // Absorption: `x & (x | y) == x`
        if (bn.op == .or_ and (bn.a == a_in or bn.b == a_in)) return a_in;
        if (an.op == .or_ and (an.a == b_in or an.b == b_in)) return b_in;
        // Associative constant folding: `(x & c1) & c2 == x & (c1 & c2)`
        if (bn.op == .const_ and an.op == .and_ and self.nodes.items[an.b].op == .const_) {
            return self.mkAnd(an.a, try self.mkConst(w, self.nodes.items[an.b].imm & bn.imm));
        }

        const lhs = if (a_in <= b_in) a_in else b_in;
        const rhs = if (a_in <= b_in) b_in else a_in;
        const info = WordInfo.evalAnd(self.nodes.items[lhs].info, self.nodes.items[rhs].info);
        return self.internNode(.{ .op = .and_, .width = w, .a = lhs, .b = rhs, .info = info });
    }

    pub fn mkOr(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        const m = widthMask(w);
        if (a_in == b_in) return a_in;
        if (an.info.isConst()) |c| {
            if (c == 0) return b_in;
            if (c == m) return a_in;
        }
        if (bn.info.isConst()) |c| {
            if (c == 0) return a_in;
            if (c == m) return b_in;
        }
        if ((an.op == .not_ and an.a == b_in) or (bn.op == .not_ and bn.a == a_in)) {
            return self.mkConst(w, m);
        }
        if (bn.op == .and_ and (bn.a == a_in or bn.b == a_in)) return a_in;
        if (an.op == .and_ and (an.a == b_in or an.b == b_in)) return b_in;
        if (bn.op == .const_ and an.op == .or_ and self.nodes.items[an.b].op == .const_) {
            return self.mkOr(an.a, try self.mkConst(w, self.nodes.items[an.b].imm | bn.imm));
        }

        const lhs = if (a_in <= b_in) a_in else b_in;
        const rhs = if (a_in <= b_in) b_in else a_in;
        const info = WordInfo.evalOr(self.nodes.items[lhs].info, self.nodes.items[rhs].info);
        return self.internNode(.{ .op = .or_, .width = w, .a = lhs, .b = rhs, .info = info });
    }

    pub fn mkXor(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        const m = widthMask(w);
        if (a_in == b_in) return self.mkConst(w, 0);
        if (an.info.isConst()) |c| {
            if (c == 0) return b_in;
            if (c == m) return self.mkNot(b_in);
        }
        if (bn.info.isConst()) |c| {
            if (c == 0) return a_in;
            if (c == m) return self.mkNot(a_in);
        }
        // `(x ^ y) ^ y == x`
        if (an.op == .xor and an.a == b_in) return an.b;
        if (an.op == .xor and an.b == b_in) return an.a;
        if (bn.op == .xor and bn.a == a_in) return bn.b;
        if (bn.op == .xor and bn.b == a_in) return bn.a;
        if (bn.op == .const_ and an.op == .xor and self.nodes.items[an.b].op == .const_) {
            return self.mkXor(an.a, try self.mkConst(w, self.nodes.items[an.b].imm ^ bn.imm));
        }

        const lhs = if (a_in <= b_in) a_in else b_in;
        const rhs = if (a_in <= b_in) b_in else a_in;
        const info = WordInfo.evalXor(self.nodes.items[lhs].info, self.nodes.items[rhs].info);
        return self.internNode(.{ .op = .xor, .width = w, .a = lhs, .b = rhs, .info = info });
    }

    pub fn mkAdd(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        if (an.info.isConst()) |c| if (c == 0) return b_in;
        if (bn.info.isConst()) |c| if (c == 0) return a_in;

        // Associative constant folding: `(x + c1) + c2 == x + (c1 + c2)`
        if (bn.op == .const_ and an.op == .add and self.nodes.items[an.b].op == .const_) {
            return self.mkAdd(an.a, try self.mkConst(w, self.nodes.items[an.b].imm +% bn.imm));
        }
        if (an.op == .const_ and bn.op == .add and self.nodes.items[bn.b].op == .const_) {
            return self.mkAdd(bn.a, try self.mkConst(w, self.nodes.items[bn.b].imm +% an.imm));
        }
        // `(x - y) + y == x`
        if (an.op == .sub and an.b == b_in) return an.a;
        if (bn.op == .sub and bn.b == a_in) return bn.a;

        // Hacker's Delight Identity 1: `(x ^ y) + ((x & y) << 1) == x + y`!
        if (self.matchXorPlusTwiceAnd(a_in, b_in)) |pair| {
            return self.mkAdd(pair[0], pair[1]);
        }
        if (self.matchXorPlusTwiceAnd(b_in, a_in)) |pair| {
            return self.mkAdd(pair[0], pair[1]);
        }

        // Hacker's Delight Identity 2: `(x | y) + (x & y) == x + y`!
        if (an.op == .or_ and bn.op == .and_ and an.a == bn.a and an.b == bn.b) {
            return self.mkAdd(an.a, an.b);
        }
        if (bn.op == .or_ and an.op == .and_ and bn.a == an.a and bn.b == an.b) {
            return self.mkAdd(bn.a, bn.b);
        }

        // Disjoint-bits addition: if `(a & b) == 0` is proved via known-bits, `a + b == a | b`?
        // Keep `+` canonical unless one side is constant; also fold `(x * c1) + (x * c2) == x * (c1 + c2)`.
        if (an.op == .mul and bn.op == .mul and an.a == bn.a and
            self.nodes.items[an.b].op == .const_ and self.nodes.items[bn.b].op == .const_)
        {
            return self.mkMul(an.a, try self.mkConst(w, self.nodes.items[an.b].imm +% self.nodes.items[bn.b].imm));
        }

        // Canonicalize constants on RHS (`lhs <= rhs` except constants go right for associative folding).
        const lhs, const rhs = if (an.op == .const_ and bn.op != .const_)
            .{ b_in, a_in }
        else if (bn.op == .const_ and an.op != .const_)
            .{ a_in, b_in }
        else if (a_in <= b_in)
            .{ a_in, b_in }
        else
            .{ b_in, a_in };
        const info = WordInfo.evalAdd(self.nodes.items[lhs].info, self.nodes.items[rhs].info);
        return self.internNode(.{ .op = .add, .width = w, .a = lhs, .b = rhs, .info = info });
    }

    fn matchXorPlusTwiceAnd(self: *const WordBvOpt, xor_id: WordId, shl_id: WordId) ?[2]WordId {
        const xn = self.nodes.items[xor_id];
        const sn = self.nodes.items[shl_id];
        if (xn.op != .xor) return null;
        // Match `(x & y) << 1` OR `(x & y) + (x & y)`.
        if (sn.op == .shl) {
            const sh_amt = self.nodes.items[sn.b];
            if (sh_amt.op == .const_ and sh_amt.imm == 1) {
                const inner = self.nodes.items[sn.a];
                if (inner.op == .and_ and inner.a == xn.a and inner.b == xn.b) {
                    return .{ xn.a, xn.b };
                }
            }
        } else if (sn.op == .add and sn.a == sn.b) {
            const inner = self.nodes.items[sn.a];
            if (inner.op == .and_ and inner.a == xn.a and inner.b == xn.b) {
                return .{ xn.a, xn.b };
            }
        }
        return null;
    }

    pub fn mkSub(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        if (a_in == b_in) return self.mkConst(w, 0);
        if (bn.info.isConst()) |c| {
            if (c == 0) return a_in;
            return self.mkAdd(a_in, try self.mkConst(w, 0 -% c));
        }
        // `(x + y) - y == x`
        if (an.op == .add and an.a == b_in) return an.b;
        if (an.op == .add and an.b == b_in) return an.a;
        // `(x | y) - (x ^ y) == x & y`
        if (an.op == .or_ and bn.op == .xor and an.a == bn.a and an.b == bn.b) {
            return self.mkAnd(an.a, an.b);
        }
        const info = WordInfo.evalSub(an.info, bn.info);
        return self.internNode(.{ .op = .sub, .width = w, .a = a_in, .b = b_in, .info = info });
    }

    pub fn mkMul(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        if (an.info.isConst()) |c| {
            if (c == 0) return a_in;
            if (c == 1) return b_in;
            if (std.math.isPowerOfTwo(c)) return self.mkShl(b_in, try self.mkConst(w, @ctz(c)));
        }
        if (bn.info.isConst()) |c| {
            if (c == 0) return b_in;
            if (c == 1) return a_in;
            if (std.math.isPowerOfTwo(c)) return self.mkShl(a_in, try self.mkConst(w, @ctz(c)));
        }
        const lhs, const rhs = if (an.op == .const_ and bn.op != .const_)
            .{ b_in, a_in }
        else if (bn.op == .const_ and an.op != .const_)
            .{ a_in, b_in }
        else if (a_in <= b_in)
            .{ a_in, b_in }
        else
            .{ b_in, a_in };
        const info = WordInfo.evalMul(self.nodes.items[lhs].info, self.nodes.items[rhs].info);
        return self.internNode(.{ .op = .mul, .width = w, .a = lhs, .b = rhs, .info = info });
    }

    pub fn mkShl(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        if (bn.info.isConst()) |sh| {
            if (sh == 0) return a_in;
            if (sh >= w) return self.mkConst(w, 0);
            if (an.op == .shl and self.nodes.items[an.b].op == .const_) {
                const combined = self.nodes.items[an.b].imm +| sh;
                if (combined >= w) return self.mkConst(w, 0);
                return self.mkShl(an.a, try self.mkConst(w, combined));
            }
            const info = WordInfo.evalShlConst(an.info, sh);
            return self.internNode(.{ .op = .shl, .width = w, .a = a_in, .b = b_in, .info = info });
        }
        return self.internNode(.{ .op = .shl, .width = w, .a = a_in, .b = b_in, .info = WordInfo.top(w) });
    }

    pub fn mkLshr(self: *WordBvOpt, a_in: WordId, b_in: WordId) BvError!WordId {
        const an = self.nodes.items[a_in];
        const bn = self.nodes.items[b_in];
        if (an.width != bn.width) return error.WidthMismatch;
        const w = an.width;
        if (bn.info.isConst()) |sh| {
            if (sh == 0) return a_in;
            if (sh >= w) return self.mkConst(w, 0);
            if (an.op == .lshr and self.nodes.items[an.b].op == .const_) {
                const combined = self.nodes.items[an.b].imm +| sh;
                if (combined >= w) return self.mkConst(w, 0);
                return self.mkLshr(an.a, try self.mkConst(w, combined));
            }
            const info = WordInfo.evalLshrConst(an.info, sh);
            return self.internNode(.{ .op = .lshr, .width = w, .a = a_in, .b = b_in, .info = info });
        }
        return self.internNode(.{ .op = .lshr, .width = w, .a = a_in, .b = b_in, .info = WordInfo.top(w) });
    }

    pub fn mkConcat(self: *WordBvOpt, hi_id: WordId, lo_id: WordId) BvError!WordId {
        const hn = self.nodes.items[hi_id];
        const ln = self.nodes.items[lo_id];
        const w16: u16 = @as(u16, hn.width) + @as(u16, ln.width);
        if (w16 > 64) return error.InvalidWidth;
        const info = WordInfo.evalConcat(hn.info, ln.info);
        return self.internNode(.{ .op = .concat, .width = @intCast(w16), .a = hi_id, .b = lo_id, .info = info });
    }

    /// Bit-width slicing with automatic extract pushdown through `concat`, bitwise ops, `add`, `sub`, `mul`!
    pub fn mkExtract(self: *WordBvOpt, x: WordId, hi: u8, lo: u8) BvError!WordId {
        const xn = self.nodes.items[x];
        if (lo > hi or hi >= xn.width) return error.InvalidExtract;
        if (lo == 0 and hi == xn.width - 1) return x;
        const w: u8 = hi - lo + 1;
        const info = WordInfo.evalExtract(xn.info, hi, lo);
        if (info.isConst()) |c| return self.mkConst(w, c);

        // Slice directly into `concat(hi_part, lo_part)` when contained within one half!
        if (xn.op == .concat) {
            const lo_w = self.nodes.items[xn.b].width;
            if (hi < lo_w) return self.mkExtract(xn.b, hi, lo);
            if (lo >= lo_w) return self.mkExtract(xn.a, hi - lo_w, lo - lo_w);
        }
        // Push low-bit slice `[hi:0]` down into narrower bit-width arithmetic (`add`, `sub`, `mul`, `and`, `or`, `xor`)!
        if (lo == 0) {
            switch (xn.op) {
                .and_ => return self.mkAnd(try self.mkExtract(xn.a, hi, 0), try self.mkExtract(xn.b, hi, 0)),
                .or_ => return self.mkOr(try self.mkExtract(xn.a, hi, 0), try self.mkExtract(xn.b, hi, 0)),
                .xor => return self.mkXor(try self.mkExtract(xn.a, hi, 0), try self.mkExtract(xn.b, hi, 0)),
                .add => return self.mkAdd(try self.mkExtract(xn.a, hi, 0), try self.mkExtract(xn.b, hi, 0)),
                .sub => return self.mkSub(try self.mkExtract(xn.a, hi, 0), try self.mkExtract(xn.b, hi, 0)),
                .mul => return self.mkMul(try self.mkExtract(xn.a, hi, 0), try self.mkExtract(xn.b, hi, 0)),
                else => {},
            }
        }
        const packed_hl: WordId = (@as(WordId, hi) << 8) | @as(WordId, lo);
        return self.internNode(.{ .op = .extract, .width = w, .a = x, .b = packed_hl, .info = info });
    }

    // --- O(1) Word-Level Predicates ---

    pub fn tryProveEq(self: *const WordBvOpt, a: WordId, b: WordId) BvError!TriVerdict {
        const an = self.nodes.items[a];
        const bn = self.nodes.items[b];
        if (an.width != bn.width) return error.WidthMismatch;
        if (a == b) return .proved_true;
        if ((an.info.known_one & bn.info.known_zero) != 0 or
            (an.info.known_zero & bn.info.known_one) != 0 or
            an.info.umax < bn.info.umin or bn.info.umax < an.info.umin)
        {
            return .proved_false;
        }
        return .unknown;
    }

    pub fn tryProveUlt(self: *const WordBvOpt, a: WordId, b: WordId) BvError!TriVerdict {
        const an = self.nodes.items[a];
        const bn = self.nodes.items[b];
        if (an.width != bn.width) return error.WidthMismatch;
        if (a == b) return .proved_false;
        if (an.info.umax < bn.info.umin) return .proved_true;
        if (an.info.umin >= bn.info.umax) return .proved_false;
        return .unknown;
    }

    // --- Full Equivalence Prover: Word-Level -> Bit-Width Slicing -> AIG SAT-Sweeping! ---

    /// Proves whether `a == b` holds universally for ALL bit patterns (`unsat` = PROVED, `sat` = counterexample).
    pub fn proveEqual(self: *WordBvOpt, a: WordId, b: WordId) (BvError || sat.Error)!ProofVerdict {
        switch (try self.tryProveEq(a, b)) {
            .proved_true => {
                self.word_level_proofs += 1;
                return .unsat;
            },
            .proved_false => {
                self.word_level_proofs += 1;
                return .sat;
            },
            .unknown => {},
        }

        // Fallback: lower ONLY the active differing bit-slice to AIG and run structural SAT-sweeping!
        self.sat_fallback_proofs += 1;
        var bvb = try bv.BvBuilder.init(self.allocator);
        defer bvb.deinit();

        var cache: std.AutoHashMapUnmanaged(WordId, bv.BvVal) = .empty;
        defer cache.deinit(self.allocator);

        const va = try self.lowerToBv(&bvb, a, &cache);
        const vb = try self.lowerToBv(&bvb, b, &cache);

        const an = self.nodes.items[a].info;
        const bn = self.nodes.items[b].info;
        const active_mask = (~((an.known_zero & bn.known_zero) | (an.known_one & bn.known_one))) & widthMask(an.width);

        var any_diff: bv.AigLit = bv.aig_false;
        for (0..an.width) |bit| {
            if (((active_mask >> @intCast(bit)) & 1) == 0) continue;
            const d = try bvb.aig.mkXor(va.bits[bit], vb.bits[bit]);
            any_diff = try bvb.aig.mkOr(any_diff, d);
        }
        if (any_diff == bv.aig_false) return .unsat;

        var merges: usize = 0;
        const res = try proveAigUnsatSwept(self.allocator, &bvb.aig, any_diff, &merges);
        self.swept_merges += merges;
        return switch (res) {
            .unsat => .unsat,
            .sat => .sat,
            .unknown => .unknown,
        };
    }

    fn lowerToBv(
        self: *const WordBvOpt,
        bvb: *bv.BvBuilder,
        id: WordId,
        cache: *std.AutoHashMapUnmanaged(WordId, bv.BvVal),
    ) BvError!bv.BvVal {
        if (cache.get(id)) |existing| return existing;
        const n = self.nodes.items[id];
        const val: bv.BvVal = switch (n.op) {
            .const_ => try bv.BvBuilder.bvConst(n.width, n.imm),
            .var_ => try bvb.bvFresh(n.width),
            .not_ => bvb.bvNot(try self.lowerToBv(bvb, n.a, cache)),
            .neg => try bvb.bvNeg(try self.lowerToBv(bvb, n.a, cache)),
            .and_ => try bvb.bvAnd(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .or_ => try bvb.bvOr(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .xor => try bvb.bvXor(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .add => try bvb.bvAdd(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .sub => try bvb.bvSub(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .mul => try bvb.bvMul(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .shl => try bvb.bvShl(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .lshr => try bvb.bvLshr(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .ashr => try bvb.bvAshr(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .concat => try bv.BvBuilder.bvConcat(try self.lowerToBv(bvb, n.a, cache), try self.lowerToBv(bvb, n.b, cache)),
            .extract => try bv.BvBuilder.bvExtract(
                try self.lowerToBv(bvb, n.a, cache),
                @intCast((n.b >> 8) & 0xFF),
                @intCast(n.b & 0xFF),
            ),
        };
        try cache.put(self.allocator, id, val);
        return val;
    }
};

/// Structural AIG SAT-Sweeping (Fraiging) solver for `root == true`!
///
/// 1. Runs 64-pattern bit-parallel random simulation (`u64` per node) in nanoseconds to identify
///    candidate functionally equivalent internal AIG nodes (including complemented pairs).
/// 2. Sweeps bottom-up in topological order with a persistent incremental `SatSolver` and tiny
///    conflict budget (`64`), proving local equivalences (`rep <-> node`) and adding them as
///    sound learned binary clauses before solving the top-level assertion `root == true`!
///
/// Collapses 32-bit & 64-bit ripple-carry / carry-save / Hacker's Delight SAT problems from
/// exponential to linear `O(width)`!
pub fn proveAigUnsatSwept(
    allocator: Allocator,
    aig: *bv.Aig,
    root: bv.AigLit,
    merges_out: ?*usize,
) sat.Error!sat.SolveResult {
    if (root == bv.aig_false) return .unsat;
    if (root == bv.aig_true) return .sat;

    const n_nodes = aig.nodes.items.len;

    // 1. Collect cone of influence of `root` in topological order (inputs -> gates).
    const in_cone = try allocator.alloc(bool, n_nodes);
    defer allocator.free(in_cone);
    @memset(in_cone, false);

    var topo: std.ArrayList(u32) = .empty;
    defer topo.deinit(allocator);
    {
        const Frame = struct { nid: u32, visited: bool };
        var stack: std.ArrayList(Frame) = .empty;
        defer stack.deinit(allocator);
        const root_nid = bv.aigNode(root);
        try stack.append(allocator, .{ .nid = root_nid, .visited = false });
        while (stack.items.len > 0) {
            const top_f = stack.pop().?;
            if (in_cone[top_f.nid]) continue;
            const nd = aig.nodes.items[top_f.nid];
            if (top_f.visited or nd != .and_gate) {
                in_cone[top_f.nid] = true;
                try topo.append(allocator, top_f.nid);
            } else {
                try stack.append(allocator, .{ .nid = top_f.nid, .visited = true });
                const ln = bv.aigNode(nd.and_gate.lhs);
                const rn = bv.aigNode(nd.and_gate.rhs);
                if (!in_cone[rn]) try stack.append(allocator, .{ .nid = rn, .visited = false });
                if (!in_cone[ln]) try stack.append(allocator, .{ .nid = ln, .visited = false });
            }
        }
    }

    // 2. 64-pattern bit-parallel random simulation (`u64` per node).
    const sim = try allocator.alloc(u64, n_nodes);
    defer allocator.free(sim);
    @memset(sim, 0);

    var prng = std.Random.DefaultPrng.init(0x5eed_f2a1_6660_0001);
    const rng = prng.random();
    for (topo.items) |nid| {
        switch (aig.nodes.items[nid]) {
            .const_zero => sim[nid] = 0,
            .input => sim[nid] = rng.int(u64),
            .and_gate => |g| {
                const lv = if (bv.aigIsInv(g.lhs)) ~sim[bv.aigNode(g.lhs)] else sim[bv.aigNode(g.lhs)];
                const rv = if (bv.aigIsInv(g.rhs)) ~sim[bv.aigNode(g.rhs)] else sim[bv.aigNode(g.rhs)];
                sim[nid] = lv & rv;
            },
        }
    }

    // Early counterexample check! If ANY of the 64 simulated patterns makes `root == true`,
    // `root` is IMMEDIATELY proven `.sat` without even touching the SAT solver!
    const root_sim = if (bv.aigIsInv(root)) ~sim[bv.aigNode(root)] else sim[bv.aigNode(root)];
    if (root_sim != 0) return .sat;

    // 3. Persistent incremental SAT solver + bottom-up simulation-guided equivalence sweeping!
    var solver = sat.SatSolver.init(allocator);
    defer solver.deinit();

    // Local AIG node -> SAT lit mapping (does not mutate `aig.sat_map`).
    const local_map = try allocator.alloc(sat.Lit, n_nodes);
    defer allocator.free(local_map);
    @memset(local_map, std.math.maxInt(u32));

    // Bucket map: canonical simulation signature `min(sig, ~sig)` -> representative AIG literal.
    var buckets: std.AutoHashMapUnmanaged(u64, bv.AigLit) = .empty;
    defer buckets.deinit(allocator);

    var merges: usize = 0;
    const sweep_budget: u64 = 64;

    for (topo.items) |nid| {
        // Tseitin-encode this node into `solver`.
        const slit: sat.Lit = switch (aig.nodes.items[nid]) {
            .const_zero => blk: {
                const v0 = try solver.newVar();
                try solver.addUnit(sat.negLit(v0));
                break :blk sat.posLit(v0);
            },
            .input => sat.posLit(try solver.newVar()),
            .and_gate => |g| blk: {
                const y = sat.posLit(try solver.newVar());
                const l0 = local_map[bv.aigNode(g.lhs)];
                const l = if (bv.aigIsInv(g.lhs)) sat.neg(l0) else l0;
                const r0 = local_map[bv.aigNode(g.rhs)];
                const r = if (bv.aigIsInv(g.rhs)) sat.neg(r0) else r0;
                try solver.addBinary(sat.neg(y), l);
                try solver.addBinary(sat.neg(y), r);
                try solver.addTernary(y, sat.neg(l), sat.neg(r));
                break :blk y;
            },
        };
        local_map[nid] = slit;

        const sig = sim[nid];
        const inv_sig = ~sig;
        const canon_sig = if (sig <= inv_sig) sig else inv_sig;
        const cur_aig_lit: bv.AigLit = (nid << 1) | @as(u32, if (sig <= inv_sig) 0 else 1);

        // Constant equivalence check (`sig == 0` or `sig == ~0`)
        if (canon_sig == 0 and aig.nodes.items[nid] == .and_gate) {
            const test_lit = if (sig == 0) slit else sat.neg(slit);
            solver.conflict_budget = sweep_budget;
            const cr = try solver.solveWithAssumptions(&.{test_lit});
            if (cr == .unsat) {
                try solver.addUnit(sat.neg(test_lit));
                merges += 1;
                if (solver.unsat_at_root) break;
                continue;
            }
        }

        if (buckets.get(canon_sig)) |rep_aig| {
            const rep_nid = bv.aigNode(rep_aig);
            if (rep_nid != nid and aig.nodes.items[nid] == .and_gate) {
                const rep_sat0 = local_map[rep_nid];
                const rep_sat = if (bv.aigIsInv(rep_aig)) sat.neg(rep_sat0) else rep_sat0;
                const cur_sat = if (bv.aigIsInv(cur_aig_lit)) sat.neg(slit) else slit;

                // Test `rep_sat != cur_sat` via two assumption checks (`rep & ~cur` and `~rep & cur`)!
                solver.conflict_budget = sweep_budget;
                const r1 = try solver.solveWithAssumptions(&.{ rep_sat, sat.neg(cur_sat) });
                if (r1 == .unsat) {
                    solver.conflict_budget = sweep_budget;
                    const r2 = try solver.solveWithAssumptions(&.{ sat.neg(rep_sat), cur_sat });
                    if (r2 == .unsat) {
                        // Proved `rep_sat <=> cur_sat`! Add both binary clauses permanently and redirect `local_map[nid]`!
                        try solver.addBinary(sat.neg(rep_sat), cur_sat);
                        try solver.addBinary(rep_sat, sat.neg(cur_sat));
                        // Redirect future fanouts of `nid` straight to `rep_sat` (or `~rep_sat`)!
                        local_map[nid] = if (bv.aigIsInv(cur_aig_lit)) sat.neg(rep_sat) else rep_sat;
                        merges += 1;
                    }
                }
            }
        } else {
            try buckets.put(allocator, canon_sig, cur_aig_lit);
        }
    }

    if (merges_out) |mo| mo.* = merges;

    // 4. Final exact SAT check of `root == true` with unlimited budget!
    const root_sat0 = local_map[bv.aigNode(root)];
    const root_sat = if (bv.aigIsInv(root)) sat.neg(root_sat0) else root_sat0;
    solver.conflict_budget = std.math.maxInt(u64);
    try solver.addUnit(root_sat);
    return solver.solve();
}
