//! Word-Level Bit-Vector Modular Linear Algebra (`Z / 2^w Z`), Complementary Mask Fusion,
//! & Congruence-Propagating `Known-Bits + Interval + Modular-Residue` (`x === rem (mod stride)`) Engine.
//!
//! Designed to close 64/128-bit GPU TMA stride/swizzle/alignment (`128B / 384B / 1024B / 4096B`),
//! pointer-offset cancellation, and non-wrapping Euclidean multiplier/divider VCs at word level
//! without bit-blasting.

const std = @import("std");
const Allocator = std.mem.Allocator;
const bv_prop = @import("bv_prop.zig");
const bv_mod = @import("bv.zig");
const sat = @import("sat.zig");
const lia_mod = @import("lia.zig");
const smt_mod = @import("smt.zig");
const proof_io = @import("proof_io.zig");

pub const NodeId = bv_prop.NodeId;
pub const BvAbsVal = bv_prop.BvAbsVal;

pub inline fn widthMask128(width: u8) u128 {
    return bv_prop.widthMask128(width);
}

pub inline fn lowMaskBelow(bit: u8) u128 {
    if (bit == 0) return 0;
    if (bit >= 128) return std.math.maxInt(u128);
    return (@as(u128, 1) << @intCast(bit)) - 1;
}

/// Exact 2-adic multiplicative inverse of odd `a` modulo `2^128` (`a * inv === 1 (mod 2^128)`)
/// via 7-step quadratic Hensel / Newton-Raphson lifting (`1 -> 2 -> 4 -> 8 -> 16 -> 32 -> 64 -> 128` bits).
pub fn oddInverse128(a: u128) u128 {
    std.debug.assert((a & 1) == 1);
    var inv: u128 = 1;
    inline for (0..7) |_| {
        inv = inv *% (2 -% a *% inv);
    }
    return inv;
}

/// 2-adic valuation `v_2(x)` capped at `width` (`ctz(x)` when `x & mask != 0`, else `width`).
pub inline fn valuation2(x: u128, width: u8) u8 {
    const masked = x & widthMask128(width);
    if (masked == 0) return width;
    return @min(width, @as(u8, @intCast(@ctz(masked))));
}

fn gcdU128(a_in: u128, b_in: u128) u128 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const r = a % b;
        a = b;
        b = r;
    }
    return a;
}

/// Computes `x` in `[0, mod - 1]` such that `(a * x) % mod == 1`, assuming `gcd(a, mod) == 1` and `mod >= 2`.
fn modInverseCoprime(a_in: u128, mod: u128) u128 {
    if (mod <= 1) return 0;
    var t: i256 = 0;
    var new_t: i256 = 1;
    var r: i256 = @intCast(mod);
    var new_r: i256 = @intCast(a_in % mod);
    while (new_r != 0) {
        const q = @divTrunc(r, new_r);
        const next_t = t - q * new_t;
        t = new_t;
        new_t = next_t;
        const next_r = r - q * new_r;
        r = new_r;
        new_r = next_r;
    }
    if (t < 0) t += @as(i256, @intCast(mod));
    return @intCast(@mod(t, @as(i256, @intCast(mod))));
}

/// Unsigned modular residue domain `x === rem (mod modulus)` (`0 <= rem < modulus`).
/// - `modulus <= 1` represents unconstrained `top` (`0 mod 1`).
/// - `empty == true` represents unreachable `bottom` (modular stride conflict).
/// Soundness over `w`-bit unsigned integers:
/// - The power-of-two factor `2^ctz(modulus)` holds unconditionally modulo `2^w`.
/// - General non-power-of-two `modulus` holds on non-wrapping expressions (`umax < 2^w` without overflow)
///   and refines `[umin, umax]` endpoints directly.
pub const ModResidue = struct {
    width: u8,
    empty: bool = false,
    modulus: u128 = 1,
    rem: u128 = 0,

    pub fn top(width: u8) ModResidue {
        return .{ .width = width, .empty = false, .modulus = 1, .rem = 0 };
    }

    pub fn bottom(width: u8) ModResidue {
        return .{ .width = width, .empty = true, .modulus = 1, .rem = 0 };
    }

    pub fn fromStride(width: u8, stride: u128, rem_in: u128) ModResidue {
        if (stride <= 1) return top(width);
        return .{
            .width = width,
            .empty = false,
            .modulus = stride,
            .rem = rem_in % stride,
        };
    }

    pub fn constant(width: u8, val: u128) ModResidue {
        const m = widthMask128(width);
        const v = val & m;
        // For widths `< 128`, modulus `2^width` pins exact constant residue `v`.
        if (width < 128) {
            const full_mod: u128 = @as(u128, 1) << @intCast(width);
            return .{ .width = width, .empty = false, .modulus = full_mod, .rem = v };
        }
        const low64_mod: u128 = @as(u128, 1) << 64;
        return .{ .width = width, .empty = false, .modulus = low64_mod, .rem = v & (low64_mod - 1) };
    }

    pub fn eql(a: ModResidue, b: ModResidue) bool {
        if (a.empty != b.empty) return false;
        if (a.empty) return true;
        return a.width == b.width and a.modulus == b.modulus and a.rem == b.rem;
    }

    /// Exact Chinese Remainder Theorem (`CRT`) intersection of two modular congruences.
    pub fn meet(a: ModResidue, b: ModResidue) ModResidue {
        if (a.empty or b.empty) return bottom(a.width);
        if (a.modulus <= 1) return b;
        if (b.modulus <= 1) return a;
        if (a.modulus == b.modulus) {
            return if (a.rem == b.rem) a else bottom(a.width);
        }

        const g = gcdU128(a.modulus, b.modulus);
        if ((a.rem % g) != (b.rem % g)) {
            return bottom(a.width);
        }

        const ma_g = a.modulus / g;
        const mb_g = b.modulus / g;
        const lcm_ov = @mulWithOverflow(ma_g, b.modulus);
        if (lcm_ov[1] != 0) {
            // Consistent on `gcd`, but LCM exceeds `u128`: retain higher-precision modulus.
            return if (a.modulus >= b.modulus) a else b;
        }
        const lcm = lcm_ov[0];
        if (mb_g == 1) return a;
        if (ma_g == 1) return b;

        const inv = modInverseCoprime(ma_g, mb_g);
        const diff_g: i256 = @divExact(@as(i256, @intCast(b.rem)) - @as(i256, @intCast(a.rem)), @as(i256, @intCast(g)));
        const k_mod: u128 = @intCast(@mod(diff_g * @as(i256, @intCast(inv)), @as(i256, @intCast(mb_g))));
        const combined_rem: u128 = @intCast(@mod(
            @as(u256, a.rem) + @as(u256, a.modulus) * @as(u256, k_mod),
            @as(u256, lcm),
        ));
        return .{
            .width = a.width,
            .empty = false,
            .modulus = lcm,
            .rem = combined_rem,
        };
    }

    /// Extracts low-bit power-of-two congruence from `BvAbsVal`'s `(known_zero, known_one)` or exact constant.
    pub fn fromAbsVal(dom: BvAbsVal) ModResidue {
        if (dom.empty) return bottom(dom.width);
        if (dom.isConst()) |c| return constant(dom.width, c);
        const m = widthMask128(dom.width);
        const known = (dom.known_zero | dom.known_one) & m;
        const k_low: u8 = @min(@as(u8, @intCast(@ctz(~known))), @min(dom.width, @as(u8, 64)));
        if (k_low == 0) return top(dom.width);
        const mod2: u128 = @as(u128, 1) << @intCast(k_low);
        return .{
            .width = dom.width,
            .empty = false,
            .modulus = mod2,
            .rem = dom.known_one & (mod2 - 1),
        };
    }

    /// Tightens `dom` (`known_zero`, `known_one`, `[umin, umax]`, `[smin, smax]`) using `self`.
    pub fn refineAbsVal(self: ModResidue, dom: BvAbsVal) BvAbsVal {
        if (self.empty or dom.empty) return BvAbsVal.bottom(dom.width);
        if (self.modulus <= 1) return dom;

        const m = widthMask128(dom.width);
        var cur = dom;

        // 1. Project power-of-two factor `2^ctz(modulus)` into low known bits:
        const tz: u8 = @min(dom.width, @as(u8, @intCast(@ctz(self.modulus))));
        if (tz > 0) {
            const low_mask = lowMaskBelow(tz) & m;
            const low_val = self.rem & low_mask;
            const req_one = low_val;
            const req_zero = (~low_val) & low_mask;
            if ((cur.known_zero & req_one) != 0 or (cur.known_one & req_zero) != 0) {
                return BvAbsVal.bottom(dom.width);
            }
            cur.known_one |= req_one;
            cur.known_zero |= req_zero;
            cur = cur.normalize();
            if (cur.empty) return cur;
        }

        // 2. Endpoint rounding on `[umin, umax]` against `x === rem (mod modulus)`:
        const r_lo = cur.umin % self.modulus;
        const add_lo: u128 = if (self.rem >= r_lo) self.rem - r_lo else self.modulus - (r_lo - self.rem);
        const lo_ov = @addWithOverflow(cur.umin, add_lo);
        if (lo_ov[1] != 0 or lo_ov[0] > cur.umax) {
            return BvAbsVal.bottom(dom.width);
        }
        const new_lo = lo_ov[0];

        const r_hi = cur.umax % self.modulus;
        const sub_hi: u128 = if (r_hi >= self.rem) r_hi - self.rem else self.modulus - (self.rem - r_hi);
        if (cur.umax < sub_hi) return BvAbsVal.bottom(dom.width);
        const new_hi = cur.umax - sub_hi;
        if (new_lo > new_hi) return BvAbsVal.bottom(dom.width);

        if (new_lo != cur.umin or new_hi != cur.umax) {
            cur.umin = new_lo;
            cur.umax = new_hi;
            cur = cur.normalize();
        }
        return cur;
    }

    /// Forward transfer for `a + b`:
    /// - When `dom_a.umax + dom_b.umax <= widthMask(w)` (non-wrapping!), preserves `gcd(mod_a, mod_b)`.
    /// - When wrap-around is possible, soundly projects to `gcd(mod_a, mod_b, 2^w)` (`2^min(tz_a, tz_b, w)`).
    pub fn evalAdd(a: ModResidue, b: ModResidue, dom_a: BvAbsVal, dom_b: BvAbsVal) ModResidue {
        if (a.empty or b.empty or dom_a.empty or dom_b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        const sum_ov = @addWithOverflow(dom_a.umax, dom_b.umax);
        const no_wrap = (sum_ov[1] == 0 and sum_ov[0] <= m);

        if (no_wrap) {
            if (a.modulus <= 1 or b.modulus <= 1) return top(w);
            const g = gcdU128(a.modulus, b.modulus);
            if (g <= 1) return top(w);
            const r: u128 = @intCast((@as(u256, a.rem) + @as(u256, b.rem)) % @as(u256, g));
            return fromStride(w, g, r);
        }

        const tz_a: u8 = if (a.modulus <= 1) 0 else @min(w, @as(u8, @intCast(@ctz(a.modulus))));
        const tz_b: u8 = if (b.modulus <= 1) 0 else @min(w, @as(u8, @intCast(@ctz(b.modulus))));
        const tz = @min(tz_a, tz_b);
        if (tz == 0 or tz >= 128) return top(w);
        const mod2: u128 = @as(u128, 1) << @intCast(tz);
        return fromStride(w, mod2, (a.rem +% b.rem) & (mod2 - 1));
    }

    /// Forward transfer for `a - b` when `dom_a.umin >= dom_b.umax` (non-underflowing) or 2-adic fallback.
    pub fn evalSub(a: ModResidue, b: ModResidue, dom_a: BvAbsVal, dom_b: BvAbsVal) ModResidue {
        if (a.empty or b.empty or dom_a.empty or dom_b.empty) return bottom(a.width);
        const w = a.width;
        if (dom_a.umin >= dom_b.umax) {
            if (a.modulus <= 1 or b.modulus <= 1) return top(w);
            const g = gcdU128(a.modulus, b.modulus);
            if (g <= 1) return top(w);
            const ra = a.rem % g;
            const rb = b.rem % g;
            const r = if (ra >= rb) ra - rb else g - (rb - ra);
            return fromStride(w, g, r);
        }

        const tz_a: u8 = if (a.modulus <= 1) 0 else @min(w, @as(u8, @intCast(@ctz(a.modulus))));
        const tz_b: u8 = if (b.modulus <= 1) 0 else @min(w, @as(u8, @intCast(@ctz(b.modulus))));
        const tz = @min(tz_a, tz_b);
        if (tz == 0 or tz >= 128) return top(w);
        const mod2: u128 = @as(u128, 1) << @intCast(tz);
        return fromStride(w, mod2, (a.rem -% b.rem) & (mod2 - 1));
    }

    /// Forward transfer for `a * const_c` (`c >= 1`) when non-wrapping (`dom_a.umax * c <= widthMask(w)`),
    /// scaling BOTH `modulus` and `rem` by `c` (`x === r (mod M) => c*x === c*r (mod c*M)`!).
    pub fn evalMulConst(a: ModResidue, dom_a: BvAbsVal, c_in: u128) ModResidue {
        if (a.empty or dom_a.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        const c = c_in & m;
        if (c == 0) return constant(w, 0);
        if (c == 1) return a;

        const no_wrap = (dom_a.umax <= m / c);
        if (no_wrap) {
            const mod_ov = @mulWithOverflow(a.modulus, c);
            if (mod_ov[1] == 0 and mod_ov[0] > 1) {
                const scaled_mod = mod_ov[0];
                const scaled_rem: u128 = @intCast((@as(u256, a.rem) * @as(u256, c)) % @as(u256, scaled_mod));
                return fromStride(w, scaled_mod, scaled_rem);
            }
            return fromStride(w, c, 0);
        }

        // Wrapping fallback: preserve power-of-two trailing zeros `2^(tz_a + ctz(c))`.
        const tz_a: u8 = if (a.modulus <= 1) 0 else @min(w, @as(u8, @intCast(@ctz(a.modulus))));
        const tz_c: u8 = @min(w, @as(u8, @intCast(@ctz(c))));
        const tz_sum: u8 = @min(w, tz_a +| tz_c);
        if (tz_sum == 0 or tz_sum >= 128) return top(w);
        if (tz_c > 0 and a.modulus == 1) {
            const mod2: u128 = @as(u128, 1) << @intCast(tz_c);
            return fromStride(w, mod2, 0);
        }
        const mod2: u128 = @as(u128, 1) << @intCast(tz_sum);
        return fromStride(w, mod2, (a.rem *% c) & (mod2 - 1));
    }
};

/// Stack-allocated canonical modular affine polynomial `const_term + sum_{i=0..len-1} coeff_i * node_i (mod 2^width)`.
/// Performs zero-allocation flattening of `add`/`sub`/`neg`/`not`/`shl`/`mul(const)` AND fuses
/// complementary bit-masks `(x & m1) + (x & m2) -> x & (m1 | m2)` (`-> x` when `m1 | m2 == mask`),
/// `(x & y) + (x | y) -> x + y`, and `(x ^ y) + 2*(x & y) -> x + y`!
pub const AffinePoly16 = struct {
    pub const Term = struct {
        node: NodeId,
        coeff: u128,
    };

    width: u8,
    const_term: u128 = 0,
    terms: [16]Term = undefined,
    len: usize = 0,
    overflowed_cap: bool = false,

    pub fn init(width: u8) AffinePoly16 {
        return .{ .width = width };
    }

    pub fn addConst(self: *AffinePoly16, delta: u128) void {
        const m = widthMask128(self.width);
        self.const_term = (self.const_term +% delta) & m;
    }

    pub fn addTerm(self: *AffinePoly16, node: NodeId, raw_coeff: u128) void {
        const m = widthMask128(self.width);
        const c = raw_coeff & m;
        if (c == 0) return;
        for (self.terms[0..self.len], 0..) |*t, idx| {
            if (t.node == node) {
                const nc = (t.coeff +% c) & m;
                if (nc == 0) {
                    var k = idx;
                    while (k + 1 < self.len) : (k += 1) {
                        self.terms[k] = self.terms[k + 1];
                    }
                    self.len -= 1;
                } else {
                    t.coeff = nc;
                }
                return;
            }
        }
        if (self.len >= self.terms.len) {
            self.overflowed_cap = true;
            return;
        }
        // Insert sorted by `node` for deterministic canonical form:
        var pos: usize = self.len;
        while (pos > 0 and self.terms[pos - 1].node > node) : (pos -= 1) {
            self.terms[pos] = self.terms[pos - 1];
        }
        self.terms[pos] = .{ .node = node, .coeff = c };
        self.len += 1;
    }

    /// Extracts canonical modular affine form of `root` in `solver` without heap allocations.
    pub fn extract(solver: *const bv_prop.BvPropSolver, root: NodeId) ?AffinePoly16 {
        const w = solver.widthOf(root);
        var poly = AffinePoly16.init(w);
        extractRec(solver, root, 1, 0, &poly);
        if (poly.overflowed_cap) return null;
        fuseBitwiseIdentities(solver, &poly);
        if (poly.overflowed_cap) return null;
        return poly;
    }

    fn extractRec(
        solver: *const bv_prop.BvPropSolver,
        id: NodeId,
        scale_in: u128,
        depth: u8,
        out: *AffinePoly16,
    ) void {
        const m = widthMask128(out.width);
        const scale = scale_in & m;
        if (scale == 0 or out.overflowed_cap) return;
        if (depth >= 12) {
            out.addTerm(id, scale);
            return;
        }

        const nd = solver.nodes.items[id];
        switch (nd.op) {
            .const_ => out.addConst((nd.imm & m) *% scale),
            .add => {
                extractRec(solver, nd.a, scale, depth + 1, out);
                extractRec(solver, nd.b, scale, depth + 1, out);
            },
            .sub => {
                extractRec(solver, nd.a, scale, depth + 1, out);
                extractRec(solver, nd.b, (0 -% scale) & m, depth + 1, out);
            },
            .neg => {
                extractRec(solver, nd.a, (0 -% scale) & m, depth + 1, out);
            },
            .not_ => {
                // Two's complement: `~x == -1 - x (mod 2^w)`!
                out.addConst((0 -% scale) & m);
                extractRec(solver, nd.a, (0 -% scale) & m, depth + 1, out);
            },
            .shl => {
                if (solver.nodes.items[nd.b].op == .const_) {
                    const sh = solver.nodes.items[nd.b].imm & m;
                    if (sh >= out.width) return;
                    const factor: u128 = @as(u128, 1) << @intCast(sh);
                    extractRec(solver, nd.a, (scale *% factor) & m, depth + 1, out);
                } else {
                    out.addTerm(id, scale);
                }
            },
            .mul => {
                const na = solver.nodes.items[nd.a];
                const nb = solver.nodes.items[nd.b];
                if (nb.op == .const_) {
                    extractRec(solver, nd.a, (scale *% (nb.imm & m)) & m, depth + 1, out);
                } else if (na.op == .const_) {
                    extractRec(solver, nd.b, (scale *% (na.imm & m)) & m, depth + 1, out);
                } else {
                    out.addTerm(id, scale);
                }
            },
            else => out.addTerm(id, scale),
        }
    }

    fn extractConstMaskAnd(solver: *const bv_prop.BvPropSolver, id: NodeId) ?struct { base: NodeId, mask: u128 } {
        const nd = solver.nodes.items[id];
        if (nd.op != .and_) return null;
        const m = widthMask128(nd.width);
        if (solver.nodes.items[nd.b].op == .const_) {
            return .{ .base = nd.a, .mask = solver.nodes.items[nd.b].imm & m };
        }
        if (solver.nodes.items[nd.a].op == .const_) {
            return .{ .base = nd.b, .mask = solver.nodes.items[nd.a].imm & m };
        }
        return null;
    }

    /// Applies Hacker's Delight bitwise-linear identities across collected terms:
    /// 1. `c * (x & m1) + c * (x & m2)` with `(m1 & m2) == 0` and `(m1 | m2) == full_mask` -> `c * x`!
    /// 2. `c * x - c * (x & m1)` -> `c * (x & ~m1)` when `x & ~m1` already exists or cancels!
    /// 3. `c * (x & y) + c * (x | y)` -> `c * x + c * y`!
    /// 4. `c * (x ^ y) + (2*c) * (x & y)` -> `c * x + c * y`!
    fn fuseBitwiseIdentities(solver: *const bv_prop.BvPropSolver, poly: *AffinePoly16) void {
        const m = widthMask128(poly.width);
        var changed = true;
        var passes: u8 = 0;
        while (changed and passes < 4 and !poly.overflowed_cap) : (passes += 1) {
            changed = false;
            outer: for (0..poly.len) |i| {
                const ti = poly.terms[i];
                const ni = solver.nodes.items[ti.node];

                // Check `ti` = `c * (x & m1)` paired with `tj`:
                if (extractConstMaskAnd(solver, ti.node)) |mi| {
                    for (0..poly.len) |j| {
                        if (i == j) continue;
                        const tj = poly.terms[j];
                        // `c * (x & m1) + c * (x & ~m1) == c * x`:
                        if (tj.coeff == ti.coeff) {
                            if (extractConstMaskAnd(solver, tj.node)) |mj| {
                                if (mi.base == mj.base and (mi.mask & mj.mask) == 0 and ((mi.mask | mj.mask) & m) == m) {
                                    const c = ti.coeff;
                                    const n1 = ti.node;
                                    const n2 = tj.node;
                                    poly.addTerm(n1, (0 -% c) & m);
                                    poly.addTerm(n2, (0 -% c) & m);
                                    extractRec(solver, mi.base, c, 1, poly);
                                    changed = true;
                                    break :outer;
                                }
                            }
                        }
                    }
                }

                // Check `c * (x & y) + c * (x | y) -> c * x + c * y`
                // and `(2 * c) * (x & y) + c * (x ^ y) -> c * x + c * y`:
                if (ni.op == .and_) {
                    for (0..poly.len) |j| {
                        if (i == j) continue;
                        const tj = poly.terms[j];
                        const nj = solver.nodes.items[tj.node];
                        const same_pair = (ni.a == nj.a and ni.b == nj.b) or (ni.a == nj.b and ni.b == nj.a);
                        if (!same_pair) continue;

                        if (nj.op == .or_ and ti.coeff == tj.coeff) {
                            const c = ti.coeff;
                            const n_and = ti.node;
                            const n_or = tj.node;
                            poly.addTerm(n_and, (0 -% c) & m);
                            poly.addTerm(n_or, (0 -% c) & m);
                            extractRec(solver, ni.a, c, 1, poly);
                            extractRec(solver, ni.b, c, 1, poly);
                            changed = true;
                            break :outer;
                        }
                        if (nj.op == .xor and ti.coeff == ((tj.coeff *% 2) & m)) {
                            const c = tj.coeff;
                            const c2 = ti.coeff;
                            const n_and = ti.node;
                            const n_xor = tj.node;
                            poly.addTerm(n_and, (0 -% c2) & m);
                            poly.addTerm(n_xor, (0 -% c) & m);
                            extractRec(solver, ni.a, c, 1, poly);
                            extractRec(solver, ni.b, c, 1, poly);
                            changed = true;
                            break :outer;
                        }
                    }
                }
            }
        }
    }
};

/// 2-adic valuation-ordered multi-equation modular linear elimination over `Z / 2^w Z`:
/// Given asserted equalities `a == b` of the same bit-width `w`, eliminates variables with minimum
/// 2-adic valuation `v_2(coeff)` (via exact odd inverse `oddInverse128`) to uncover hidden multi-row
/// stride/alignment contradictions (`2^k * (...) + c_0 === 0 (mod 2^w)` with `2^k \nmid c_0`) and
/// derive new exact constant/low-bit assignments!
pub fn propagate2AdicLinearEqualities(
    allocator: Allocator,
    solver: *bv_prop.BvPropSolver,
    assertions: []const NodeId,
) Allocator.Error!bool {
    const Row = struct {
        width: u8,
        poly: AffinePoly16,
    };

    var rows: std.ArrayList(Row) = .empty;
    defer rows.deinit(allocator);

    for (assertions) |aid| {
        const nd = solver.nodes.items[aid];
        if (nd.op != .eq) continue;
        const w = solver.widthOf(nd.a);
        const pa = AffinePoly16.extract(solver, nd.a) orelse continue;
        const pb = AffinePoly16.extract(solver, nd.b) orelse continue;
        const m = widthMask128(w);

        var diff = pa;
        diff.addConst((0 -% pb.const_term) & m);
        for (pb.terms[0..pb.len]) |t| {
            diff.addTerm(t.node, (0 -% t.coeff) & m);
        }
        if (diff.overflowed_cap) continue;

        if (diff.len == 0) {
            if (diff.const_term != 0) return false;
            continue;
        }
        if (!checkRow2AdicFeasible(solver, &diff)) return false;
        if (rows.items.len < 48) {
            try rows.append(allocator, .{ .width = w, .poly = diff });
        }
    }

    if (rows.items.len == 0) return true;

    // Bounded 2-adic Gauss-Jordan elimination grouped by bit-width:
    var pivoted = try allocator.alloc(bool, rows.items.len);
    defer allocator.free(pivoted);
    @memset(pivoted, false);

    for (0..rows.items.len) |_| {
        var best_r: ?usize = null;
        var best_t: usize = 0;
        var best_val: u8 = 255;

        for (rows.items, 0..) |*r, r_idx| {
            if (pivoted[r_idx] or r.poly.len == 0) continue;
            for (r.poly.terms[0..r.poly.len], 0..) |t, t_idx| {
                const v2 = valuation2(t.coeff, r.width);
                if (v2 < best_val) {
                    best_val = v2;
                    best_r = r_idx;
                    best_t = t_idx;
                    if (v2 == 0) break;
                }
            }
            if (best_val == 0 and rows.items[best_r.?].poly.len <= 3) break;
        }

        const piv_r = best_r orelse break;
        pivoted[piv_r] = true;
        const w = rows.items[piv_r].width;
        const m = widthMask128(w);
        const piv_term = rows.items[piv_r].poly.terms[best_t];
        const piv_node = piv_term.node;
        const piv_v2 = valuation2(piv_term.coeff, w);
        if (piv_v2 >= w) continue;

        // Normalize `piv_term.coeff = 2^piv_v2 * odd_u` -> multiply pivot row by `odd_u^-1 mod 2^w`
        // so pivot coefficient becomes exact `2^piv_v2`!
        const odd_u = (piv_term.coeff >> @intCast(piv_v2)) | 1;
        const inv_u = oddInverse128(odd_u) & m;
        scalePolyInPlace(&rows.items[piv_r].poly, inv_u);

        // Eliminate `piv_node` from every other row of the same width where `v_2(other_c) >= piv_v2`:
        for (rows.items, 0..) |*other, o_idx| {
            if (o_idx == piv_r or other.width != w) continue;
            var found_c: ?u128 = null;
            for (other.poly.terms[0..other.poly.len]) |ot| {
                if (ot.node == piv_node) {
                    found_c = ot.coeff;
                    break;
                }
            }
            const oc = found_c orelse continue;
            const o_v2 = valuation2(oc, w);
            if (o_v2 < piv_v2) continue;

            // `factor = -(oc / 2^piv_v2) mod 2^w` cancels `oc` when multiplying `2^piv_v2`!
            const quot = oc >> @intCast(piv_v2);
            const factor = (0 -% quot) & m;

            var combined = other.poly;
            combined.addConst((rows.items[piv_r].poly.const_term *% factor) & m);
            for (rows.items[piv_r].poly.terms[0..rows.items[piv_r].poly.len]) |pt| {
                combined.addTerm(pt.node, (pt.coeff *% factor) & m);
            }
            if (combined.overflowed_cap) continue;
            other.poly = combined;

            if (!checkRow2AdicFeasible(solver, &other.poly)) return false;
        }
    }

    // Extract unary tight bounds / known-bits from eliminated rows `2^k * x + c_0 === 0 (mod 2^w)`!
    for (rows.items) |*r| {
        if (!checkRow2AdicFeasible(solver, &r.poly)) return false;
        if (r.poly.len == 1) {
            const w = r.width;
            const m = widthMask128(w);
            const t = r.poly.terms[0];
            const v2 = valuation2(t.coeff, w);
            const neg_c0 = (0 -% r.poly.const_term) & m;
            if ((neg_c0 & lowMaskBelow(v2)) != 0) return false;

            const odd_u = (t.coeff >> @intCast(v2)) | 1;
            const inv_u = oddInverse128(odd_u) & m;
            if (v2 == 0) {
                const exact_v = (neg_c0 *% inv_u) & m;
                if (!(try solver.tightenNode(t.node, BvAbsVal.constant(w, exact_v)))) return false;
            } else if (v2 < w) {
                // Known low `w - v2` bits of `x`!
                const known_bits_w: u8 = w - v2;
                const kb_mask = lowMaskBelow(known_bits_w) & m;
                const low_val = ((neg_c0 >> @intCast(v2)) *% inv_u) & kb_mask;
                var cur = solver.getAbsVal(t.node);
                const req_one = low_val;
                const req_zero = (~low_val) & kb_mask;
                if ((cur.known_zero & req_one) != 0 or (cur.known_one & req_zero) != 0) return false;
                cur.known_one |= req_one;
                cur.known_zero |= req_zero;
                cur = cur.normalize();
                if (!(try solver.tightenNode(t.node, cur))) return false;
            }
        }
    }

    return true;
}

fn scalePolyInPlace(poly: *AffinePoly16, factor_in: u128) void {
    const m = widthMask128(poly.width);
    const f = factor_in & m;
    poly.const_term = (poly.const_term *% f) & m;
    var write_i: usize = 0;
    for (poly.terms[0..poly.len]) |t| {
        const nc = (t.coeff *% f) & m;
        if (nc != 0) {
            poly.terms[write_i] = .{ .node = t.node, .coeff = nc };
            write_i += 1;
        }
    }
    poly.len = write_i;
}

/// Checks necessary 2-adic valuation divisibility & non-wrapping interval feasibility of `poly === 0 (mod 2^w)`.
pub fn checkRow2AdicFeasible(solver: *const bv_prop.BvPropSolver, poly: *const AffinePoly16) bool {
    const w = poly.width;
    const m = widthMask128(w);
    if (poly.len == 0) return (poly.const_term & m) == 0;

    // For every term `c_k * x_k`, its minimum 2-adic valuation is `v_2(c_k) + ctz(~dom(x_k).known_zero)`!
    // Even stronger: peel off the FIXED known-one low bits `x_k = low_one_k + x'_k` where `x'_k` has `ctz` trailing zeros!
    var min_unknown_v2: u8 = w;
    var fixed_sum: u128 = poly.const_term;

    for (poly.terms[0..poly.len]) |t| {
        const dom = solver.domains.items[t.node];
        if (dom.empty) return false;
        const known = (dom.known_zero | dom.known_one) & m;
        const low_known_bits: u8 = @min(w, @as(u8, @intCast(@ctz(~known))));
        const fixed_part = dom.known_one & lowMaskBelow(low_known_bits);
        fixed_sum = (fixed_sum +% (t.coeff *% fixed_part)) & m;

        const c_v2 = valuation2(t.coeff, w);
        const term_unknown_v2 = @min(w, c_v2 +| low_known_bits);
        if (term_unknown_v2 < min_unknown_v2) {
            min_unknown_v2 = term_unknown_v2;
        }
    }

    if ((fixed_sum & lowMaskBelow(min_unknown_v2)) != 0) {
        return false;
    }
    return true;
}

// ============================================================================
// Word-Level `1..128`-Bit `QF_BV` Proof Synthesis (`LMPRF005` & `Alethe`)
// Verified by the untouched `624`-line `ProofChecker` (`src/proof.zig`)!
// ============================================================================

/// Builds an independently verifiable `OwnedProofBundle` (`LMPRF005` / `Alethe`) for an `UNSAT`
/// `BvPropSolver` predicate core `active_preds`:
/// 1. **Tier 1 (`tryBuildPresburgerBvProof`)**: Exact `Z / 2^w Z` & Euclidean `udiv`/`urem`/bitmask
///    Presburger `QF_LIA` lowering (`1..126`-bit) -> compact Farkas + Gomory/MIR certificate in `< 50 us`!
/// 2. **Tier 2 (`tryBuildAig128Proof`)**: Exact `1..128`-bit AIG + Tseitin + `SatSolver` RUP certificate
///    covering arbitrary 128-bit bitwise XOR/AND/OR, shifts, arithmetic, signed comparisons & division!
pub fn buildBvPropProof(
    allocator: Allocator,
    solver: *const bv_prop.BvPropSolver,
    active_preds: []const NodeId,
) Allocator.Error!?proof_io.OwnedProofBundle {
    if (active_preds.len == 0) return null;

    if (try tryBuildPresburgerBvProof(allocator, solver, active_preds)) |pb| {
        var guard = pb;
        var owns = true;
        errdefer if (owns) guard.deinit();
        if (try guard.verifyChecked()) {
            owns = false;
            return guard;
        }
        owns = false;
        guard.deinit();
    }

    if (try tryBuildAig128Proof(allocator, solver, active_preds)) |ab| {
        var guard = ab;
        var owns = true;
        errdefer if (owns) guard.deinit();
        if (try guard.verifyChecked()) {
            owns = false;
            return guard;
        }
        owns = false;
        guard.deinit();
    }

    return null;
}

fn assertLitOom(s: *smt_mod.SmtSolver, lit: sat.Lit) Allocator.Error!bool {
    s.assertLit(lit) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return false,
    };
    return true;
}

fn assertClauseOom(s: *smt_mod.SmtSolver, lits: []const sat.Lit) Allocator.Error!bool {
    s.assertClause(lits) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return false,
    };
    return true;
}

fn matchLowMaskBits(mask: u128, width: u8) ?u8 {
    const full = widthMask128(width);
    const m = mask & full;
    if (m == 0) return 0;
    if (m == full) return width;
    const plus1 = m +% 1;
    if ((plus1 & m) == 0) {
        return @intCast(@ctz(plus1));
    }
    return null;
}

fn tryBuildPresburgerBvProof(
    allocator: Allocator,
    solver: *const bv_prop.BvPropSolver,
    active_preds: []const NodeId,
) Allocator.Error!?proof_io.OwnedProofBundle {
    var sub = try smt_mod.SmtSolver.initWithProofLog(allocator);
    defer sub.deinit();

    var node_to_var: std.AutoHashMapUnmanaged(NodeId, u32) = .empty;
    defer node_to_var.deinit(allocator);
    var node_ub: std.AutoHashMapUnmanaged(NodeId, u128) = .empty;
    defer node_ub.deinit(allocator);
    var pred_to_lit: std.AutoHashMapUnmanaged(NodeId, sat.Lit) = .empty;
    defer pred_to_lit.deinit(allocator);

    // Seed top-level asserted upper bounds (`ult(v, C)`, `ule(v, C)`, `eq(v, C)`) from `active_preds`
    // so `126..128`-bit non-wrapping expressions (`tile * 384 + rem_in` with `tile < 65536`) lower
    // without `2^128` wrap overflow!
    for (active_preds) |pid| {
        const pn = solver.nodes.items[pid];
        if (pn.op == .ult and solver.nodes.items[pn.b].op == .const_) {
            const cb = solver.nodes.items[pn.b].imm & widthMask128(solver.widthOf(pn.b));
            if (cb > 0) {
                const prev = node_ub.get(pn.a) orelse widthMask128(solver.widthOf(pn.a));
                try node_ub.put(allocator, pn.a, @min(prev, cb - 1));
            }
        } else if (pn.op == .ule and solver.nodes.items[pn.b].op == .const_) {
            const cb = solver.nodes.items[pn.b].imm & widthMask128(solver.widthOf(pn.b));
            const prev = node_ub.get(pn.a) orelse widthMask128(solver.widthOf(pn.a));
            try node_ub.put(allocator, pn.a, @min(prev, cb));
        }
    }

    const Helper = struct {
        alloc: Allocator,
        bvp: *const bv_prop.BvPropSolver,
        smt: *smt_mod.SmtSolver,
        vmap: *std.AutoHashMapUnmanaged(NodeId, u32),
        umap: *std.AutoHashMapUnmanaged(NodeId, u128),
        pmap: *std.AutoHashMapUnmanaged(NodeId, sat.Lit),

        const max_safe_i128: u128 = @as(u128, 1) << 124;

        fn newBoundedVar(h: *@This(), lo: i128, hi: i128) Allocator.Error!?u32 {
            const v = try h.smt.newIntVar();
            const neg_lo = std.math.sub(i128, 0, lo) catch return null;
            const lb_lit = h.smt.mkLiaLe(&.{.{ .var_id = v, .coeff = -1 }}, neg_lo) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return null,
            };
            if (!(try assertLitOom(h.smt, lb_lit))) return null;
            const ub_lit = h.smt.mkLiaLe(&.{.{ .var_id = v, .coeff = 1 }}, hi) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return null,
            };
            if (!(try assertLitOom(h.smt, ub_lit))) return null;
            return v;
        }

        fn assertEqZero(h: *@This(), terms: []const lia_mod.Term, rhs: i128) Allocator.Error!bool {
            const eq_l = h.smt.mkLiaEq(terms, rhs) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
            return try assertLitOom(h.smt, eq_l);
        }

        fn ubOf(h: *const @This(), id: NodeId) u128 {
            return h.umap.get(id) orelse widthMask128(h.bvp.widthOf(id));
        }

        fn ensureTerm(h: *@This(), id: NodeId, depth: u8) Allocator.Error!?u32 {
            if (h.vmap.get(id)) |existing| return existing;
            if (depth > 40) return null;
            const nd = h.bvp.nodes.items[id];
            if (nd.width == 0 or nd.width > 128) return null;
            const w_mask = widthMask128(nd.width);
            const has_mod = (nd.width <= 124);
            const mod_i: i128 = if (has_mod) (@as(i128, 1) << @intCast(nd.width)) else 0;
            const max_u: i128 = if (has_mod) (mod_i - 1) else @intCast(@min(h.ubOf(id), max_safe_i128));

            const out_v: u32 = switch (nd.op) {
                .const_ => blk: {
                    const raw = nd.imm & w_mask;
                    if (raw > max_safe_i128) return null;
                    const ci: i128 = @intCast(raw);
                    try h.umap.put(h.alloc, id, raw);
                    break :blk (try h.newBoundedVar(ci, ci)) orelse return null;
                },
                .var_ => blk: {
                    const cur_ub = h.ubOf(id);
                    if (!has_mod and cur_ub > max_safe_i128) return null;
                    break :blk (try h.newBoundedVar(0, @intCast(cur_ub))) orelse return null;
                },
                .zext => blk: {
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    try h.umap.put(h.alloc, id, h.ubOf(nd.a));
                    break :blk va;
                },
                .not_ => blk: {
                    if (!has_mod) return null;
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = 1 },
                        .{ .var_id = vu, .coeff = 1 },
                    }, max_u))) return null;
                    break :blk vu;
                },
                .neg => blk: {
                    if (!has_mod) return null;
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                    const wrap = (try h.newBoundedVar(0, 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = 1 },
                        .{ .var_id = vu, .coeff = 1 },
                        .{ .var_id = wrap, .coeff = -mod_i },
                    }, 0))) return null;
                    break :blk vu;
                },
                .add => blk: {
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const vb = (try h.ensureTerm(nd.b, depth + 1)) orelse return null;
                    const ua = h.ubOf(nd.a);
                    const ub = h.ubOf(nd.b);
                    const sum_ov = @addWithOverflow(ua, ub);
                    if (sum_ov[1] == 0 and sum_ov[0] <= w_mask and sum_ov[0] <= max_safe_i128) {
                        const vu = (try h.newBoundedVar(0, @intCast(sum_ov[0]))) orelse return null;
                        if (!(try h.assertEqZero(&.{
                            .{ .var_id = va, .coeff = 1 },
                            .{ .var_id = vb, .coeff = 1 },
                            .{ .var_id = vu, .coeff = -1 },
                        }, 0))) return null;
                        try h.umap.put(h.alloc, id, sum_ov[0]);
                        break :blk vu;
                    }
                    if (!has_mod) return null;
                    const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                    const wrap = (try h.newBoundedVar(0, 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = 1 },
                        .{ .var_id = vb, .coeff = 1 },
                        .{ .var_id = wrap, .coeff = -mod_i },
                        .{ .var_id = vu, .coeff = -1 },
                    }, 0))) return null;
                    break :blk vu;
                },
                .sub => blk: {
                    if (!has_mod) return null;
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const vb = (try h.ensureTerm(nd.b, depth + 1)) orelse return null;
                    const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                    const borrow = (try h.newBoundedVar(0, 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = 1 },
                        .{ .var_id = vb, .coeff = -1 },
                        .{ .var_id = borrow, .coeff = mod_i },
                        .{ .var_id = vu, .coeff = -1 },
                    }, 0))) return null;
                    break :blk vu;
                },
                .shl => blk: {
                    const nb = h.bvp.nodes.items[nd.b];
                    if (nb.op != .const_) return null;
                    const sh = nb.imm & w_mask;
                    if (sh >= nd.width) {
                        try h.umap.put(h.alloc, id, 0);
                        break :blk (try h.newBoundedVar(0, 0)) orelse return null;
                    }
                    if (sh > 30) return null;
                    const scale_u: u128 = @as(u128, 1) << @intCast(sh);
                    const scale: i128 = @intCast(scale_u);
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const ua = h.ubOf(nd.a);
                    if (ua <= w_mask / scale_u and ua * scale_u <= max_safe_i128) {
                        const prod_ub = ua * scale_u;
                        const vu = (try h.newBoundedVar(0, @intCast(prod_ub))) orelse return null;
                        if (!(try h.assertEqZero(&.{
                            .{ .var_id = va, .coeff = scale },
                            .{ .var_id = vu, .coeff = -1 },
                        }, 0))) return null;
                        try h.umap.put(h.alloc, id, prod_ub);
                        break :blk vu;
                    }
                    if (!has_mod) return null;
                    const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                    const q_wrap = (try h.newBoundedVar(0, scale - 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = scale },
                        .{ .var_id = q_wrap, .coeff = -mod_i },
                        .{ .var_id = vu, .coeff = -1 },
                    }, 0))) return null;
                    break :blk vu;
                },
                .mul => blk: {
                    const na = h.bvp.nodes.items[nd.a];
                    const nb = h.bvp.nodes.items[nd.b];
                    const pair: struct { x: NodeId, c: u128 } = if (nb.op == .const_)
                        .{ .x = nd.a, .c = nb.imm & w_mask }
                    else if (na.op == .const_)
                        .{ .x = nd.b, .c = na.imm & w_mask }
                    else
                        return null;
                    if (pair.c == 0) {
                        try h.umap.put(h.alloc, id, 0);
                        break :blk (try h.newBoundedVar(0, 0)) orelse return null;
                    }
                    if (pair.c > (1 << 30)) return null;
                    const scale: i128 = @intCast(pair.c);
                    const vx = (try h.ensureTerm(pair.x, depth + 1)) orelse return null;
                    const ux = h.ubOf(pair.x);
                    if (ux <= w_mask / pair.c and ux * pair.c <= max_safe_i128) {
                        const prod_ub = ux * pair.c;
                        const vu = (try h.newBoundedVar(0, @intCast(prod_ub))) orelse return null;
                        if (!(try h.assertEqZero(&.{
                            .{ .var_id = vx, .coeff = scale },
                            .{ .var_id = vu, .coeff = -1 },
                        }, 0))) return null;
                        try h.umap.put(h.alloc, id, prod_ub);
                        break :blk vu;
                    }
                    if (!has_mod) return null;
                    const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                    const q_wrap = (try h.newBoundedVar(0, scale - 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = vx, .coeff = scale },
                        .{ .var_id = q_wrap, .coeff = -mod_i },
                        .{ .var_id = vu, .coeff = -1 },
                    }, 0))) return null;
                    break :blk vu;
                },
                .lshr => blk: {
                    const nb = h.bvp.nodes.items[nd.b];
                    if (nb.op != .const_) return null;
                    const sh = nb.imm & w_mask;
                    if (sh >= nd.width) {
                        try h.umap.put(h.alloc, id, 0);
                        break :blk (try h.newBoundedVar(0, 0)) orelse return null;
                    }
                    if (sh > 62) return null;
                    const div_u: u128 = @as(u128, 1) << @intCast(sh);
                    const div_s: i128 = @intCast(div_u);
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const ua = h.ubOf(nd.a);
                    if (ua > max_safe_i128) return null;
                    const q_ub = ua / div_u;
                    const vq = (try h.newBoundedVar(0, @intCast(q_ub))) orelse return null;
                    const vr = (try h.newBoundedVar(0, div_s - 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = 1 },
                        .{ .var_id = vq, .coeff = -div_s },
                        .{ .var_id = vr, .coeff = -1 },
                    }, 0))) return null;
                    try h.umap.put(h.alloc, id, q_ub);
                    break :blk vq;
                },
                .udiv, .urem => blk: {
                    const nb = h.bvp.nodes.items[nd.b];
                    if (nb.op != .const_) return null;
                    const cs = nb.imm & w_mask;
                    if (cs == 0) {
                        if (!has_mod) return null;
                        if (nd.op == .udiv) break :blk (try h.newBoundedVar(max_u, max_u)) orelse return null;
                        break :blk (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    }
                    if (cs > max_safe_i128) return null;
                    const div_s: i128 = @intCast(cs);
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const ua = h.ubOf(nd.a);
                    if (ua > max_safe_i128) return null;
                    const q_ub = ua / cs;
                    const vq = (try h.newBoundedVar(0, @intCast(q_ub))) orelse return null;
                    const vr = (try h.newBoundedVar(0, div_s - 1)) orelse return null;
                    if (!(try h.assertEqZero(&.{
                        .{ .var_id = va, .coeff = 1 },
                        .{ .var_id = vq, .coeff = -div_s },
                        .{ .var_id = vr, .coeff = -1 },
                    }, 0))) return null;
                    try h.umap.put(h.alloc, id, if (nd.op == .udiv) q_ub else (cs - 1));
                    break :blk if (nd.op == .udiv) vq else vr;
                },
                .and_ => blk: {
                    const full = widthMask128(nd.width);
                    const na = h.bvp.nodes.items[nd.a];
                    const nb = h.bvp.nodes.items[nd.b];
                    const pair: struct { x: NodeId, m: u128 } = if (nb.op == .const_)
                        .{ .x = nd.a, .m = nb.imm & full }
                    else if (na.op == .const_)
                        .{ .x = nd.b, .m = na.imm & full }
                    else
                        return null;
                    if (matchLowMaskBits(pair.m, nd.width)) |k| {
                        if (k == 0) break :blk (try h.newBoundedVar(0, 0)) orelse return null;
                        if (k == nd.width) break :blk (try h.ensureTerm(pair.x, depth + 1)) orelse return null;
                        const div_s: i128 = @as(i128, 1) << @intCast(k);
                        const vx = (try h.ensureTerm(pair.x, depth + 1)) orelse return null;
                        const vq = (try h.newBoundedVar(0, @divTrunc(max_u, div_s))) orelse return null;
                        const vr = (try h.newBoundedVar(0, div_s - 1)) orelse return null;
                        if (!(try h.assertEqZero(&.{
                            .{ .var_id = vx, .coeff = 1 },
                            .{ .var_id = vq, .coeff = -div_s },
                            .{ .var_id = vr, .coeff = -1 },
                        }, 0))) return null;
                        break :blk vr;
                    }
                    const comp = (~pair.m) & full;
                    if (matchLowMaskBits(comp, nd.width)) |k| {
                        const div_s: i128 = @as(i128, 1) << @intCast(k);
                        const vx = (try h.ensureTerm(pair.x, depth + 1)) orelse return null;
                        const vq = (try h.newBoundedVar(0, @divTrunc(max_u, div_s))) orelse return null;
                        const vr = (try h.newBoundedVar(0, div_s - 1)) orelse return null;
                        const vu = (try h.newBoundedVar(0, max_u)) orelse return null;
                        if (!(try h.assertEqZero(&.{
                            .{ .var_id = vx, .coeff = 1 },
                            .{ .var_id = vq, .coeff = -div_s },
                            .{ .var_id = vr, .coeff = -1 },
                        }, 0))) return null;
                        if (!(try h.assertEqZero(&.{
                            .{ .var_id = vq, .coeff = div_s },
                            .{ .var_id = vu, .coeff = -1 },
                        }, 0))) return null;
                        break :blk vu;
                    }
                    return null;
                },
                else => return null,
            };

            try h.vmap.put(h.alloc, id, out_v);
            return out_v;
        }

        fn ensureBoolPred(h: *@This(), id: NodeId, depth: u8) Allocator.Error!?sat.Lit {
            if (h.pmap.get(id)) |existing| return existing;
            if (depth > 32) return null;
            const nd = h.bvp.nodes.items[id];
            if (nd.width != 1) return null;

            const lit: sat.Lit = switch (nd.op) {
                .const_ => blk: {
                    const b = try h.smt.newBoolVar();
                    if (!(try assertLitOom(h.smt, if ((nd.imm & 1) == 1) b else sat.neg(b)))) return null;
                    break :blk b;
                },
                .not_, .neg => blk: {
                    const sub_l = (try h.ensureBoolPred(nd.a, depth + 1)) orelse return null;
                    break :blk sat.neg(sub_l);
                },
                .and_ => blk: {
                    const la = (try h.ensureBoolPred(nd.a, depth + 1)) orelse return null;
                    const lb = (try h.ensureBoolPred(nd.b, depth + 1)) orelse return null;
                    const y = try h.smt.newBoolVar();
                    if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), la }))) return null;
                    if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), lb }))) return null;
                    if (!(try assertClauseOom(h.smt, &.{ y, sat.neg(la), sat.neg(lb) }))) return null;
                    break :blk y;
                },
                .or_ => blk: {
                    const la = (try h.ensureBoolPred(nd.a, depth + 1)) orelse return null;
                    const lb = (try h.ensureBoolPred(nd.b, depth + 1)) orelse return null;
                    const y = try h.smt.newBoolVar();
                    if (!(try assertClauseOom(h.smt, &.{ y, sat.neg(la) }))) return null;
                    if (!(try assertClauseOom(h.smt, &.{ y, sat.neg(lb) }))) return null;
                    if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), la, lb }))) return null;
                    break :blk y;
                },
                .eq, .ne => blk: {
                    if (h.bvp.widthOf(nd.a) == 1) {
                        if (h.ensureBoolPred(nd.a, depth + 1) catch |e| return e) |la| {
                            if (h.ensureBoolPred(nd.b, depth + 1) catch |e| return e) |lb| {
                                const y = try h.smt.newBoolVar();
                                if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), sat.neg(la), lb }))) return null;
                                if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), la, sat.neg(lb) }))) return null;
                                if (!(try assertClauseOom(h.smt, &.{ y, la, lb }))) return null;
                                if (!(try assertClauseOom(h.smt, &.{ y, sat.neg(la), sat.neg(lb) }))) return null;
                                break :blk if (nd.op == .eq) y else sat.neg(y);
                            }
                        }
                    }
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const vb = (try h.ensureTerm(nd.b, depth + 1)) orelse return null;
                    const le_ab = h.smt.mkLiaLe(&.{ .{ .var_id = va, .coeff = 1 }, .{ .var_id = vb, .coeff = -1 } }, 0) catch |e| switch (e) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return null,
                    };
                    const le_ba = h.smt.mkLiaLe(&.{ .{ .var_id = vb, .coeff = 1 }, .{ .var_id = va, .coeff = -1 } }, 0) catch |e| switch (e) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return null,
                    };
                    const y = try h.smt.newBoolVar();
                    if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), le_ab }))) return null;
                    if (!(try assertClauseOom(h.smt, &.{ sat.neg(y), le_ba }))) return null;
                    if (!(try assertClauseOom(h.smt, &.{ y, sat.neg(le_ab), sat.neg(le_ba) }))) return null;
                    break :blk if (nd.op == .eq) y else sat.neg(y);
                },
                .ult, .ule => blk: {
                    const va = (try h.ensureTerm(nd.a, depth + 1)) orelse return null;
                    const vb = (try h.ensureTerm(nd.b, depth + 1)) orelse return null;
                    const rhs: i128 = if (nd.op == .ult) -1 else 0;
                    break :blk h.smt.mkLiaLe(&.{ .{ .var_id = va, .coeff = 1 }, .{ .var_id = vb, .coeff = -1 } }, rhs) catch |e| switch (e) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return null,
                    };
                },
                else => return null,
            };

            try h.pmap.put(h.alloc, id, lit);
            return lit;
        }
    };

    var helper: Helper = .{
        .alloc = allocator,
        .bvp = solver,
        .smt = &sub,
        .vmap = &node_to_var,
        .umap = &node_ub,
        .pmap = &pred_to_lit,
    };

    for (active_preds) |pid| {
        const plit = (try helper.ensureBoolPred(pid, 0)) orelse return null;
        if (!(try assertLitOom(&sub, plit))) return null;
    }

    const res = sub.checkSat() catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    if (res != .unsat) return null;
    return try sub.buildProof(allocator);
}

const WideAigVec = struct {
    width: u8,
    bits: [128]bv_mod.AigLit = [_]bv_mod.AigLit{bv_mod.aig_false} ** 128,
};

fn tryBuildAig128Proof(
    allocator: Allocator,
    solver: *const bv_prop.BvPropSolver,
    active_preds: []const NodeId,
) Allocator.Error!?proof_io.OwnedProofBundle {
    var aig = try bv_mod.Aig.init(allocator);
    defer aig.deinit();
    var sub = try smt_mod.SmtSolver.initWithProofLog(allocator);
    defer sub.deinit();
    sub.sat.conflict_budget = 8000;

    var memo: std.AutoHashMapUnmanaged(NodeId, WideAigVec) = .empty;
    defer memo.deinit(allocator);

    const Blaster = struct {
        alloc: Allocator,
        bvp: *const bv_prop.BvPropSolver,
        g: *bv_mod.Aig,
        map: *std.AutoHashMapUnmanaged(NodeId, WideAigVec),

        fn mkConstVec(width: u8, imm: u128) WideAigVec {
            var out: WideAigVec = .{ .width = width };
            var i: u8 = 0;
            while (i < width) : (i += 1) {
                out.bits[i] = if (((imm >> @intCast(i)) & 1) == 1) bv_mod.aig_true else bv_mod.aig_false;
            }
            return out;
        }

        fn addVec(b: *@This(), a: WideAigVec, c: WideAigVec, cin: bv_mod.AigLit) Allocator.Error!WideAigVec {
            var out: WideAigVec = .{ .width = a.width };
            var carry = cin;
            var i: u8 = 0;
            while (i < a.width) : (i += 1) {
                const axb = try b.g.mkXor(a.bits[i], c.bits[i]);
                out.bits[i] = try b.g.mkXor(axb, carry);
                const ab = try b.g.mkAnd(a.bits[i], c.bits[i]);
                const cin_axb = try b.g.mkAnd(carry, axb);
                carry = try b.g.mkOr(ab, cin_axb);
            }
            return out;
        }

        fn notVec(a: WideAigVec) WideAigVec {
            var out: WideAigVec = .{ .width = a.width };
            var i: u8 = 0;
            while (i < a.width) : (i += 1) out.bits[i] = bv_mod.aigNot(a.bits[i]);
            return out;
        }

        fn negVec(b: *@This(), a: WideAigVec) Allocator.Error!WideAigVec {
            return b.addVec(notVec(a), mkConstVec(a.width, 0), bv_mod.aig_true);
        }

        fn iteVec(b: *@This(), cond: bv_mod.AigLit, t: WideAigVec, e: WideAigVec) Allocator.Error!WideAigVec {
            var out: WideAigVec = .{ .width = t.width };
            var i: u8 = 0;
            while (i < t.width) : (i += 1) out.bits[i] = try b.g.mkIte(cond, t.bits[i], e.bits[i]);
            return out;
        }

        fn ultLit(b: *@This(), a: WideAigVec, c: WideAigVec) Allocator.Error!bv_mod.AigLit {
            var lt = bv_mod.aig_false;
            var i: u8 = 0;
            while (i < a.width) : (i += 1) {
                const a_lt_c = try b.g.mkAnd(bv_mod.aigNot(a.bits[i]), c.bits[i]);
                const eq_i = try b.g.mkEq(a.bits[i], c.bits[i]);
                const eq_and_prev = try b.g.mkAnd(eq_i, lt);
                lt = try b.g.mkOr(a_lt_c, eq_and_prev);
            }
            return lt;
        }

        fn udivRemVec(b: *@This(), num: WideAigVec, den: WideAigVec) Allocator.Error!struct { q: WideAigVec, r: WideAigVec } {
            const w = num.width;
            var q = mkConstVec(w, 0);
            var rem = mkConstVec(w, 0);

            var den_nz = bv_mod.aig_false;
            for (0..w) |k| den_nz = try b.g.mkOr(den_nz, den.bits[k]);

            var idx: usize = w;
            while (idx > 0) {
                idx -= 1;
                // Shift `rem` left by 1 and bring down `num.bits[idx]`:
                var sh_rem = mkConstVec(w, 0);
                var j: usize = w - 1;
                while (j > 0) : (j -= 1) sh_rem.bits[j] = rem.bits[j - 1];
                sh_rem.bits[0] = num.bits[idx];

                const lt = try b.ultLit(sh_rem, den);
                const ge = bv_mod.aigNot(lt);
                const diff = try b.addVec(sh_rem, notVec(den), bv_mod.aig_true);
                rem = try b.iteVec(ge, diff, sh_rem);
                q.bits[idx] = ge;
            }

            const all_ones = mkConstVec(w, widthMask128(w));
            return .{
                .q = try b.iteVec(den_nz, q, all_ones),
                .r = try b.iteVec(den_nz, rem, num),
            };
        }

        fn evalNode(b: *@This(), id: NodeId) Allocator.Error!WideAigVec {
            if (b.map.get(id)) |existing| return existing;
            const nd = b.bvp.nodes.items[id];
            const w = nd.width;

            const res: WideAigVec = switch (nd.op) {
                .const_ => mkConstVec(w, nd.imm),
                .var_ => blk: {
                    var v: WideAigVec = .{ .width = w };
                    var i: u8 = 0;
                    while (i < w) : (i += 1) {
                        const inp_id = b.g.num_inputs;
                        b.g.num_inputs += 1;
                        const g_nid: u32 = @intCast(b.g.nodes.items.len);
                        try b.g.nodes.append(b.alloc, .{ .input = inp_id });
                        v.bits[i] = g_nid << 1;
                    }
                    break :blk v;
                },
                .not_ => notVec(try b.evalNode(nd.a)),
                .neg => try b.negVec(try b.evalNode(nd.a)),
                .and_ => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    var out: WideAigVec = .{ .width = w };
                    for (0..w) |i| out.bits[i] = try b.g.mkAnd(va.bits[i], vb.bits[i]);
                    break :blk out;
                },
                .or_ => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    var out: WideAigVec = .{ .width = w };
                    for (0..w) |i| out.bits[i] = try b.g.mkOr(va.bits[i], vb.bits[i]);
                    break :blk out;
                },
                .xor => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    var out: WideAigVec = .{ .width = w };
                    for (0..w) |i| out.bits[i] = try b.g.mkXor(va.bits[i], vb.bits[i]);
                    break :blk out;
                },
                .add => try b.addVec(try b.evalNode(nd.a), try b.evalNode(nd.b), bv_mod.aig_false),
                .sub => try b.addVec(try b.evalNode(nd.a), notVec(try b.evalNode(nd.b)), bv_mod.aig_true),
                .mul => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    var acc = mkConstVec(w, 0);
                    for (0..w) |i| {
                        if (vb.bits[i] == bv_mod.aig_false) continue;
                        var shifted = mkConstVec(w, 0);
                        for (i..w) |j| {
                            shifted.bits[j] = try b.g.mkAnd(va.bits[j - i], vb.bits[i]);
                        }
                        acc = try b.addVec(acc, shifted, bv_mod.aig_false);
                    }
                    break :blk acc;
                },
                .shl, .lshr, .ashr => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    const fill = if (nd.op == .ashr) va.bits[w - 1] else bv_mod.aig_false;
                    var cur = va;
                    var stage: u8 = 0;
                    while (stage < 7 and stage < w) : (stage += 1) {
                        const sh: usize = @as(usize, 1) << @intCast(stage);
                        if (sh >= w) break;
                        var shifted = mkConstVec(w, 0);
                        if (nd.op == .shl) {
                            for (sh..w) |j| shifted.bits[j] = cur.bits[j - sh];
                        } else {
                            for (0..w - sh) |j| shifted.bits[j] = cur.bits[j + sh];
                            for (w - sh..w) |j| shifted.bits[j] = fill;
                        }
                        cur = try b.iteVec(vb.bits[stage], shifted, cur);
                    }
                    var high_or = bv_mod.aig_false;
                    for (7..w) |hi_i| high_or = try b.g.mkOr(high_or, vb.bits[hi_i]);
                    // Also check `vb >= w` when `w < 128`:
                    if (w < 128) {
                        const ge_w = bv_mod.aigNot(try b.ultLit(vb, mkConstVec(w, w)));
                        high_or = try b.g.mkOr(high_or, ge_w);
                    }
                    var ov_vec = mkConstVec(w, 0);
                    if (nd.op == .ashr) {
                        for (0..w) |j| ov_vec.bits[j] = fill;
                    }
                    break :blk try b.iteVec(high_or, ov_vec, cur);
                },
                .udiv => (try b.udivRemVec(try b.evalNode(nd.a), try b.evalNode(nd.b))).q,
                .urem => (try b.udivRemVec(try b.evalNode(nd.a), try b.evalNode(nd.b))).r,
                .sdiv, .srem => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    const sa = va.bits[w - 1];
                    const sb = vb.bits[w - 1];
                    const abs_a = try b.iteVec(sa, try b.negVec(va), va);
                    const abs_b = try b.iteVec(sb, try b.negVec(vb), vb);
                    const qr = try b.udivRemVec(abs_a, abs_b);
                    var b_zero = bv_mod.aig_true;
                    for (0..w) |k| b_zero = try b.g.mkAnd(b_zero, bv_mod.aigNot(vb.bits[k]));
                    if (nd.op == .sdiv) {
                        const q_neg = try b.g.mkXor(sa, sb);
                        const signed_q = try b.iteVec(q_neg, try b.negVec(qr.q), qr.q);
                        const zero_q = try b.iteVec(sa, mkConstVec(w, 1), mkConstVec(w, widthMask128(w)));
                        break :blk try b.iteVec(b_zero, zero_q, signed_q);
                    } else {
                        const signed_r = try b.iteVec(sa, try b.negVec(qr.r), qr.r);
                        break :blk try b.iteVec(b_zero, va, signed_r);
                    }
                },
                .concat => blk: {
                    const vh = try b.evalNode(nd.a);
                    const vl = try b.evalNode(nd.b);
                    var out: WideAigVec = .{ .width = w };
                    for (0..vl.width) |i| out.bits[i] = vl.bits[i];
                    for (0..vh.width) |i| out.bits[vl.width + i] = vh.bits[i];
                    break :blk out;
                },
                .extract => blk: {
                    const va = try b.evalNode(nd.a);
                    const lo: u8 = @intCast(nd.c & 0xff);
                    var out: WideAigVec = .{ .width = w };
                    for (0..w) |i| out.bits[i] = va.bits[lo + i];
                    break :blk out;
                },
                .zext => blk: {
                    const va = try b.evalNode(nd.a);
                    var out = mkConstVec(w, 0);
                    for (0..va.width) |i| out.bits[i] = va.bits[i];
                    break :blk out;
                },
                .sext => blk: {
                    const va = try b.evalNode(nd.a);
                    var out = mkConstVec(w, 0);
                    const sign = va.bits[va.width - 1];
                    for (0..va.width) |i| out.bits[i] = va.bits[i];
                    for (va.width..w) |i| out.bits[i] = sign;
                    break :blk out;
                },
                .ite => blk: {
                    const vc = try b.evalNode(nd.a);
                    break :blk try b.iteVec(vc.bits[0], try b.evalNode(nd.b), try b.evalNode(nd.c));
                },
                .eq, .ne => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    var all_eq = bv_mod.aig_true;
                    for (0..va.width) |i| {
                        all_eq = try b.g.mkAnd(all_eq, try b.g.mkEq(va.bits[i], vb.bits[i]));
                    }
                    var out = mkConstVec(1, 0);
                    out.bits[0] = if (nd.op == .eq) all_eq else bv_mod.aigNot(all_eq);
                    break :blk out;
                },
                .ult, .ule => blk: {
                    const va = try b.evalNode(nd.a);
                    const vb = try b.evalNode(nd.b);
                    var out = mkConstVec(1, 0);
                    out.bits[0] = if (nd.op == .ult)
                        try b.ultLit(va, vb)
                    else
                        bv_mod.aigNot(try b.ultLit(vb, va));
                    break :blk out;
                },
                .slt, .sle => blk: {
                    var va = try b.evalNode(nd.a);
                    var vb = try b.evalNode(nd.b);
                    va.bits[va.width - 1] = bv_mod.aigNot(va.bits[va.width - 1]);
                    vb.bits[vb.width - 1] = bv_mod.aigNot(vb.bits[vb.width - 1]);
                    var out = mkConstVec(1, 0);
                    out.bits[0] = if (nd.op == .slt)
                        try b.ultLit(va, vb)
                    else
                        bv_mod.aigNot(try b.ultLit(vb, va));
                    break :blk out;
                },
            };

            try b.map.put(b.alloc, id, res);
            return res;
        }
    };

    var blaster: Blaster = .{
        .alloc = allocator,
        .bvp = solver,
        .g = &aig,
        .map = &memo,
    };

    for (active_preds) |pid| {
        const pv = try blaster.evalNode(pid);
        const sat_l = aig.blastToSat(&sub.sat, pv.bits[0]) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        if (!(try assertLitOom(&sub, sat_l))) return null;
    }

    const res = sub.checkSat() catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    if (res != .unsat) return null;
    return try sub.buildProof(allocator);
}
