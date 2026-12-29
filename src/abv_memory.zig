//! Symbolic Bit-Vector Memory-Region & Pointer-Alias Solver (`QF_ABV`, `v1.5.0`).
//!
//! Eliminates quadratic $O(N^2)$ McCarthy Read-Over-Write (`select`/`store`) lemma blowup on
//! 64+ buffer GPU shared-memory (`SMEM`), Tensor Memory (`TMEM`), TMA 2D/3D swizzled tiles, and
//! CUDA Graph arena schedules by combining:
//! 1. Exact $\mathbb{Z}/2^w\mathbb{Z}$ modular affine decomposition (`AffinePoly16`) over both
//!    `BvBuilder` (`SymEntry` provenance DAG) and `BvPropSolver` (`1..128`-bit word DAG),
//! 2. 2-adic `ModResidue` (`addr & mask == rem`) power-of-two stride, bank, and page separation,
//! 3. Tightened `[umin, umax]` / `[smin, smax]` + known-bits interval difference bounds on
//!    symbolic sub-tile indices (`base + tile_off + lane * 4` with `lane < 32`), and
//! 4. $O(N \log N)$ affine-signature bucketed sweep-line verification across $N$ (`64..1024`) slices.

const std = @import("std");
const Allocator = std.mem.Allocator;
const bv_mod = @import("bv.zig");
const bv_prop = @import("bv_prop.zig");
const word_bv_opt = @import("word_bv_opt.zig");

pub const BvVal = bv_mod.BvVal;
pub const BvBuilder = bv_mod.BvBuilder;
pub const BvPropSolver = bv_prop.BvPropSolver;
pub const BvNodeId = bv_prop.NodeId;
pub const BvAbsVal = bv_prop.BvAbsVal;
pub const ModResidue = word_bv_opt.ModResidue;
pub const AffinePoly16 = word_bv_opt.AffinePoly16;

fn polyAddScaled(dst: *AffinePoly16, src: *const AffinePoly16, scale_in: u128) bool {
    const mw = bv_prop.widthMask128(dst.width);
    const sc = scale_in & mw;
    if (sc == 0) return !dst.overflowed_cap;
    dst.addConst((src.const_term & mw) *% sc);
    for (src.terms[0..src.len]) |t| {
        dst.addTerm(t.node, (t.coeff & mw) *% sc);
        if (dst.overflowed_cap) return false;
    }
    return !dst.overflowed_cap;
}

fn polySub(b: *const AffinePoly16, a: *const AffinePoly16) ?AffinePoly16 {
    if (a.width != b.width or a.overflowed_cap or b.overflowed_cap) return null;
    const mw = bv_prop.widthMask128(a.width);
    var out = b.*;
    if (!polyAddScaled(&out, a, (0 -% @as(u128, 1)) & mw)) return null;
    return out;
}

/// Symbolic slice `[addr, addr + byte_len)` in a `width`-bit (`1..128`) address space.
pub const MemRegion = struct {
    id: u32 = 0,
    width: u8,
    byte_len: u128,
    poly: AffinePoly16,
    abs_base: BvAbsVal,
    res_base: ModResidue,
    /// Optional raw `BvVal` (when `width <= 64` and sourced from `BvBuilder`) for exact bit-complement checks.
    raw_bv: ?BvVal = null,

    pub fn maskW(self: *const MemRegion) u128 {
        return bv_prop.widthMask128(self.width);
    }

    /// Infers additional 2-adic known low bits from `poly = c_0 + sum c_i * v_i`:
    /// if `2^k | c_i` for every linear term `i`, then `addr ≡ c_0 (mod 2^k)`!
    pub fn effectiveResidue(self: *const MemRegion) ModResidue {
        var r = self.res_base;
        const mw = self.maskW();
        const kb_mask = (self.abs_base.known_zero | self.abs_base.known_one) & mw;
        const low_kb_bits: u8 = if (kb_mask == mw and self.width == 128) 128 else @intCast(@ctz(~kb_mask));
        if (low_kb_bits > 0 and low_kb_bits < 128) {
            const p2: u128 = @as(u128, 1) << @intCast(low_kb_bits);
            r = ModResidue.meet(r, ModResidue.fromStride(self.width, p2, self.abs_base.known_one & (p2 - 1)));
        }
        if (self.poly.overflowed_cap) return r;
        if (self.poly.len == 0) {
            return ModResidue.meet(r, ModResidue.constant(self.width, self.poly.const_term & mw));
        }
        var min_tz: u8 = self.width;
        for (self.poly.terms[0..self.poly.len]) |t| {
            const c = t.coeff & mw;
            if (c == 0) continue;
            const tz: u8 = @intCast(@ctz(c));
            if (tz < min_tz) min_tz = tz;
        }
        if (min_tz > 0 and min_tz < 128) {
            const p2: u128 = @as(u128, 1) << @intCast(min_tz);
            r = ModResidue.meet(r, ModResidue.fromStride(self.width, p2, self.poly.const_term & (p2 - 1)));
        }
        return r;
    }
};

pub const OverlapPair = struct {
    region_a_idx: usize,
    region_b_idx: usize,
};

/// Extracts an exact $\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` from `BvBuilder`'s `SymEntry` provenance DAG!
/// Handles multi-term address trees like `(base + (row << 7)) + (col << 2) + 64` where single-base
/// `BvVal.affine_base_id` would otherwise be `0`!
pub fn extractBvValPoly(bvb: *const BvBuilder, val: BvVal, depth: u8) AffinePoly16 {
    const w = val.width;
    const mw = bv_prop.widthMask128(w);
    if (val.isConst()) |c| {
        var out = AffinePoly16.init(w);
        out.addConst(@as(u128, c) & mw);
        return out;
    }
    if (depth < 12 and val.sym_id != 0) {
        if (bvb.getSym(val.sym_id)) |entry| {
            switch (entry.op) {
                .add => {
                    if (bvb.getSym(entry.lhs)) |el| {
                        if (bvb.getSym(entry.rhs)) |er| {
                            var pl = extractBvValPoly(bvb, el.val, depth + 1);
                            const pr = extractBvValPoly(bvb, er.val, depth + 1);
                            if (!pr.overflowed_cap and polyAddScaled(&pl, &pr, 1)) return pl;
                        }
                    }
                },
                .sub => {
                    if (bvb.getSym(entry.lhs)) |el| {
                        if (bvb.getSym(entry.rhs)) |er| {
                            const pl = extractBvValPoly(bvb, el.val, depth + 1);
                            const pr = extractBvValPoly(bvb, er.val, depth + 1);
                            if (polySub(&pl, &pr)) |diff| return diff;
                        }
                    }
                },
                .neg => {
                    if (bvb.getSym(entry.lhs)) |el| {
                        const pl = extractBvValPoly(bvb, el.val, depth + 1);
                        var z = AffinePoly16.init(w);
                        if (!pl.overflowed_cap and polyAddScaled(&z, &pl, (0 -% @as(u128, 1)) & mw)) return z;
                    }
                },
                else => {},
            }
        }
    }
    if (val.affine_base_id != 0) {
        var out = AffinePoly16.init(w);
        out.addConst(@as(u128, val.affine_offset) & mw);
        out.addTerm(val.affine_base_id | 0x4000_0000, 1);
        return out;
    }
    var low_zeros: u8 = 0;
    while (low_zeros < w and val.bits[low_zeros] == bv_mod.aig_false) : (low_zeros += 1) {}
    if (low_zeros > 0 and low_zeros < w and val.sym_id != 0) {
        var out = AffinePoly16.init(w);
        out.addTerm(val.sym_id, (@as(u128, 1) << @intCast(low_zeros)) & mw);
        return out;
    }
    if (val.sym_id != 0) {
        var out = AffinePoly16.init(w);
        out.addTerm(val.sym_id, 1);
        return out;
    }
    var h: u32 = 2166136261;
    for (0..w) |i| {
        h = (h ^ val.bits[i]) *% 16777619;
    }
    var out = AffinePoly16.init(w);
    out.addTerm(h | 0x8000_0000, 1);
    return out;
}

/// Builds a `MemRegion` from a `BvBuilder` `BvVal` (`1..64` bits).
pub fn regionFromBvVal(bvb: *const BvBuilder, val: BvVal, byte_len: u128) MemRegion {
    const w = val.width;
    const mw = bv_prop.widthMask128(w);
    var kz: u128 = 0;
    var ko: u128 = 0;
    for (0..w) |i| {
        const bit_mask = @as(u128, 1) << @intCast(i);
        if (val.bits[i] == bv_mod.aig_false) {
            kz |= bit_mask;
        } else if (val.bits[i] == bv_mod.aig_true) {
            ko |= bit_mask;
        }
    }
    var abs = BvAbsVal.top(w);
    abs.known_zero = kz;
    abs.known_one = ko;
    abs.umin = ko;
    abs.umax = mw & ~kz;
    abs = abs.normalize();

    const poly = extractBvValPoly(bvb, val, 0);
    return .{
        .width = w,
        .byte_len = byte_len,
        .poly = poly,
        .abs_base = abs,
        .res_base = ModResidue.top(w),
        .raw_bv = val,
    };
}

/// Builds a `MemRegion` from a `BvPropSolver` `BvNodeId` (`1..128` bits).
pub fn regionFromBvProp(solver: *const BvPropSolver, node_id: BvNodeId, byte_len: u128) MemRegion {
    const w = solver.nodes.items[node_id].width;
    const poly = AffinePoly16.extract(solver, node_id) orelse blk: {
        var fallback = AffinePoly16.init(w);
        fallback.addTerm(node_id, 1);
        break :blk fallback;
    };
    const abs = solver.getAbsVal(node_id);
    const res = if (node_id < solver.residues.items.len) solver.residues.items[node_id] else ModResidue.top(w);
    return .{
        .width = w,
        .byte_len = byte_len,
        .poly = poly,
        .abs_base = abs,
        .res_base = res,
        .raw_bv = null,
    };
}

/// Evaluates a tight non-wrapping modular interval `[min_mod, max_mod]` in `[0, 2^w - 1]` for
/// `diff_poly = c_0 + sum c_i * v_i (mod 2^w)` using variable bounds from `solver_opt`.
fn evalModularDiffRange(
    diff_poly: *const AffinePoly16,
    solver_opt: ?*const BvPropSolver,
) ?struct { lo: u128, hi: u128 } {
    if (diff_poly.overflowed_cap) return null;
    const w = diff_poly.width;
    const mw = bv_prop.widthMask128(w);
    if (diff_poly.len == 0) {
        const c = diff_poly.const_term & mw;
        return .{ .lo = c, .hi = c };
    }
    const solver = solver_opt orelse return null;
    const half_bit: u128 = @as(u128, 1) << @intCast(w - 1);

    var pos_min: u128 = 0;
    var pos_max: u128 = 0;
    var neg_min: u128 = 0;
    var neg_max: u128 = 0;

    for (diff_poly.terms[0..diff_poly.len]) |t| {
        const vid = t.node;
        if (vid >= solver.nodes.items.len) return null;
        const dom = solver.getAbsVal(vid);
        if (dom.empty) return .{ .lo = 1, .hi = 0 };

        const raw_c = t.coeff & mw;
        if ((raw_c & half_bit) == 0) {
            const p_lo = std.math.mul(u128, raw_c, dom.umin) catch return null;
            const p_hi = std.math.mul(u128, raw_c, dom.umax) catch return null;
            pos_min = std.math.add(u128, pos_min, p_lo) catch return null;
            pos_max = std.math.add(u128, pos_max, p_hi) catch return null;
        } else {
            const mag_c = ((~raw_c) +% 1) & mw;
            const n_lo = std.math.mul(u128, mag_c, dom.umin) catch return null;
            const n_hi = std.math.mul(u128, mag_c, dom.umax) catch return null;
            neg_min = std.math.add(u128, neg_min, n_lo) catch return null;
            neg_max = std.math.add(u128, neg_max, n_hi) catch return null;
        }
    }

    const c0 = diff_poly.const_term & mw;
    const min_plus = std.math.add(u128, c0, pos_min) catch return null;
    const max_plus = std.math.add(u128, c0, pos_max) catch return null;

    if (min_plus >= neg_max) {
        if (max_plus < neg_min) return null;
        const lo = min_plus - neg_max;
        const hi = max_plus - neg_min;
        if (hi <= mw) return .{ .lo = lo, .hi = hi };
        return null;
    } else {
        if (max_plus >= neg_min) return null;
        const abs_max_neg = neg_max - min_plus;
        const abs_min_neg = neg_min - max_plus;
        if (abs_max_neg > mw) return null;
        const lo = (mw - abs_max_neg) + 1;
        const hi = (mw - abs_min_neg) + 1;
        return .{ .lo = lo, .hi = hi };
    }
}

/// Sound 5-layer word-level non-overlap proof for two symbolic bit-vector memory regions
/// `reg_a = [addr_a, addr_a + len_a)` and `reg_b = [addr_b, addr_b + len_b)` in $\mathbb{Z}/2^w\mathbb{Z}$!
pub fn areRegionsDisjoint(
    solver_opt: ?*const BvPropSolver,
    reg_a: *const MemRegion,
    reg_b: *const MemRegion,
) bool {
    if (reg_a.width != reg_b.width) return false;
    const la = reg_a.byte_len;
    const lb = reg_b.byte_len;
    if (la == 0 or lb == 0) return true;
    if (reg_a.abs_base.empty or reg_b.abs_base.empty) return true;

    const w = reg_a.width;
    const mw = bv_prop.widthMask128(w);
    if (la - 1 > mw or lb - 1 > mw) return false;
    if ((la - 1) > mw - (lb - 1)) return false;
    const max_safe_delta = mw - (lb - 1);

    // Layer 0: Exact AIG complementary bit check for scalar accesses:
    if (la == 1 and lb == 1) {
        if (reg_a.raw_bv) |ba| {
            if (reg_b.raw_bv) |bb| {
                for (0..w) |k| {
                    if (ba.bits[k] == bv_mod.aigNot(bb.bits[k])) return true;
                }
            }
        }
    }

    // Layer 1: Exact $\mathbb{Z}/2^w\mathbb{Z}$ modular affine difference `diff = addr_b - addr_a (mod 2^w)`:
    if (polySub(&reg_b.poly, &reg_a.poly)) |diff| {
        if (evalModularDiffRange(&diff, solver_opt)) |dr| {
            if (dr.lo > dr.hi) return true;
            if (dr.lo >= la and dr.hi <= max_safe_delta) return true;
        }
        // Layer 1b: 2-adic GCD congruence on `diff` (`base` cancels, leaving e.g. `16*idx + (16*k - 8)`!):
        var min_tz: u8 = if (w >= 127) 127 else w;
        for (diff.terms[0..diff.len]) |t| {
            const c = t.coeff & mw;
            if (c != 0) {
                const tz: u8 = @intCast(@ctz(c));
                if (tz < min_tz) min_tz = tz;
            }
        }
        if (min_tz >= 1 and min_tz < 127) {
            const mod_g: u128 = (@as(u128, 1) << @intCast(min_tz));
            if ((la - 1) <= mod_g - 1 and (lb - 1) <= (mod_g - 1) - (la - 1)) {
                const rem_d = diff.const_term & (mod_g - 1);
                if (rem_d >= la and rem_d <= mod_g - lb) return true;
            }
        }
    }

    // Layer 2: Known-bits high-page separation + CRT `ModResidue` (`2^k` and `384B` TMA strides!):
    const kb_a = (reg_a.abs_base.known_zero | reg_a.abs_base.known_one) & mw;
    const kb_b = (reg_b.abs_base.known_zero | reg_b.abs_base.known_one) & mw;
    const common_kb = kb_a & kb_b;
    if (common_kb != 0) {
        const diff_kb = (reg_a.abs_base.known_one ^ reg_b.abs_base.known_one) & common_kb;
        if (la == 1 and lb == 1 and diff_kb != 0) return true;
        if (diff_kb != 0) {
            const top_diff_bit: u8 = @intCast(127 - @clz(diff_kb));
            if (top_diff_bit > 0 and top_diff_bit < w) {
                const page_m1: u128 = (@as(u128, 1) << @intCast(top_diff_bit)) - 1;
                const max_low_a = page_m1 & ~reg_a.abs_base.known_zero;
                const max_low_b = page_m1 & ~reg_b.abs_base.known_zero;
                if (la - 1 <= page_m1 - max_low_a and lb - 1 <= page_m1 - max_low_b) {
                    return true;
                }
            }
        }
    }

    const ra = reg_a.effectiveResidue();
    const rb = reg_b.effectiveResidue();
    if (ra.empty or rb.empty) return true;
    if (ra.modulus > 1 and rb.modulus > 1) {
        const g = std.math.gcd(ra.modulus, rb.modulus);
        if (g > 1) {
            const g_is_pow2 = (g & (g - 1)) == 0;
            const non_wrapping = (reg_a.abs_base.umax <= mw - (la - 1)) and (reg_b.abs_base.umax <= mw - (lb - 1));
            if (g_is_pow2 or non_wrapping) {
                if ((la - 1) <= g - 1 and (lb - 1) <= (g - 1) - (la - 1)) {
                    const ra_g = ra.rem % g;
                    const rb_g = rb.rem % g;
                    const rem_delta = if (rb_g >= ra_g) (rb_g - ra_g) else (g - (ra_g - rb_g));
                    if (rem_delta >= la and rem_delta <= g - lb) return true;
                }
            }
        }
    }

    // Layer 3: Non-wrapping unsigned interval disjointness `[umin, umax + len - 1]`:
    if (reg_a.abs_base.umax <= mw - (la - 1) and reg_b.abs_base.umax <= mw - (lb - 1)) {
        const end_a = reg_a.abs_base.umax + (la - 1);
        const end_b = reg_b.abs_base.umax + (lb - 1);
        if (end_a < reg_b.abs_base.umin or end_b < reg_a.abs_base.umin) return true;
    }

    // Layer 4: Non-wrapping signed two's-complement interval disjointness `[smin, smax + len - 1]`:
    const smax_cap = bv_prop.signMax128(w);
    if (la - 1 <= @as(u128, @intCast(smax_cap)) and lb - 1 <= @as(u128, @intCast(smax_cap))) {
        const la_m1_i: i128 = @intCast(la - 1);
        const lb_m1_i: i128 = @intCast(lb - 1);
        if (reg_a.abs_base.smax <= smax_cap - la_m1_i and reg_b.abs_base.smax <= smax_cap - lb_m1_i) {
            const send_a = reg_a.abs_base.smax + la_m1_i;
            const send_b = reg_b.abs_base.smax + lb_m1_i;
            if (send_a < reg_b.abs_base.smin or send_b < reg_b.abs_base.smin) return true;
        }
    }

    return false;
}

/// Checks whether two scalar addresses (`len == 1`) are algebraically identical over $\mathbb{Z}/2^w\mathbb{Z}$!
pub fn areScalarAddressesIdentical(reg_a: *const MemRegion, reg_b: *const MemRegion) bool {
    if (reg_a.width != reg_b.width) return false;
    if (reg_a.raw_bv) |ba| {
        if (reg_b.raw_bv) |bb| {
            if (BvVal.eqlBits(ba, bb)) return true;
        }
    }
    if (polySub(&reg_b.poly, &reg_a.poly)) |diff| {
        const mw = bv_prop.widthMask128(reg_a.width);
        if (diff.len == 0 and (diff.const_term & mw) == 0) return true;
    }
    return false;
}

/// High-speed $O(N \log N)$ multi-buffer symbolic memory layout verifier for 64–1024 GPU SMEM / TMEM /
/// CUDA-Graph slices (`[base_i, base_i + len_i)`).
pub const AbvMemoryArena = struct {
    allocator: Allocator,
    regions: std.ArrayList(MemRegion) = .empty,

    pub fn init(allocator: Allocator) AbvMemoryArena {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *AbvMemoryArena) void {
        self.regions.deinit(self.allocator);
    }

    pub fn clear(self: *AbvMemoryArena) void {
        self.regions.clearRetainingCapacity();
    }

    pub fn addRegion(self: *AbvMemoryArena, reg: MemRegion) Allocator.Error!u32 {
        const id: u32 = @intCast(self.regions.items.len);
        var copy = reg;
        copy.id = id;
        try self.regions.append(self.allocator, copy);
        return id;
    }

    const BucketEntry = struct {
        sig: u64,
        reg_idx: usize,
        const_off: u128,
        byte_len: u128,
    };

    fn linearTermsSignature(p: *const AffinePoly16) u64 {
        const mw = bv_prop.widthMask128(p.width);
        var h: u64 = @as(u64, p.width) *% 0x9E37_79B9_7F4A_7C15;
        if (p.overflowed_cap) return h ^ 0xDEAD_BEEF_CAFE_BABE;
        for (p.terms[0..p.len]) |t| {
            const c = t.coeff & mw;
            const cl: u64 = @truncate(c);
            const ch: u64 = @truncate(c >> 64);
            h ^= (@as(u64, t.node) *% 0xBF58_476D_1CE4_E5B9) ^ (cl *% 0x94D0_49BB_1331_11EB) ^ ch;
            h = (h << 13) | (h >> 51);
        }
        return h;
    }

    fn sameLinearTerms(a: *const AffinePoly16, b: *const AffinePoly16) bool {
        if (a.overflowed_cap or b.overflowed_cap) return false;
        if (a.width != b.width or a.len != b.len) return false;
        const mw = bv_prop.widthMask128(a.width);
        for (0..a.len) |i| {
            if (a.terms[i].node != b.terms[i].node) return false;
            if ((a.terms[i].coeff & mw) != (b.terms[i].coeff & mw)) return false;
        }
        return true;
    }

    /// Checks whether ALL $\binom{N}{2}$ region pairs in `self.regions` are pairwise byte-disjoint
    /// in $O(N \log N)$ per shared-base arena!
    pub fn findPotentialOverlap(
        self: *const AbvMemoryArena,
        solver_opt: ?*const BvPropSolver,
    ) Allocator.Error!?OverlapPair {
        const n = self.regions.items.len;
        if (n <= 1) return null;

        const entries = try self.allocator.alloc(BucketEntry, n);
        defer self.allocator.free(entries);
        for (self.regions.items, 0..) |*r, idx| {
            const mw = r.maskW();
            entries[idx] = .{
                .sig = linearTermsSignature(&r.poly),
                .reg_idx = idx,
                .const_off = r.poly.const_term & mw,
                .byte_len = r.byte_len,
            };
        }

        std.mem.sort(BucketEntry, entries, {}, struct {
            fn lessThan(_: void, a: BucketEntry, b: BucketEntry) bool {
                if (a.sig != b.sig) return a.sig < b.sig;
                if (a.const_off != b.const_off) return a.const_off < b.const_off;
                return a.reg_idx < b.reg_idx;
            }
        }.lessThan);

        var run_starts: std.ArrayList(usize) = .empty;
        defer run_starts.deinit(self.allocator);
        var run_ends: std.ArrayList(usize) = .empty;
        defer run_ends.deinit(self.allocator);

        var i: usize = 0;
        while (i < n) {
            var j = i + 1;
            if (!self.regions.items[entries[i].reg_idx].poly.overflowed_cap) {
                while (j < n and entries[j].sig == entries[i].sig and
                    sameLinearTerms(&self.regions.items[entries[i].reg_idx].poly, &self.regions.items[entries[j].reg_idx].poly)) : (j += 1)
                {}

                const mw = self.regions.items[entries[i].reg_idx].maskW();
                for (i..j) |k| {
                    if (entries[k].byte_len == 0) continue;
                    if (k + 1 < j) {
                        const cur = entries[k];
                        const nxt = entries[k + 1];
                        if (nxt.byte_len > 0) {
                            const gap = nxt.const_off - cur.const_off;
                            if (gap < cur.byte_len) {
                                return .{ .region_a_idx = cur.reg_idx, .region_b_idx = nxt.reg_idx };
                            }
                        }
                    }
                }
                if (j - i >= 2) {
                    const first = entries[i];
                    const last = entries[j - 1];
                    if (first.byte_len > 0 and last.byte_len > 0) {
                        const span = last.const_off - first.const_off;
                        if (last.byte_len - 1 > mw - span) {
                            return .{ .region_a_idx = first.reg_idx, .region_b_idx = last.reg_idx };
                        }
                    }
                }
            }

            try run_starts.append(self.allocator, i);
            try run_ends.append(self.allocator, j);
            i = j;
        }

        const n_runs = run_starts.items.len;
        if (n_runs <= 1) return null;

        for (0..n_runs) |ra_i| {
            for ((ra_i + 1)..n_runs) |rb_i| {
                for (run_starts.items[ra_i]..run_ends.items[ra_i]) |ea| {
                    const reg_a = &self.regions.items[entries[ea].reg_idx];
                    for (run_starts.items[rb_i]..run_ends.items[rb_i]) |eb| {
                        const reg_b = &self.regions.items[entries[eb].reg_idx];
                        if (!areRegionsDisjoint(solver_opt, reg_a, reg_b)) {
                            return .{
                                .region_a_idx = entries[ea].reg_idx,
                                .region_b_idx = entries[eb].reg_idx,
                            };
                        }
                    }
                }
            }
        }
        return null;
    }
};
