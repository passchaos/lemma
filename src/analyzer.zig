const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");

const ExprArena = expr.ExprArena;
const ExprId = expr.ExprId;
const VarId = expr.VarId;
const AffineTerm = expr.AffineTerm;

pub const TriBool = enum(u8) {
    false_,
    true_,
    unknown,
};

/// Signed 128-bit closed interval `[lo, hi]` with explicit infinity sentinels
/// (`neg_inf` / `pos_inf`) and overflow-free widening transfer functions.
pub const Interval = struct {
    lo: i128,
    hi: i128,

    pub const neg_inf: i128 = std.math.minInt(i128);
    pub const pos_inf: i128 = std.math.maxInt(i128);
    pub const min_finite: i128 = neg_inf + 1;
    pub const max_finite: i128 = pos_inf - 1;

    pub const unbounded: Interval = .{ .lo = neg_inf, .hi = pos_inf };
    pub const empty: Interval = .{ .lo = 1, .hi = 0 };

    pub fn point(v: i128) Interval {
        return .{ .lo = v, .hi = v };
    }

    pub fn range(lo: i128, hi: i128) Interval {
        if (lo > hi) return empty;
        return .{ .lo = lo, .hi = hi };
    }

    pub fn isEmpty(self: Interval) bool {
        return self.lo > self.hi;
    }

    pub fn isFinite(v: i128) bool {
        return v > neg_inf and v < pos_inf;
    }

    pub fn isPoint(self: Interval) bool {
        return self.lo == self.hi and isFinite(self.lo);
    }

    pub fn contains(self: Interval, v: i128) bool {
        return !self.isEmpty() and v >= self.lo and v <= self.hi;
    }

    pub fn intersect(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        const lo = @max(a.lo, b.lo);
        const hi = @min(a.hi, b.hi);
        return if (lo > hi) empty else .{ .lo = lo, .hi = hi };
    }

    pub fn join(a: Interval, b: Interval) Interval {
        if (a.isEmpty()) return b;
        if (b.isEmpty()) return a;
        return .{ .lo = @min(a.lo, b.lo), .hi = @max(a.hi, b.hi) };
    }

    fn satNeg(v: i128) i128 {
        if (v == neg_inf) return pos_inf;
        if (v == pos_inf) return neg_inf;
        return -v;
    }

    fn satAdd(a: i128, b: i128, widen_pos: bool) i128 {
        if (a == neg_inf and b == pos_inf) return if (widen_pos) pos_inf else neg_inf;
        if (a == pos_inf and b == neg_inf) return if (widen_pos) pos_inf else neg_inf;
        if (a == neg_inf or b == neg_inf) return neg_inf;
        if (a == pos_inf or b == pos_inf) return pos_inf;
        const r = @addWithOverflow(a, b);
        if (r[1] != 0) return if (a < 0) neg_inf else pos_inf;
        return r[0];
    }

    fn satMul(a: i128, b: i128) i128 {
        if (a == 0 or b == 0) return 0;
        const is_neg = (a < 0) != (b < 0);
        if (!isFinite(a) or !isFinite(b)) return if (is_neg) neg_inf else pos_inf;
        const r = @mulWithOverflow(a, b);
        if (r[1] != 0) return if (is_neg) neg_inf else pos_inf;
        return r[0];
    }

    fn satFloorDiv(a: i128, b: i128) i128 {
        std.debug.assert(b != 0 and isFinite(b));
        if (!isFinite(a)) {
            const is_neg = (a < 0) != (b < 0);
            return if (is_neg) neg_inf else pos_inf;
        }
        return expr.floorDiv(a, b) orelse (if ((a < 0) != (b < 0)) neg_inf else pos_inf);
    }

    pub fn neg(a: Interval) Interval {
        if (a.isEmpty()) return empty;
        return .{ .lo = satNeg(a.hi), .hi = satNeg(a.lo) };
    }

    pub fn add(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        return .{
            .lo = satAdd(a.lo, b.lo, false),
            .hi = satAdd(a.hi, b.hi, true),
        };
    }

    pub fn sub(a: Interval, b: Interval) Interval {
        return a.add(b.neg());
    }

    pub fn mul(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        const p0 = satMul(a.lo, b.lo);
        const p1 = satMul(a.lo, b.hi);
        const p2 = satMul(a.hi, b.lo);
        const p3 = satMul(a.hi, b.hi);
        return .{
            .lo = @min(@min(p0, p1), @min(p2, p3)),
            .hi = @max(@max(p0, p1), @max(p2, p3)),
        };
    }

    pub fn floorDiv(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        if (b.lo <= 0 and b.hi >= 0) return unbounded;
        if (!isFinite(b.lo) or !isFinite(b.hi)) {
            // Denominator is strictly positive or strictly negative and unbounded.
            if (b.lo > 0) {
                const q_lo = satFloorDiv(a.lo, b.lo);
                const q_hi = satFloorDiv(a.hi, b.lo);
                return .{ .lo = @min(q_lo, @as(i128, -1)), .hi = @max(q_hi, @as(i128, 0)) };
            }
            return unbounded;
        }
        const q0 = satFloorDiv(a.lo, b.lo);
        const q1 = satFloorDiv(a.lo, b.hi);
        const q2 = satFloorDiv(a.hi, b.lo);
        const q3 = satFloorDiv(a.hi, b.hi);
        return .{
            .lo = @min(@min(q0, q1), @min(q2, q3)),
            .hi = @max(@max(q0, q1), @max(q2, q3)),
        };
    }

    pub fn floorMod(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        if (b.isPoint() and b.lo > 0) {
            const d = b.lo;
            if (isFinite(a.lo) and isFinite(a.hi)) {
                const q_lo = expr.floorDiv(a.lo, d);
                const q_hi = expr.floorDiv(a.hi, d);
                if (q_lo != null and q_hi != null and q_lo.? == q_hi.?) {
                    const r_lo = expr.floorMod(a.lo, d) orelse 0;
                    const r_hi = expr.floorMod(a.hi, d) orelse (d - 1);
                    return .{ .lo = r_lo, .hi = r_hi };
                }
            }
            return .{ .lo = 0, .hi = d - 1 };
        }
        if (b.lo > 0 and isFinite(b.hi)) {
            return .{ .lo = 0, .hi = b.hi - 1 };
        }
        if (b.hi < 0 and isFinite(b.lo)) {
            return .{ .lo = b.lo + 1, .hi = 0 };
        }
        return unbounded;
    }

    pub fn min(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        return .{ .lo = @min(a.lo, b.lo), .hi = @min(a.hi, b.hi) };
    }

    pub fn max(a: Interval, b: Interval) Interval {
        if (a.isEmpty() or b.isEmpty()) return empty;
        return .{ .lo = @max(a.lo, b.lo), .hi = @max(a.hi, b.hi) };
    }
};

/// Modular/divisibility abstract domain: `x ≡ rem (mod mod)`.
/// - `mod == 0`: exact constant `x == rem`.
/// - `mod == 1`: any integer (`rem == 0`, top).
/// - `mod > 1`: `0 <= rem < mod`.
pub const Modular = struct {
    rem: i128,
    mod: i128,

    pub const top: Modular = .{ .rem = 0, .mod = 1 };

    pub fn exact(val: i128) Modular {
        return .{ .rem = val, .mod = 0 };
    }

    pub fn make(rem_in: i128, mod_in: i128) Modular {
        if (mod_in == 0) return .{ .rem = rem_in, .mod = 0 };
        if (mod_in == std.math.minInt(i128)) return top;
        const m = if (mod_in < 0) -mod_in else mod_in;
        if (m == 1) return top;
        const r = expr.floorMod(rem_in, m) orelse return top;
        return .{ .rem = r, .mod = m };
    }

    pub fn divisibleBy(divisor: i128) Modular {
        if (divisor <= 1) return top;
        return .{ .rem = 0, .mod = divisor };
    }

    pub fn isDivisibleBy(self: Modular, divisor: i128) bool {
        if (divisor <= 0) return false;
        if (divisor == 1) return true;
        if (self.mod == 0) {
            return (expr.floorMod(self.rem, divisor) orelse return false) == 0;
        }
        return @rem(self.mod, divisor) == 0 and @rem(self.rem, divisor) == 0;
    }

    fn gcdMod(a: i128, b: i128) i128 {
        const g = expr.gcdU128(expr.absU128(a), expr.absU128(b));
        return if (g <= @as(u128, @intCast(std.math.maxInt(i128)))) @intCast(g) else 1;
    }

    pub fn neg(a: Modular) Modular {
        if (a.mod == 0) {
            return if (a.rem == std.math.minInt(i128)) top else .{ .rem = -a.rem, .mod = 0 };
        }
        const nr = expr.checkedSub(0, a.rem) orelse return top;
        return make(nr, a.mod);
    }

    pub fn add(a: Modular, b: Modular) Modular {
        const g = gcdMod(a.mod, b.mod);
        if (g == 0) {
            const sum = expr.checkedAdd(a.rem, b.rem) orelse return top;
            return .{ .rem = sum, .mod = 0 };
        }
        const ra = expr.floorMod(a.rem, g) orelse return top;
        const rb = expr.floorMod(b.rem, g) orelse return top;
        const sum = expr.checkedAdd(ra, rb) orelse return top;
        return make(sum, g);
    }

    pub fn sub(a: Modular, b: Modular) Modular {
        return a.add(b.neg());
    }

    pub fn mul(a: Modular, b: Modular) Modular {
        if ((a.mod == 0 and a.rem == 0) or (b.mod == 0 and b.rem == 0)) {
            return exact(0);
        }
        if (a.mod == 0 and b.mod == 0) {
            const p = expr.checkedMul(a.rem, b.rem) orelse return top;
            return exact(p);
        }
        // Modulus of (a.rem + k1*a.mod)*(b.rem + k2*b.mod) is gcd(a.mod*b.mod, a.mod*|b.rem|, b.mod*|a.rem|).
        const am = expr.absU128(a.mod);
        const bm = expr.absU128(b.mod);
        const ar = expr.absU128(a.rem);
        const br = expr.absU128(b.rem);

        const t1: u256 = @as(u256, am) * @as(u256, bm);
        const t2: u256 = @as(u256, am) * @as(u256, br);
        const t3: u256 = @as(u256, bm) * @as(u256, ar);
        const g256 = gcdU256(t1, gcdU256(t2, t3));
        if (g256 == 0 or g256 > @as(u256, @intCast(std.math.maxInt(i128)))) return top;
        const g: i128 = @intCast(g256);
        if (g == 1) return top;

        const ra = expr.floorMod(a.rem, g) orelse return top;
        const rb = expr.floorMod(b.rem, g) orelse return top;
        const prod256: i256 = @as(i256, ra) * @as(i256, rb);
        const g_i256: i256 = g;
        var rem256 = @rem(prod256, g_i256);
        if (rem256 < 0) rem256 += g_i256;
        return .{ .rem = @intCast(rem256), .mod = g };
    }

    pub fn floorDiv(a: Modular, b: Modular) Modular {
        if (b.mod != 0 or b.rem <= 0) return top;
        const d = b.rem;
        if (a.mod == 0) {
            const q = expr.floorDiv(a.rem, d) orelse return top;
            return exact(q);
        }
        if (@rem(a.mod, d) == 0) {
            const new_mod = @divExact(a.mod, d);
            const new_rem = expr.floorDiv(a.rem, d) orelse return top;
            return make(new_rem, new_mod);
        }
        return top;
    }

    pub fn floorMod(a: Modular, b: Modular) Modular {
        if (b.mod != 0 or b.rem <= 0) return top;
        const d = b.rem;
        if (a.mod == 0) {
            const r = expr.floorMod(a.rem, d) orelse return top;
            return exact(r);
        }
        const g = gcdMod(a.mod, d);
        if (g == d) {
            // `d | a.mod`, so `a mod d` is an exact constant!
            const r = expr.floorMod(a.rem, d) orelse return top;
            return exact(r);
        }
        return make(a.rem, g);
    }

    pub fn join(a: Modular, b: Modular) Modular {
        const diff = expr.checkedSub(a.rem, b.rem) orelse return top;
        const g = gcdMod(gcdMod(a.mod, b.mod), diff);
        if (g == 0) return exact(a.rem);
        return make(a.rem, g);
    }

    /// Combines two congruences via Chinese Remainder / extended GCD.
    /// Returns `null` if the two congruences contradict each other.
    pub fn meet(a: Modular, b: Modular) ?Modular {
        if (a.mod == 1) return b;
        if (b.mod == 1) return a;
        if (a.mod == 0 and b.mod == 0) {
            return if (a.rem == b.rem) a else null;
        }
        if (a.mod == 0) {
            const r = expr.floorMod(a.rem, b.mod) orelse return a;
            return if (r == b.rem) a else null;
        }
        if (b.mod == 0) {
            const r = expr.floorMod(b.rem, a.mod) orelse return b;
            return if (r == a.rem) b else null;
        }

        const eg = extGcd(a.mod, b.mod);
        const diff = expr.checkedSub(b.rem, a.rem) orelse return if (a.mod >= b.mod) a else b;
        if (@rem(diff, eg.g) != 0) return null;

        const m1_div_g: u256 = @intCast(@divExact(a.mod, eg.g));
        const lcm256: u256 = m1_div_g * @as(u256, @intCast(b.mod));
        if (lcm256 > @as(u256, @intCast(std.math.maxInt(i128)))) {
            return if (a.mod >= b.mod) a else b;
        }
        const lcm: i128 = @intCast(lcm256);
        const factor: i256 = @divExact(diff, eg.g);
        const step: i256 = @rem(factor * @as(i256, eg.x), @as(i256, @divExact(b.mod, eg.g)));
        const combined256: i256 = @as(i256, a.rem) + @as(i256, a.mod) * step;
        const lcm256_signed: i256 = lcm;
        var rem256 = @rem(combined256, lcm256_signed);
        if (rem256 < 0) rem256 += lcm256_signed;
        return .{ .rem = @intCast(rem256), .mod = lcm };
    }
};

fn gcdU256(a_in: u256, b_in: u256) u256 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn extGcd(a_in: i128, b_in: i128) struct { g: i128, x: i128, y: i128 } {
    var old_r: i128 = a_in;
    var r: i128 = b_in;
    var old_s: i128 = 1;
    var s: i128 = 0;
    var old_t: i128 = 0;
    var t: i128 = 1;
    while (r != 0) {
        const q = @divTrunc(old_r, r);
        const next_r = old_r - q * r;
        old_r = r;
        r = next_r;
        const next_s = old_s - q * s;
        old_s = s;
        s = next_s;
        const next_t = old_t - q * t;
        old_t = t;
        t = next_t;
    }
    return .{ .g = old_r, .x = old_s, .y = old_t };
}

pub const ValueInfo = struct {
    interval: Interval,
    modular: Modular,

    pub const top: ValueInfo = .{ .interval = Interval.unbounded, .modular = Modular.top };
    pub const empty: ValueInfo = .{ .interval = Interval.empty, .modular = Modular.top };

    pub fn constant(v: i128) ValueInfo {
        return .{ .interval = Interval.point(v), .modular = Modular.exact(v) };
    }

    /// Tightens interval endpoints using modular congruence and vice versa.
    pub fn tighten(self: ValueInfo) ValueInfo {
        var iv = self.interval;
        var m = self.modular;
        if (iv.isEmpty()) return empty;

        if (m.mod == 0) {
            iv = iv.intersect(Interval.point(m.rem));
            if (iv.isEmpty()) return empty;
            return .{ .interval = iv, .modular = m };
        }
        if (m.mod > 1) {
            if (Interval.isFinite(iv.lo)) {
                if (expr.checkedSub(iv.lo, m.rem)) |diff| {
                    if (expr.floorMod(diff, m.mod)) |r| {
                        if (r != 0) {
                            const delta = m.mod - r;
                            iv.lo = expr.checkedAdd(iv.lo, delta) orelse return empty;
                        }
                    }
                }
            }
            if (Interval.isFinite(iv.hi)) {
                if (expr.checkedSub(iv.hi, m.rem)) |diff| {
                    if (expr.floorMod(diff, m.mod)) |r| {
                        if (r != 0) {
                            iv.hi = expr.checkedSub(iv.hi, r) orelse return empty;
                        }
                    }
                }
            }
            if (iv.isEmpty()) return empty;
        }
        if (iv.isPoint()) {
            m = Modular.exact(iv.lo);
        }
        return .{ .interval = iv, .modular = m };
    }
};

const CacheEntry = struct {
    gen: u64 = 0,
    info: ValueInfo = ValueInfo.top,
};

const VarTrailEntry = struct {
    var_id: VarId,
    prev: ValueInfo,
};

const SymBound = struct {
    var_id: VarId,
    is_upper: bool, // true: var_id <= bound_expr + offset; false: var_id >= bound_expr + offset
    bound_expr: ExprId,
    offset: i128,
};

const DivExprAssumption = struct {
    expr_id: ExprId,
    divisor: i128,
};

const ScopeMark = struct {
    var_trail_len: usize,
    sym_bounds_len: usize,
    div_exprs_len: usize,
    contradicted: bool,
};

/// Halide/TVM-grade scoped Interval + Modular/Divisibility analyzer.
/// Assumptions allocate only when extending environment tables; hot query methods
/// (`eval`, `evalBool`, `canProve`, `canProveZero`, `canProveBounds`, `canProveAligned`)
/// are infallible and perform zero heap allocations.
pub const Analyzer = struct {
    allocator: Allocator,
    arena: *const ExprArena,
    var_info: std.ArrayList(ValueInfo) = .empty,
    var_trail: std.ArrayList(VarTrailEntry) = .empty,
    sym_bounds: std.ArrayList(SymBound) = .empty,
    div_exprs: std.ArrayList(DivExprAssumption) = .empty,
    scope_marks: std.ArrayList(ScopeMark) = .empty,
    eval_cache: std.ArrayList(CacheEntry) = .empty,
    eval_gen: u64 = 0,
    contradicted: bool = false,

    pub fn init(allocator: Allocator, arena: *const ExprArena) Analyzer {
        return .{
            .allocator = allocator,
            .arena = arena,
        };
    }

    pub fn deinit(self: *Analyzer) void {
        self.var_info.deinit(self.allocator);
        self.var_trail.deinit(self.allocator);
        self.sym_bounds.deinit(self.allocator);
        self.div_exprs.deinit(self.allocator);
        self.scope_marks.deinit(self.allocator);
        self.eval_cache.deinit(self.allocator);
    }

    /// Pre-warms internal tables so subsequent query calls perform zero allocations.
    pub fn prepare(self: *Analyzer) Allocator.Error!void {
        const vc = self.arena.varCount();
        if (self.var_info.items.len < vc) {
            const old = self.var_info.items.len;
            try self.var_info.resize(self.allocator, vc);
            @memset(self.var_info.items[old..vc], ValueInfo.top);
        }
        const nc = self.arena.nodeCount();
        if (self.eval_cache.items.len < nc) {
            const old = self.eval_cache.items.len;
            try self.eval_cache.resize(self.allocator, nc);
            @memset(self.eval_cache.items[old..nc], .{});
        }
    }

    pub fn pushScope(self: *Analyzer) Allocator.Error!void {
        try self.scope_marks.append(self.allocator, .{
            .var_trail_len = self.var_trail.items.len,
            .sym_bounds_len = self.sym_bounds.items.len,
            .div_exprs_len = self.div_exprs.items.len,
            .contradicted = self.contradicted,
        });
    }

    pub fn popScope(self: *Analyzer) void {
        const mark = self.scope_marks.pop() orelse return;
        while (self.var_trail.items.len > mark.var_trail_len) {
            const entry = self.var_trail.pop().?;
            if (entry.var_id < self.var_info.items.len) {
                self.var_info.items[entry.var_id] = entry.prev;
            }
        }
        self.sym_bounds.shrinkRetainingCapacity(mark.sym_bounds_len);
        self.div_exprs.shrinkRetainingCapacity(mark.div_exprs_len);
        self.contradicted = mark.contradicted;
    }

    pub fn isContradicted(self: *const Analyzer) bool {
        return self.contradicted;
    }

    fn ensureVar(self: *Analyzer, var_id: VarId) Allocator.Error!void {
        const needed = @max(self.arena.varCount(), @as(usize, var_id) + 1);
        if (self.var_info.items.len < needed) {
            const old = self.var_info.items.len;
            try self.var_info.resize(self.allocator, needed);
            @memset(self.var_info.items[old..needed], ValueInfo.top);
        }
    }

    fn updateVar(self: *Analyzer, var_id: VarId, next_raw: ValueInfo) Allocator.Error!void {
        try self.ensureVar(var_id);
        const next = next_raw.tighten();
        const prev = self.var_info.items[var_id];
        if (next.interval.isEmpty()) {
            if (self.scope_marks.items.len > 0) {
                try self.var_trail.append(self.allocator, .{ .var_id = var_id, .prev = prev });
            }
            self.var_info.items[var_id] = ValueInfo.empty;
            self.contradicted = true;
            return;
        }
        if (prev.interval.lo == next.interval.lo and
            prev.interval.hi == next.interval.hi and
            prev.modular.rem == next.modular.rem and
            prev.modular.mod == next.modular.mod)
        {
            return;
        }
        if (self.scope_marks.items.len > 0) {
            try self.var_trail.append(self.allocator, .{ .var_id = var_id, .prev = prev });
        }
        self.var_info.items[var_id] = next;
    }

    pub fn assumeRange(self: *Analyzer, var_id: VarId, lo: i128, hi: i128) Allocator.Error!void {
        try self.ensureVar(var_id);
        const cur = self.var_info.items[var_id];
        const next_iv = cur.interval.intersect(Interval.range(lo, hi));
        try self.updateVar(var_id, .{ .interval = next_iv, .modular = cur.modular });
    }

    pub fn assumeModular(self: *Analyzer, var_id: VarId, rem: i128, mod_val: i128) Allocator.Error!void {
        try self.ensureVar(var_id);
        const cur = self.var_info.items[var_id];
        const incoming = Modular.make(rem, mod_val);
        const merged = cur.modular.meet(incoming) orelse {
            try self.updateVar(var_id, ValueInfo.empty);
            return;
        };
        try self.updateVar(var_id, .{ .interval = cur.interval, .modular = merged });
    }

    pub fn assumeDivisible(self: *Analyzer, expr_id: ExprId, divisor: i128) Allocator.Error!void {
        if (divisor <= 1) return;
        try self.prepare();
        switch (self.arena.node(expr_id)) {
            .int_var => |vid| try self.assumeModular(vid, 0, divisor),
            .int_const => |c| {
                if ((expr.floorMod(c, divisor) orelse 1) != 0) self.contradicted = true;
            },
            else => {
                try self.div_exprs.append(self.allocator, .{ .expr_id = expr_id, .divisor = divisor });
            },
        }
    }

    pub fn assumeEq(self: *Analyzer, lhs: ExprId, rhs: ExprId) Allocator.Error!void {
        try self.prepare();
        try self.assumeLe(lhs, rhs);
        try self.assumeLe(rhs, lhs);
        // Also propagate modular equivalence when one side is a variable.
        const nl = self.arena.node(lhs);
        const nr = self.arena.node(rhs);
        if (nl == .int_var) {
            const info_r = self.eval(rhs);
            const cur = self.var_info.items[nl.int_var];
            const m = cur.modular.meet(info_r.modular) orelse {
                try self.updateVar(nl.int_var, ValueInfo.empty);
                return;
            };
            try self.updateVar(nl.int_var, .{ .interval = cur.interval.intersect(info_r.interval), .modular = m });
        } else if (nr == .int_var) {
            const info_l = self.eval(lhs);
            const cur = self.var_info.items[nr.int_var];
            const m = cur.modular.meet(info_l.modular) orelse {
                try self.updateVar(nr.int_var, ValueInfo.empty);
                return;
            };
            try self.updateVar(nr.int_var, .{ .interval = cur.interval.intersect(info_l.interval), .modular = m });
        }
    }

    pub fn assumeLt(self: *Analyzer, lhs: ExprId, rhs: ExprId) Allocator.Error!void {
        try self.assumeRel(lhs, rhs, -1);
    }

    pub fn assumeLe(self: *Analyzer, lhs: ExprId, rhs: ExprId) Allocator.Error!void {
        try self.assumeRel(lhs, rhs, 0);
    }

    pub fn assumeGt(self: *Analyzer, lhs: ExprId, rhs: ExprId) Allocator.Error!void {
        try self.assumeRel(rhs, lhs, -1);
    }

    pub fn assumeGe(self: *Analyzer, lhs: ExprId, rhs: ExprId) Allocator.Error!void {
        try self.assumeRel(rhs, lhs, 0);
    }

    /// Assumes `lhs <= rhs + offset` (offset = 0 for `<=`, offset = -1 for `<`).
    fn assumeRel(self: *Analyzer, lhs: ExprId, rhs: ExprId, offset: i128) Allocator.Error!void {
        try self.prepare();
        const nl = self.arena.node(lhs);
        const nr = self.arena.node(rhs);
        const info_l = self.eval(lhs);
        const info_r = self.eval(rhs);

        if (nl == .int_var) {
            if (Interval.isFinite(info_r.interval.hi)) {
                if (expr.checkedAdd(info_r.interval.hi, offset)) |hi_bound| {
                    try self.assumeRange(nl.int_var, Interval.neg_inf, hi_bound);
                }
            }
            try self.sym_bounds.append(self.allocator, .{
                .var_id = nl.int_var,
                .is_upper = true,
                .bound_expr = rhs,
                .offset = offset,
            });
        }
        if (nr == .int_var) {
            // lhs <= rhs + offset  <=>  rhs >= lhs - offset
            if (Interval.isFinite(info_l.interval.lo)) {
                if (expr.checkedSub(info_l.interval.lo, offset)) |lo_bound| {
                    try self.assumeRange(nr.int_var, lo_bound, Interval.pos_inf);
                }
            }
            if (expr.checkedSub(0, offset)) |neg_off| {
                try self.sym_bounds.append(self.allocator, .{
                    .var_id = nr.int_var,
                    .is_upper = false,
                    .bound_expr = lhs,
                    .offset = neg_off,
                });
            }
        }
        // Check immediate contradiction on evaluated diff.
        const diff_iv = info_l.interval.sub(info_r.interval);
        if (!diff_iv.isEmpty() and diff_iv.lo > offset) {
            self.contradicted = true;
        }
    }

    pub fn varInfo(self: *const Analyzer, var_id: VarId) ValueInfo {
        if (var_id < self.var_info.items.len) return self.var_info.items[var_id];
        return ValueInfo.top;
    }

    /// Zero-allocation evaluation of an integer expression's interval and modular info.
    pub fn eval(self: *Analyzer, id: ExprId) ValueInfo {
        if (self.contradicted) return ValueInfo.empty;
        self.eval_gen +%= 1;
        if (self.eval_gen == 0) {
            for (self.eval_cache.items) |*entry| entry.gen = 0;
            self.eval_gen = 1;
        }
        return self.evalCached(id, self.eval_gen);
    }

    fn evalCached(self: *Analyzer, id: ExprId, gen: u64) ValueInfo {
        if (id < self.eval_cache.items.len and self.eval_cache.items[id].gen == gen) {
            return self.eval_cache.items[id].info;
        }
        var info: ValueInfo = switch (self.arena.node(id)) {
            .int_const => |c| ValueInfo.constant(c),
            .int_var => |vid| self.varInfo(vid),
            .affine => |range| blk: {
                var acc_iv = Interval.point(range.constant);
                var acc_mod = Modular.exact(range.constant);
                for (self.arena.affineSlice(range)) |t| {
                    const vi = self.varInfo(t.var_id);
                    const c_iv = Interval.point(t.coeff);
                    const c_mod = Modular.exact(t.coeff);
                    acc_iv = acc_iv.add(c_iv.mul(vi.interval));
                    acc_mod = acc_mod.add(c_mod.mul(vi.modular));
                }
                break :blk (ValueInfo{ .interval = acc_iv, .modular = acc_mod }).tighten();
            },
            .add => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.add(b.interval),
                    .modular = a.modular.add(b.modular),
                }).tighten();
            },
            .sub => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.sub(b.interval),
                    .modular = a.modular.sub(b.modular),
                }).tighten();
            },
            .mul => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.mul(b.interval),
                    .modular = a.modular.mul(b.modular),
                }).tighten();
            },
            .floordiv => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.floorDiv(b.interval),
                    .modular = a.modular.floorDiv(b.modular),
                }).tighten();
            },
            .mod => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.floorMod(b.interval),
                    .modular = a.modular.floorMod(b.modular),
                }).tighten();
            },
            .min => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.min(b.interval),
                    .modular = a.modular.join(b.modular),
                }).tighten();
            },
            .max => |bin| blk: {
                const a = self.evalCached(bin.lhs, gen);
                const b = self.evalCached(bin.rhs, gen);
                break :blk (ValueInfo{
                    .interval = a.interval.max(b.interval),
                    .modular = a.modular.join(b.modular),
                }).tighten();
            },
            .select => |sel| blk: {
                switch (self.evalBoolInner(sel.cond, gen)) {
                    .true_ => break :blk self.evalCached(sel.then_expr, gen),
                    .false_ => break :blk self.evalCached(sel.else_expr, gen),
                    .unknown => {
                        const a = self.evalCached(sel.then_expr, gen);
                        const b = self.evalCached(sel.else_expr, gen);
                        break :blk (ValueInfo{
                            .interval = a.interval.join(b.interval),
                            .modular = a.modular.join(b.modular),
                        }).tighten();
                    },
                }
            },
            else => ValueInfo.top,
        };

        // Apply any explicit expression-level divisibility assumptions.
        for (self.div_exprs.items) |da| {
            if (da.expr_id == id) {
                if (info.modular.meet(Modular.divisibleBy(da.divisor))) |m| {
                    info = (ValueInfo{ .interval = info.interval, .modular = m }).tighten();
                } else {
                    info = ValueInfo.empty;
                }
            }
        }

        if (id < self.eval_cache.items.len) {
            self.eval_cache.items[id] = .{ .gen = gen, .info = info };
        }
        return info;
    }

    const StackAffine = struct {
        terms: [64]AffineTerm = undefined,
        len: usize = 0,
        constant: i128 = 0,

        fn addTerm(self: *StackAffine, var_id: VarId, coeff: i128) bool {
            if (coeff == 0) return true;
            for (self.terms[0..self.len]) |*t| {
                if (t.var_id == var_id) {
                    t.coeff = expr.checkedAdd(t.coeff, coeff) orelse return false;
                    return true;
                }
            }
            if (self.len >= self.terms.len) return false;
            self.terms[self.len] = .{ .var_id = var_id, .coeff = coeff };
            self.len += 1;
            return true;
        }

        fn addExpr(self: *StackAffine, arena: *const ExprArena, id: ExprId, scale: i128, depth: u8) bool {
            return self.addExprUpper(null, arena, id, scale, 0, depth);
        }

        /// Adds an exact affine form, or when `analyzer` is non-null, a sound affine upper bound
        /// by folding any finitely bounded non-affine subexpression (`floordiv`/`mod`/`min`/`max`/`select`).
        fn addExprUpper(
            self: *StackAffine,
            analyzer: ?*Analyzer,
            arena: *const ExprArena,
            id: ExprId,
            scale: i128,
            gen: u64,
            depth: u8,
        ) bool {
            if (scale == 0) return true;
            if (depth > 24) return false;
            switch (arena.node(id)) {
                .int_const => |c| {
                    const sc = expr.checkedMul(c, scale) orelse return false;
                    self.constant = expr.checkedAdd(self.constant, sc) orelse return false;
                    return true;
                },
                .int_var => |vid| return self.addTerm(vid, scale),
                .affine => |r| {
                    const sc = expr.checkedMul(r.constant, scale) orelse return false;
                    self.constant = expr.checkedAdd(self.constant, sc) orelse return false;
                    for (arena.affineSlice(r)) |t| {
                        const tc = expr.checkedMul(t.coeff, scale) orelse return false;
                        if (!self.addTerm(t.var_id, tc)) return false;
                    }
                    return true;
                },
                .add => |b| return self.addExprUpper(analyzer, arena, b.lhs, scale, gen, depth + 1) and
                    self.addExprUpper(analyzer, arena, b.rhs, scale, gen, depth + 1),
                .sub => |b| {
                    const neg_scale = expr.checkedSub(0, scale) orelse return false;
                    return self.addExprUpper(analyzer, arena, b.lhs, scale, gen, depth + 1) and
                        self.addExprUpper(analyzer, arena, b.rhs, neg_scale, gen, depth + 1);
                },
                .mul => |b| {
                    const nl = arena.node(b.lhs);
                    const nr = arena.node(b.rhs);
                    if (nl == .int_const) {
                        const ns = expr.checkedMul(nl.int_const, scale) orelse return false;
                        return self.addExprUpper(analyzer, arena, b.rhs, ns, gen, depth + 1);
                    }
                    if (nr == .int_const) {
                        const ns = expr.checkedMul(nr.int_const, scale) orelse return false;
                        return self.addExprUpper(analyzer, arena, b.lhs, ns, gen, depth + 1);
                    }
                    return self.foldBoundedUpper(analyzer, id, scale, gen);
                },
                else => return self.foldBoundedUpper(analyzer, id, scale, gen),
            }
        }

        fn foldBoundedUpper(self: *StackAffine, analyzer_opt: ?*Analyzer, id: ExprId, scale: i128, gen: u64) bool {
            const an = analyzer_opt orelse return false;
            const iv = an.evalCached(id, gen).interval;
            if (iv.isEmpty()) return false;
            const scaled = Interval.point(scale).mul(iv);
            if (!Interval.isFinite(scaled.hi)) return false;
            self.constant = expr.checkedAdd(self.constant, scaled.hi) orelse return false;
            return true;
        }

        fn evalInterval(self: *const StackAffine, analyzer: *const Analyzer) Interval {
            var acc = Interval.point(self.constant);
            for (self.terms[0..self.len]) |t| {
                if (t.coeff == 0) continue;
                acc = acc.add(Interval.point(t.coeff).mul(analyzer.varInfo(t.var_id).interval));
            }
            return acc;
        }
    };

    /// Computes a tight upper/lower bound on `lhs - rhs` using affine cancellation,
    /// bounded non-affine folding, and symbolic bound substitution (including `d * floordiv(E, d) <= E`!).
    fn evalDiffInterval(self: *Analyzer, lhs: ExprId, rhs: ExprId, gen: u64) Interval {
        var best = self.evalCached(lhs, gen).interval.sub(self.evalCached(rhs, gen).interval);

        // Upper bound on `lhs - rhs`.
        var up_aff: StackAffine = .{};
        if (up_aff.addExprUpper(self, self.arena, lhs, 1, gen, 0) and
            up_aff.addExprUpper(self, self.arena, rhs, -1, gen, 0))
        {
            const sym_hi = self.tightenAffineUpper(&up_aff);
            if (sym_hi < best.hi) best.hi = sym_hi;
        }

        // Lower bound on `lhs - rhs` via upper bound on `rhs - lhs`.
        var lo_aff: StackAffine = .{};
        if (lo_aff.addExprUpper(self, self.arena, rhs, 1, gen, 0) and
            lo_aff.addExprUpper(self, self.arena, lhs, -1, gen, 0))
        {
            const sym_neg_hi = self.tightenAffineUpper(&lo_aff);
            if (Interval.isFinite(sym_neg_hi)) {
                const sym_lo = -sym_neg_hi;
                if (sym_lo > best.lo) best.lo = sym_lo;
            }
        }
        return best;
    }

    fn tightenAffineUpper(self: *const Analyzer, base: *const StackAffine) i128 {
        var best_hi = base.evalInterval(self).hi;
        if (self.sym_bounds.items.len == 0) return best_hi;
        var budget: u32 = 24;
        self.searchAffineUpper(base, 0, &best_hi, &budget);
        return best_hi;
    }

    fn searchAffineUpper(self: *const Analyzer, work: *const StackAffine, depth: u8, best_hi: *i128, budget: *u32) void {
        if (depth >= 4 or budget.* == 0) return;
        for (0..work.len) |term_idx| {
            const term = work.terms[term_idx];
            if (term.coeff == 0) continue;
            const want_upper = term.coeff > 0;
            for (self.sym_bounds.items) |sb| {
                if (budget.* == 0) return;
                if (sb.var_id != term.var_id or sb.is_upper != want_upper) continue;
                budget.* -= 1;
                var cand = work.*;
                cand.terms[term_idx].coeff = 0;
                const off_scaled = expr.checkedMul(term.coeff, sb.offset) orelse continue;
                cand.constant = expr.checkedAdd(cand.constant, off_scaled) orelse continue;
                if (!self.addUpperBoundExpr(&cand, sb.bound_expr, term.coeff)) continue;
                const cand_hi = cand.evalInterval(self).hi;
                if (cand_hi < best_hi.*) best_hi.* = cand_hi;
                if (best_hi.* < 0) return;
                self.searchAffineUpper(&cand, depth + 1, best_hi, budget);
            }
        }
    }

    /// Adds an upper bound on `scale * bound_expr` into `dst`.
    /// Handles affine expressions directly and `floordiv(E, d)` via `d * floordiv(E, d) <= E` (for `d > 0`).
    fn addUpperBoundExpr(self: *const Analyzer, dst: *StackAffine, bound_expr: ExprId, scale: i128) bool {
        if (dst.addExpr(self.arena, bound_expr, scale, 0)) return true;
        const n = self.arena.node(bound_expr);
        if (n == .floordiv) {
            const rhs_node = self.arena.node(n.floordiv.rhs);
            if (rhs_node == .int_const and rhs_node.int_const > 0) {
                const d = rhs_node.int_const;
                if (scale > 0 and @rem(scale, d) == 0) {
                    // For d > 0: d * floor(E / d) <= E, so (q * d) * floor(E / d) <= q * E.
                    const q = @divExact(scale, d);
                    return dst.addExpr(self.arena, n.floordiv.lhs, q, 0);
                }
                if (scale < 0 and @rem(-scale, d) == 0) {
                    // For d > 0: d * floor(E / d) >= E - (d - 1), so -(q * d) * floor(E / d) <= -q * E + q * (d - 1).
                    const q = @divExact(-scale, d);
                    const neg_q = expr.checkedSub(0, q) orelse return false;
                    const slack = expr.checkedMul(q, d - 1) orelse return false;
                    dst.constant = expr.checkedAdd(dst.constant, slack) orelse return false;
                    return dst.addExpr(self.arena, n.floordiv.lhs, neg_q, 0);
                }
            }
        }
        return false;
    }

    /// Zero-allocation 3-valued boolean evaluation.
    pub fn evalBool(self: *Analyzer, id: ExprId) TriBool {
        if (self.contradicted) return .true_;
        self.eval_gen +%= 1;
        if (self.eval_gen == 0) {
            for (self.eval_cache.items) |*entry| entry.gen = 0;
            self.eval_gen = 1;
        }
        return self.evalBoolInner(id, self.eval_gen);
    }

    fn evalBoolInner(self: *Analyzer, id: ExprId, gen: u64) TriBool {
        return switch (self.arena.node(id)) {
            .bool_const => |b| if (b) .true_ else .false_,
            .bool_var => .unknown,
            .eq => |bin| blk: {
                if (bin.lhs == bin.rhs) break :blk .true_;
                const diff = self.evalDiffInterval(bin.lhs, bin.rhs, gen);
                if (diff.isPoint() and diff.lo == 0) break :blk .true_;
                if (!diff.contains(0)) break :blk .false_;
                const ma = self.evalCached(bin.lhs, gen).modular;
                const mb = self.evalCached(bin.rhs, gen).modular;
                if (ma.meet(mb) == null) break :blk .false_;
                break :blk .unknown;
            },
            .ne => |bin| switch (self.evalBoolInnerEq(bin.lhs, bin.rhs, gen)) {
                .true_ => .false_,
                .false_ => .true_,
                .unknown => .unknown,
            },
            .lt => |bin| blk: {
                const diff = self.evalDiffInterval(bin.lhs, bin.rhs, gen);
                if (diff.hi < 0) break :blk .true_;
                if (diff.lo >= 0) break :blk .false_;
                break :blk .unknown;
            },
            .le => |bin| blk: {
                const diff = self.evalDiffInterval(bin.lhs, bin.rhs, gen);
                if (diff.hi <= 0) break :blk .true_;
                if (diff.lo > 0) break :blk .false_;
                break :blk .unknown;
            },
            .gt => |bin| blk: {
                const diff = self.evalDiffInterval(bin.rhs, bin.lhs, gen);
                if (diff.hi < 0) break :blk .true_;
                if (diff.lo >= 0) break :blk .false_;
                break :blk .unknown;
            },
            .ge => |bin| blk: {
                const diff = self.evalDiffInterval(bin.rhs, bin.lhs, gen);
                if (diff.hi <= 0) break :blk .true_;
                if (diff.lo > 0) break :blk .false_;
                break :blk .unknown;
            },
            .bool_not => |inner| switch (self.evalBoolInner(inner, gen)) {
                .true_ => .false_,
                .false_ => .true_,
                .unknown => .unknown,
            },
            .bool_and => |bin| blk: {
                const a = self.evalBoolInner(bin.lhs, gen);
                if (a == .false_) break :blk .false_;
                const b = self.evalBoolInner(bin.rhs, gen);
                if (b == .false_) break :blk .false_;
                break :blk if (a == .true_ and b == .true_) .true_ else .unknown;
            },
            .bool_or => |bin| blk: {
                const a = self.evalBoolInner(bin.lhs, gen);
                if (a == .true_) break :blk .true_;
                const b = self.evalBoolInner(bin.rhs, gen);
                if (b == .true_) break :blk .true_;
                break :blk if (a == .false_ and b == .false_) .false_ else .unknown;
            },
            .implies => |bin| blk: {
                const a = self.evalBoolInner(bin.lhs, gen);
                if (a == .false_) break :blk .true_;
                const b = self.evalBoolInner(bin.rhs, gen);
                if (b == .true_) break :blk .true_;
                break :blk if (a == .true_ and b == .false_) .false_ else .unknown;
            },
            .select => |sel| switch (self.evalBoolInner(sel.cond, gen)) {
                .true_ => self.evalBoolInner(sel.then_expr, gen),
                .false_ => self.evalBoolInner(sel.else_expr, gen),
                .unknown => blk: {
                    const a = self.evalBoolInner(sel.then_expr, gen);
                    const b = self.evalBoolInner(sel.else_expr, gen);
                    break :blk if (a == b) a else .unknown;
                },
            },
            else => .unknown,
        };
    }

    fn evalBoolInnerEq(self: *Analyzer, lhs: ExprId, rhs: ExprId, gen: u64) TriBool {
        if (lhs == rhs) return .true_;
        const diff = self.evalDiffInterval(lhs, rhs, gen);
        if (diff.isPoint() and diff.lo == 0) return .true_;
        if (!diff.contains(0)) return .false_;
        const ma = self.evalCached(lhs, gen).modular;
        const mb = self.evalCached(rhs, gen).modular;
        if (ma.meet(mb) == null) return .false_;
        return .unknown;
    }

    // --- Direct Compiler Queries (zero-allocation hot path) ---

    /// Proves that boolean expression `expr_id` holds under current assumptions.
    pub fn canProve(self: *Analyzer, expr_id: ExprId) bool {
        return self.evalBool(expr_id) == .true_;
    }

    /// Proves that integer expression `expr_id` is identically zero.
    pub fn canProveZero(self: *Analyzer, expr_id: ExprId) bool {
        if (self.contradicted) return true;
        const info = self.eval(expr_id);
        return (info.interval.isPoint() and info.interval.lo == 0) or
            (info.modular.mod == 0 and info.modular.rem == 0);
    }

    /// Proves `lo <= addr <= hi` (inclusive closed bounds).
    pub fn canProveBounds(self: *Analyzer, addr: ExprId, lo: i128, hi: i128) bool {
        if (self.contradicted) return true;
        const info = self.eval(addr);
        return !info.interval.isEmpty() and info.interval.lo >= lo and info.interval.hi <= hi;
    }

    /// Proves `addr ≡ 0 (mod align_bytes)` for `align_bytes > 0`.
    pub fn canProveAligned(self: *Analyzer, addr: ExprId, align_bytes: i128) bool {
        if (align_bytes <= 0) return false;
        if (self.contradicted) return true;
        const info = self.eval(addr);
        return info.modular.isDivisibleBy(align_bytes);
    }
};
