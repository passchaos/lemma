//! Exact Quantifier Elimination (`QE`) & Model-Based Projection (`MBP`) for `LIA` & `LRA` (`v1.5.0`).
//!
//! Implements:
//! 1. **Presburger `LIA` Quantifier Elimination (`Domain.int`)**:
//!    - Positive Negation Normal Form (`NNF`) with GCD-tightened inequalities (`2x <= 1 -> x <= 0`)
//!      and canonical modular divisibility atoms (`d | (sum a_i x_i + c)`),
//!    - Gauss–Presburger Equality Substitution (`exists x. (a*x = tau /\ Psi(x)) <=> (a | tau) /\ Psi[x := tau/a]`),
//!      eliminating stride/tile equations (`n = 4096*k + r`) in $O(1)$ without enumerating $0..4095$,
//!    - Dual Left/Right-Infinite **Cooper's Algorithm** directly on NNF (no DNF conversion blowup!),
//!    - Single-cube **Model-Based Projection (`projectLiaCube`)** in $O(|C|)$ for loop-invariant & CHC synthesis.
//! 2. **Real Linear Arithmetic `LRA` Quantifier Elimination (`Domain.real`)**:
//!    - Exact integer-cleared GCD-reduced strict (`< 0`) and non-strict (`<= 0`) inequalities,
//!    - Gauss Equality Substitution + **Loos–Weispfenning Infinitesimal Virtual Substitution** (`x = l`, `x = l ± eps`, `±oo`).
//! 3. **Canonical SMT-LIB2 Formatting (`writeSmtLib`)**:
//!    - Emits clean quantifier-free SMT-LIB2 formulas (`true`, `false`, `(>= n 0)`, `(= (mod n 2) 0)`, etc.).

const std = @import("std");
const Allocator = std.mem.Allocator;
const expr_mod = @import("expr.zig");

pub const QeError = Allocator.Error || error{
    Overflow,
    NonLinearTerm,
    UnsupportedQuantifierDomain,
    ExpansionLimitExceeded,
};

pub const Domain = enum(u8) {
    int,
    real,
};

pub const LinearTerm = struct {
    var_id: u32,
    coeff: i128,
};

/// Canonical sorted linear expression `constant + sum_{i} terms[i].coeff * x_{terms[i].var_id}` (`coeff != 0`).
pub const LinearExpr = struct {
    terms: []LinearTerm = &.{},
    constant: i128 = 0,

    pub fn deinit(self: *LinearExpr, allocator: Allocator) void {
        if (self.terms.len > 0) allocator.free(self.terms);
        self.* = .{};
    }

    pub fn clone(self: LinearExpr, allocator: Allocator) Allocator.Error!LinearExpr {
        const ts: []LinearTerm = if (self.terms.len > 0) try allocator.dupe(LinearTerm, self.terms) else &.{};
        return .{ .terms = ts, .constant = self.constant };
    }

    pub fn constantOnly(c: i128) LinearExpr {
        return .{ .terms = &.{}, .constant = c };
    }

    pub fn singleVar(allocator: Allocator, var_id: u32, coeff: i128, c: i128) Allocator.Error!LinearExpr {
        if (coeff == 0) return constantOnly(c);
        const ts = try allocator.alloc(LinearTerm, 1);
        ts[0] = .{ .var_id = var_id, .coeff = coeff };
        return .{ .terms = ts, .constant = c };
    }

    pub fn coeffOf(self: LinearExpr, var_id: u32) i128 {
        for (self.terms) |t| {
            if (t.var_id == var_id) return t.coeff;
            if (t.var_id > var_id) break;
        }
        return 0;
    }

    pub fn mentionsVar(self: LinearExpr, var_id: u32) bool {
        return self.coeffOf(var_id) != 0;
    }

    pub fn eql(a: LinearExpr, b: LinearExpr) bool {
        if (a.constant != b.constant or a.terms.len != b.terms.len) return false;
        for (a.terms, b.terms) |ta, tb| {
            if (ta.var_id != tb.var_id or ta.coeff != tb.coeff) return false;
        }
        return true;
    }

    pub fn eval(self: LinearExpr, model: []const i128) QeError!i128 {
        var acc = self.constant;
        for (self.terms) |t| {
            const v = if (t.var_id < model.len) model[t.var_id] else 0;
            const p = expr_mod.checkedMul(t.coeff, v) orelse return error.Overflow;
            acc = expr_mod.checkedAdd(acc, p) orelse return error.Overflow;
        }
        return acc;
    }

    /// Computes `scale_a * a + scale_b * b + extra_const` in canonical sorted order.
    pub fn combine(
        allocator: Allocator,
        a: LinearExpr,
        scale_a: i128,
        b: LinearExpr,
        scale_b: i128,
        extra_const: i128,
    ) QeError!LinearExpr {
        const ca = if (scale_a == 0) 0 else (expr_mod.checkedMul(a.constant, scale_a) orelse return error.Overflow);
        const cb = if (scale_b == 0) 0 else (expr_mod.checkedMul(b.constant, scale_b) orelse return error.Overflow);
        const c_ab = expr_mod.checkedAdd(ca, cb) orelse return error.Overflow;
        const c_tot = expr_mod.checkedAdd(c_ab, extra_const) orelse return error.Overflow;

        var list: std.ArrayList(LinearTerm) = .empty;
        errdefer list.deinit(allocator);

        var ia: usize = 0;
        var ib: usize = 0;
        while (ia < a.terms.len or ib < b.terms.len) {
            if (ib >= b.terms.len or (ia < a.terms.len and a.terms[ia].var_id < b.terms[ib].var_id)) {
                if (scale_a != 0) {
                    const nc = expr_mod.checkedMul(a.terms[ia].coeff, scale_a) orelse return error.Overflow;
                    if (nc != 0) try list.append(allocator, .{ .var_id = a.terms[ia].var_id, .coeff = nc });
                }
                ia += 1;
            } else if (ia >= a.terms.len or b.terms[ib].var_id < a.terms[ia].var_id) {
                if (scale_b != 0) {
                    const nc = expr_mod.checkedMul(b.terms[ib].coeff, scale_b) orelse return error.Overflow;
                    if (nc != 0) try list.append(allocator, .{ .var_id = b.terms[ib].var_id, .coeff = nc });
                }
                ib += 1;
            } else {
                const vid = a.terms[ia].var_id;
                const pa = if (scale_a == 0) 0 else (expr_mod.checkedMul(a.terms[ia].coeff, scale_a) orelse return error.Overflow);
                const pb = if (scale_b == 0) 0 else (expr_mod.checkedMul(b.terms[ib].coeff, scale_b) orelse return error.Overflow);
                const nc = expr_mod.checkedAdd(pa, pb) orelse return error.Overflow;
                if (nc != 0) try list.append(allocator, .{ .var_id = vid, .coeff = nc });
                ia += 1;
                ib += 1;
            }
        }
        const slice: []LinearTerm = if (list.items.len > 0) try list.toOwnedSlice(allocator) else blk: {
            list.deinit(allocator);
            break :blk &.{};
        };
        return .{ .terms = slice, .constant = c_tot };
    }

    /// Removes `var_id` from `self`, returning `(coeff_of_var, rest_without_var)`.
    pub fn splitVar(self: LinearExpr, allocator: Allocator, var_id: u32) Allocator.Error!struct { coeff: i128, rest: LinearExpr } {
        const c = self.coeffOf(var_id);
        if (c == 0) {
            return .{ .coeff = 0, .rest = try self.clone(allocator) };
        }
        if (self.terms.len == 1) {
            return .{ .coeff = c, .rest = constantOnly(self.constant) };
        }
        const out_terms = try allocator.alloc(LinearTerm, self.terms.len - 1);
        var k: usize = 0;
        for (self.terms) |t| {
            if (t.var_id == var_id) continue;
            out_terms[k] = t;
            k += 1;
        }
        return .{ .coeff = c, .rest = .{ .terms = out_terms, .constant = self.constant } };
    }
};

fn absU128(x: i128) u128 {
    if (x == std.math.minInt(i128)) return (@as(u128, 1) << 127);
    return if (x < 0) @intCast(-x) else @intCast(x);
}

fn gcdU128(a: u128, b: u128) u128 {
    if (a == 0) return b;
    if (b == 0) return a;
    return std.math.gcd(a, b);
}

fn lcmI128Pos(a: i128, b: i128) QeError!i128 {
    std.debug.assert(a > 0 and b > 0);
    const ua: u128 = @intCast(a);
    const ub: u128 = @intCast(b);
    const g = gcdU128(ua, ub);
    const prod = std.math.mul(u128, ua / g, ub) catch return error.Overflow;
    if (prod > @as(u128, @intCast(std.math.maxInt(i128)))) return error.Overflow;
    return @intCast(prod);
}

pub const QeFormulaId = u32;

pub const QeNode = union(enum) {
    true_,
    false_,
    /// Integer inequality `expr <= 0` (GCD-normalized & floor-tightened!).
    lia_le: LinearExpr,
    /// Integer divisibility `divisor | expr` (`divisor >= 2`, reduced mod `divisor` & GCD-simplified!).
    lia_div: struct {
        divisor: i128,
        expr: LinearExpr,
    },
    /// Real inequality `expr < 0` (`strict = true`) or `expr <= 0` (`strict = false`).
    lra_le: struct {
        strict: bool,
        expr: LinearExpr,
    },
    not: QeFormulaId,
    and_: []QeFormulaId,
    or_: []QeFormulaId,
    exists: struct {
        domain: Domain,
        vars: []u32,
        body: QeFormulaId,
    },
};

pub const QeArena = struct {
    pub const id_true: QeFormulaId = 0;
    pub const id_false: QeFormulaId = 1;

    allocator: Allocator,
    nodes: std.ArrayList(QeNode) = .empty,
    enable_gauss_eq: bool = true,
    expansion_steps: usize = 0,
    max_expansion_steps: usize = 200_000,

    pub fn init(allocator: Allocator) Allocator.Error!QeArena {
        var self: QeArena = .{ .allocator = allocator };
        errdefer self.deinit();
        try self.nodes.append(allocator, .true_);
        try self.nodes.append(allocator, .false_);
        return self;
    }

    pub fn deinit(self: *QeArena) void {
        for (self.nodes.items) |*nd| {
            switch (nd.*) {
                .true_, .false_, .not => {},
                .lia_le => |*e| e.deinit(self.allocator),
                .lia_div => |*d| d.expr.deinit(self.allocator),
                .lra_le => |*r| r.expr.deinit(self.allocator),
                .and_, .or_ => |ch| if (ch.len > 0) self.allocator.free(ch),
                .exists => |ex| if (ex.vars.len > 0) self.allocator.free(ex.vars),
            }
        }
        self.nodes.deinit(self.allocator);
    }

    fn allocNode(self: *QeArena, node: QeNode) Allocator.Error!QeFormulaId {
        const id: QeFormulaId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, node);
        return id;
    }

    /// Builds canonical `expr <= 0` over integers (`2x - 1 <= 0` tightens to `x <= 0`!).
    pub fn mkLiaLeOwned(self: *QeArena, expr_in: LinearExpr) QeError!QeFormulaId {
        var e = expr_in;
        errdefer e.deinit(self.allocator);
        if (e.terms.len == 0) {
            const c = e.constant;
            e.deinit(self.allocator);
            return if (c <= 0) id_true else id_false;
        }
        var g: u128 = 0;
        for (e.terms) |t| g = gcdU128(g, absU128(t.coeff));
        if (g > 1) {
            if (g > @as(u128, @intCast(std.math.maxInt(i128)))) return error.Overflow;
            const gi: i128 = @intCast(g);
            for (e.terms) |*t| t.coeff = @divExact(t.coeff, gi);
            // `sum(a_i x_i) <= -c` <=> `sum((a_i/g) x_i) <= floor((-c) / g)`:
            const neg_c = expr_mod.checkedSub(0, e.constant) orelse return error.Overflow;
            const rhs_floor = @divFloor(neg_c, gi);
            e.constant = expr_mod.checkedSub(0, rhs_floor) orelse return error.Overflow;
        }
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .lia_le and LinearExpr.eql(nd.lia_le, e)) {
                e.deinit(self.allocator);
                return @intCast(idx);
            }
        }
        return self.allocNode(.{ .lia_le = e });
    }

    pub fn mkLiaLe(self: *QeArena, expr: LinearExpr) QeError!QeFormulaId {
        return self.mkLiaLeOwned(try expr.clone(self.allocator));
    }

    pub fn mkLiaEq(self: *QeArena, expr: LinearExpr) QeError!QeFormulaId {
        const le_pos = try self.mkLiaLe(expr);
        var neg_e = try LinearExpr.combine(self.allocator, expr, -1, LinearExpr.constantOnly(0), 0, 0);
        const le_neg = self.mkLiaLeOwned(neg_e) catch |err| {
            _ = &neg_e;
            return err;
        };
        return self.mkAnd(&.{ le_pos, le_neg });
    }

    /// Builds canonical `divisor | expr` (`divisor != 0`).
    pub fn mkLiaDivOwned(self: *QeArena, raw_div: i128, expr_in: LinearExpr) QeError!QeFormulaId {
        var e = expr_in;
        errdefer e.deinit(self.allocator);
        if (raw_div == 0) {
            defer e.deinit(self.allocator);
            return self.mkLiaEq(e);
        }
        const ud = absU128(raw_div);
        if (ud > @as(u128, @intCast(std.math.maxInt(i128)))) return error.Overflow;
        var d: i128 = @intCast(ud);
        if (d == 1) {
            e.deinit(self.allocator);
            return id_true;
        }

        // Reduce coefficients & constant modulo `d` into `[0, d - 1]`:
        var kept: std.ArrayList(LinearTerm) = .empty;
        errdefer kept.deinit(self.allocator);
        for (e.terms) |t| {
            const r = @mod(t.coeff, d);
            if (r != 0) try kept.append(self.allocator, .{ .var_id = t.var_id, .coeff = r });
        }
        var c_mod = @mod(e.constant, d);
        e.deinit(self.allocator);

        if (kept.items.len == 0) {
            kept.deinit(self.allocator);
            return if (c_mod == 0) id_true else id_false;
        }

        // GCD check across `(d, coeffs...)`:
        var g: u128 = @intCast(d);
        for (kept.items) |t| g = gcdU128(g, @intCast(t.coeff));
        if (g > 1) {
            const gi: i128 = @intCast(g);
            if (@mod(c_mod, gi) != 0) {
                kept.deinit(self.allocator);
                return id_false;
            }
            d = @divExact(d, gi);
            c_mod = @divExact(c_mod, gi);
            for (kept.items) |*t| t.coeff = @divExact(t.coeff, gi);
            if (d <= 1) {
                kept.deinit(self.allocator);
                return id_true;
            }
        }

        const slice = try kept.toOwnedSlice(self.allocator);
        var canon_e: LinearExpr = .{ .terms = slice, .constant = c_mod };
        errdefer canon_e.deinit(self.allocator);

        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .lia_div and nd.lia_div.divisor == d and LinearExpr.eql(nd.lia_div.expr, canon_e)) {
                canon_e.deinit(self.allocator);
                return @intCast(idx);
            }
        }
        return self.allocNode(.{ .lia_div = .{ .divisor = d, .expr = canon_e } });
    }

    pub fn mkLiaDiv(self: *QeArena, raw_div: i128, expr: LinearExpr) QeError!QeFormulaId {
        return self.mkLiaDivOwned(raw_div, try expr.clone(self.allocator));
    }

    /// Builds canonical `expr < 0` (`strict = true`) or `expr <= 0` (`strict = false`) over reals.
    pub fn mkLraLeOwned(self: *QeArena, strict: bool, expr_in: LinearExpr) QeError!QeFormulaId {
        var e = expr_in;
        errdefer e.deinit(self.allocator);
        if (e.terms.len == 0) {
            const c = e.constant;
            e.deinit(self.allocator);
            const ok = if (strict) (c < 0) else (c <= 0);
            return if (ok) id_true else id_false;
        }
        var g: u128 = absU128(e.constant);
        for (e.terms) |t| g = gcdU128(g, absU128(t.coeff));
        if (g > 1 and g <= @as(u128, @intCast(std.math.maxInt(i128)))) {
            const gi: i128 = @intCast(g);
            for (e.terms) |*t| t.coeff = @divExact(t.coeff, gi);
            e.constant = @divExact(e.constant, gi);
        }
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .lra_le and nd.lra_le.strict == strict and LinearExpr.eql(nd.lra_le.expr, e)) {
                e.deinit(self.allocator);
                return @intCast(idx);
            }
        }
        return self.allocNode(.{ .lra_le = .{ .strict = strict, .expr = e } });
    }

    pub fn mkLraLe(self: *QeArena, strict: bool, expr: LinearExpr) QeError!QeFormulaId {
        return self.mkLraLeOwned(strict, try expr.clone(self.allocator));
    }

    pub fn mkNot(self: *QeArena, child: QeFormulaId) QeError!QeFormulaId {
        if (child == id_true) return id_false;
        if (child == id_false) return id_true;
        switch (self.nodes.items[child]) {
            .not => |inner| return inner,
            .lia_le => |e| {
                // `!(e <= 0)` <=> `e >= 1` <=> `-e + 1 <= 0`!
                const neg_p1 = try LinearExpr.combine(self.allocator, e, -1, LinearExpr.constantOnly(0), 0, 1);
                return self.mkLiaLeOwned(neg_p1);
            },
            .lra_le => |r| {
                // `!(e <= 0)` <=> `-e < 0`; `!(e < 0)` <=> `-e <= 0`!
                const neg_e = try LinearExpr.combine(self.allocator, r.expr, -1, LinearExpr.constantOnly(0), 0, 0);
                return self.mkLraLeOwned(!r.strict, neg_e);
            },
            else => {},
        }
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .not and nd.not == child) return @intCast(idx);
        }
        return self.allocNode(.{ .not = child });
    }

    pub fn mkAnd(self: *QeArena, children: []const QeFormulaId) QeError!QeFormulaId {
        var flat: std.ArrayList(QeFormulaId) = .empty;
        errdefer flat.deinit(self.allocator);
        for (children) |c| {
            if (c == id_false) {
                flat.deinit(self.allocator);
                return id_false;
            }
            if (c == id_true) continue;
            if (self.nodes.items[c] == .and_) {
                try flat.appendSlice(self.allocator, self.nodes.items[c].and_);
            } else {
                try flat.append(self.allocator, c);
            }
        }
        if (flat.items.len == 0) {
            flat.deinit(self.allocator);
            return id_true;
        }
        std.mem.sort(QeFormulaId, flat.items, {}, std.sort.asc(QeFormulaId));

        // Deduplicate & check complementary `x` and `not(x)`:
        var w: usize = 0;
        for (flat.items) |id| {
            if (w > 0 and flat.items[w - 1] == id) continue;
            flat.items[w] = id;
            w += 1;
        }
        flat.shrinkRetainingCapacity(w);

        for (flat.items) |id| {
            if (self.nodes.items[id] == .not) {
                const neg_target = self.nodes.items[id].not;
                if (std.sort.binarySearch(QeFormulaId, flat.items, neg_target, struct {
                    fn cmp(ctx: QeFormulaId, item: QeFormulaId) std.math.Order {
                        return std.math.order(ctx, item);
                    }
                }.cmp) != null) {
                    flat.deinit(self.allocator);
                    return id_false;
                }
            }
        }

        // Single-variable `lia_le` bound subsumption & feasibility check (`x >= 5 /\ x <= 3 -> false_`):
        for (flat.items, 0..) |id_a, i| {
            if (id_a == id_true) continue;
            const na = self.nodes.items[id_a];
            if (na != .lia_le or na.lia_le.terms.len != 1) continue;
            const va = na.lia_le.terms[0].var_id;
            const ca = na.lia_le.terms[0].coeff; // +1 (`x + c <= 0`, `x <= -c`) or -1 (`-x + c <= 0`, `x >= c`)
            for ((i + 1)..flat.items.len) |j| {
                const id_b = flat.items[j];
                if (id_b == id_true) continue;
                const nb = self.nodes.items[id_b];
                if (nb != .lia_le or nb.lia_le.terms.len != 1) continue;
                if (nb.lia_le.terms[0].var_id != va) continue;
                const cb = nb.lia_le.terms[0].coeff;
                if (ca == cb) {
                    // Same direction: keep the tighter (larger `constant` in `±x + constant <= 0`)!
                    if (na.lia_le.constant >= nb.lia_le.constant) {
                        flat.items[j] = id_true;
                    } else {
                        flat.items[i] = id_true;
                        break;
                    }
                } else if ((ca == 1 and cb == -1) or (ca == -1 and cb == 1)) {
                    // `(x + c_hi <= 0)` => `x <= -c_hi`; `(-x + c_lo <= 0)` => `x >= c_lo`.
                    // Contradiction iff `c_lo > -c_hi` <=> `c_lo + c_hi > 0`!
                    if (expr_mod.checkedAdd(na.lia_le.constant, nb.lia_le.constant)) |sum_c| {
                        if (sum_c > 0) {
                            flat.deinit(self.allocator);
                            return id_false;
                        }
                    }
                }
            }
        }

        var w2: usize = 0;
        for (flat.items) |id| {
            if (id == id_true) continue;
            flat.items[w2] = id;
            w2 += 1;
        }
        flat.shrinkRetainingCapacity(w2);

        if (flat.items.len == 0) {
            flat.deinit(self.allocator);
            return id_true;
        }
        if (flat.items.len == 1) {
            const only = flat.items[0];
            flat.deinit(self.allocator);
            return only;
        }

        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .and_ and std.mem.eql(QeFormulaId, nd.and_, flat.items)) {
                flat.deinit(self.allocator);
                return @intCast(idx);
            }
        }
        const slice = try flat.toOwnedSlice(self.allocator);
        return self.allocNode(.{ .and_ = slice });
    }

    pub fn mkOr(self: *QeArena, children: []const QeFormulaId) QeError!QeFormulaId {
        var flat: std.ArrayList(QeFormulaId) = .empty;
        errdefer flat.deinit(self.allocator);
        for (children) |c| {
            if (c == id_true) {
                flat.deinit(self.allocator);
                return id_true;
            }
            if (c == id_false) continue;
            if (self.nodes.items[c] == .or_) {
                try flat.appendSlice(self.allocator, self.nodes.items[c].or_);
            } else {
                try flat.append(self.allocator, c);
            }
        }
        if (flat.items.len == 0) {
            flat.deinit(self.allocator);
            return id_false;
        }
        std.mem.sort(QeFormulaId, flat.items, {}, std.sort.asc(QeFormulaId));

        var w: usize = 0;
        for (flat.items) |id| {
            if (w > 0 and flat.items[w - 1] == id) continue;
            flat.items[w] = id;
            w += 1;
        }
        flat.shrinkRetainingCapacity(w);

        for (flat.items) |id| {
            if (self.nodes.items[id] == .not) {
                const neg_target = self.nodes.items[id].not;
                if (std.sort.binarySearch(QeFormulaId, flat.items, neg_target, struct {
                    fn cmp(ctx: QeFormulaId, item: QeFormulaId) std.math.Order {
                        return std.math.order(ctx, item);
                    }
                }.cmp) != null) {
                    flat.deinit(self.allocator);
                    return id_true;
                }
            }
        }

        if (flat.items.len == 1) {
            const only = flat.items[0];
            flat.deinit(self.allocator);
            return only;
        }

        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .or_ and std.mem.eql(QeFormulaId, nd.or_, flat.items)) {
                flat.deinit(self.allocator);
                return @intCast(idx);
            }
        }
        const slice = try flat.toOwnedSlice(self.allocator);
        return self.allocNode(.{ .or_ = slice });
    }

    pub fn mkExists(self: *QeArena, domain: Domain, vars: []const u32, body: QeFormulaId) QeError!QeFormulaId {
        if (vars.len == 0 or body == id_true or body == id_false) return body;
        const vcopy = try self.allocator.dupe(u32, vars);
        errdefer self.allocator.free(vcopy);
        return self.allocNode(.{ .exists = .{ .domain = domain, .vars = vcopy, .body = body } });
    }

    pub fn mkForall(self: *QeArena, domain: Domain, vars: []const u32, body: QeFormulaId) QeError!QeFormulaId {
        if (vars.len == 0) return body;
        const neg_body = try self.mkNot(body);
        const ex = try self.mkExists(domain, vars, neg_body);
        return self.mkNot(ex);
    }

    pub fn mentionsVar(self: *const QeArena, fid: QeFormulaId, var_id: u32) bool {
        return switch (self.nodes.items[fid]) {
            .true_, .false_ => false,
            .lia_le => |e| e.mentionsVar(var_id),
            .lia_div => |d| d.expr.mentionsVar(var_id),
            .lra_le => |r| r.expr.mentionsVar(var_id),
            .not => |c| self.mentionsVar(c, var_id),
            .and_, .or_ => |ch| blk: {
                for (ch) |c| if (self.mentionsVar(c, var_id)) break :blk true;
                break :blk false;
            },
            .exists => |ex| blk: {
                for (ex.vars) |bv| if (bv == var_id) break :blk false;
                break :blk self.mentionsVar(ex.body, var_id);
            },
        };
    }

    /// Eliminates ALL quantifiers (`exists` and `forall`) bottom-up, returning an equivalent
    /// quantifier-free `QeFormulaId`!
    pub fn eliminateAll(self: *QeArena, root: QeFormulaId) QeError!QeFormulaId {
        switch (self.nodes.items[root]) {
            .true_, .false_, .lia_le, .lia_div, .lra_le => return root,
            .not => |c| {
                const ec = try self.eliminateAll(c);
                return self.mkNot(ec);
            },
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[root].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.eliminateAll(ch);
                return self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[root].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.eliminateAll(ch);
                return self.mkOr(mapped);
            },
            .exists => {
                const dom = self.nodes.items[root].exists.domain;
                const vars = try self.allocator.dupe(u32, self.nodes.items[root].exists.vars);
                defer self.allocator.free(vars);
                const body = self.nodes.items[root].exists.body;

                var cur = try self.eliminateAll(body);
                if (dom == .int and vars.len > 1) {
                    cur = try self.toLiaPositiveNnf(cur, false);
                    var rem_len: usize = vars.len;
                    while (rem_len > 0) {
                        var best_idx: usize = rem_len - 1;
                        var best_eq_coeff: u128 = 0;
                        if (self.nodes.items[cur] == .and_) {
                            const ch = self.nodes.items[cur].and_;
                            for (0..rem_len) |vi| {
                                const cand_v = vars[vi];
                                const eq_c = try self.maxEquationCoeffInConj(ch, cand_v);
                                if (eq_c > best_eq_coeff) {
                                    best_eq_coeff = eq_c;
                                    best_idx = vi;
                                }
                            }
                        }
                        const chosen_v = vars[best_idx];
                        vars[best_idx] = vars[rem_len - 1];
                        rem_len -= 1;
                        cur = try self.eliminateOneLiaNnf(chosen_v, cur);
                    }
                    return cur;
                }
                // Eliminate from innermost to outermost bound variable:
                var k: usize = vars.len;
                while (k > 0) {
                    k -= 1;
                    cur = switch (dom) {
                        .int => try self.eliminateOneLia(vars[k], cur),
                        .real => try self.eliminateOneLra(vars[k], cur),
                    };
                }
                return cur;
            },
        }
    }

    // -----------------------------------------------------------------------
    // 1. Presburger `LIA` Positive NNF + Gauss Equality + Dual Cooper Engine
    // -----------------------------------------------------------------------

    fn toLiaPositiveNnf(self: *QeArena, fid: QeFormulaId, negated: bool) QeError!QeFormulaId {
        switch (self.nodes.items[fid]) {
            .true_ => return if (negated) id_false else id_true,
            .false_ => return if (negated) id_true else id_false,
            .not => |c| return self.toLiaPositiveNnf(c, !negated),
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.toLiaPositiveNnf(ch, negated);
                return if (negated) self.mkOr(mapped) else self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.toLiaPositiveNnf(ch, negated);
                return if (negated) self.mkAnd(mapped) else self.mkOr(mapped);
            },
            .lia_le => |e| {
                if (!negated) return fid;
                const neg_p1 = try LinearExpr.combine(self.allocator, e, -1, LinearExpr.constantOnly(0), 0, 1);
                return self.mkLiaLeOwned(neg_p1);
            },
            .lia_div => {
                if (!negated) return fid;
                const d = self.nodes.items[fid].lia_div.divisor;
                if (d > 4096) return error.ExpansionLimitExceeded;
                var orig_e = try self.nodes.items[fid].lia_div.expr.clone(self.allocator);
                defer orig_e.deinit(self.allocator);

                var disj: std.ArrayList(QeFormulaId) = .empty;
                defer disj.deinit(self.allocator);
                var r: i128 = 1;
                while (r < d) : (r += 1) {
                    const shifted = try LinearExpr.combine(self.allocator, orig_e, 1, LinearExpr.constantOnly(0), 0, -r);
                    try disj.append(self.allocator, try self.mkLiaDivOwned(d, shifted));
                }
                return self.mkOr(disj.items);
            },
            .lra_le, .exists => return error.UnsupportedQuantifierDomain,
        }
    }

    /// Substitutes rational expression `x = tau / denom` (`denom > 0`) into a positive NNF LIA formula!
    fn substLiaRational(
        self: *QeArena,
        fid: QeFormulaId,
        var_id: u32,
        tau: LinearExpr,
        denom: i128,
    ) QeError!QeFormulaId {
        std.debug.assert(denom > 0);
        if (!self.mentionsVar(fid, var_id)) return fid;
        switch (self.nodes.items[fid]) {
            .true_, .false_ => return fid,
            .lia_le => {
                var sp = try self.nodes.items[fid].lia_le.splitVar(self.allocator, var_id);
                defer sp.rest.deinit(self.allocator);
                // `sp.coeff * (tau / denom) + sp.rest <= 0` <=> `sp.coeff * tau + denom * sp.rest <= 0`!
                const comb = try LinearExpr.combine(self.allocator, tau, sp.coeff, sp.rest, denom, 0);
                return self.mkLiaLeOwned(comb);
            },
            .lia_div => {
                const d = self.nodes.items[fid].lia_div.divisor;
                var sp = try self.nodes.items[fid].lia_div.expr.splitVar(self.allocator, var_id);
                defer sp.rest.deinit(self.allocator);
                // `d | (sp.coeff * (tau / denom) + sp.rest)` <=> `(d * denom) | (sp.coeff * tau + denom * sp.rest)`!
                const new_d = expr_mod.checkedMul(d, denom) orelse return error.Overflow;
                const comb = try LinearExpr.combine(self.allocator, tau, sp.coeff, sp.rest, denom, 0);
                return self.mkLiaDivOwned(new_d, comb);
            },
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.substLiaRational(ch, var_id, tau, denom);
                return self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.substLiaRational(ch, var_id, tau, denom);
                return self.mkOr(mapped);
            },
            else => unreachable,
        }
    }

    fn collectLiaCoeffLcm(self: *const QeArena, fid: QeFormulaId, var_id: u32, acc: *i128) QeError!void {
        switch (self.nodes.items[fid]) {
            .true_, .false_ => {},
            .lia_le => |e| {
                const c = e.coeffOf(var_id);
                if (c != 0) {
                    const ac = absU128(c);
                    if (ac > @as(u128, @intCast(std.math.maxInt(i128)))) return error.Overflow;
                    acc.* = try lcmI128Pos(acc.*, @intCast(ac));
                }
            },
            // Note: `lia_div` (`d | (c*x + R)`) is periodic in `x` without requiring `|c| == 1`,
            // so Cooper's `lcm_scale` is taken strictly over `lia_le` inequalities!
            .lia_div => {},
            .and_, .or_ => |ch| {
                for (ch) |child| try self.collectLiaCoeffLcm(child, var_id, acc);
            },
            else => unreachable,
        }
    }

    /// Rewrites `fid` under `x_prime = lcm_scale * x`, normalizing every `x` coefficient in `lia_le`
    /// to `+1` or `-1`, and scaling `lia_div` moduli accordingly.
    fn unitizeLiaVar(self: *QeArena, fid: QeFormulaId, var_id: u32, lcm_scale: i128) QeError!QeFormulaId {
        if (lcm_scale == 1 or !self.mentionsVar(fid, var_id)) return fid;
        switch (self.nodes.items[fid]) {
            .true_, .false_ => return fid,
            .lia_le => {
                var sp = try self.nodes.items[fid].lia_le.splitVar(self.allocator, var_id);
                defer sp.rest.deinit(self.allocator);
                const abs_c: i128 = if (sp.coeff < 0) -sp.coeff else sp.coeff;
                const mul_k = @divExact(lcm_scale, abs_c);
                const sign_c: i128 = if (sp.coeff < 0) -1 else 1;
                var x_term = try LinearExpr.singleVar(self.allocator, var_id, sign_c, 0);
                defer x_term.deinit(self.allocator);
                const comb = try LinearExpr.combine(self.allocator, x_term, 1, sp.rest, mul_k, 0);
                // Preserve unit `±1` coefficient on `var_id` without GCD-dividing back down?
                // Wait: `gcd(|sign_c|, ...)` IS `1` because `|sign_c| == 1`! So `mkLiaLeOwned` keeps `±1`!
                return self.mkLiaLeOwned(comb);
            },
            .lia_div => {
                // With `x_prime = lcm_scale * x`: `d | (c*x + rest)` <=> `(d * lcm_scale) | (c*x_prime + lcm_scale*rest)`!
                const d = self.nodes.items[fid].lia_div.divisor;
                var sp = try self.nodes.items[fid].lia_div.expr.splitVar(self.allocator, var_id);
                defer sp.rest.deinit(self.allocator);
                const new_d = expr_mod.checkedMul(d, lcm_scale) orelse return error.Overflow;
                var x_term = try LinearExpr.singleVar(self.allocator, var_id, sp.coeff, 0);
                defer x_term.deinit(self.allocator);
                const comb = try LinearExpr.combine(self.allocator, x_term, 1, sp.rest, lcm_scale, 0);
                return self.mkLiaDivOwned(new_d, comb);
            },
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.unitizeLiaVar(ch, var_id, lcm_scale);
                return self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.unitizeLiaVar(ch, var_id, lcm_scale);
                return self.mkOr(mapped);
            },
            else => unreachable,
        }
    }

    fn collectUnitBoundsAndDivLcm(
        self: *const QeArena,
        fid: QeFormulaId,
        var_id: u32,
        lowers: *std.ArrayList(LinearExpr),
        uppers: *std.ArrayList(LinearExpr),
        div_lcm: *i128,
    ) QeError!void {
        switch (self.nodes.items[fid]) {
            .true_, .false_ => {},
            .lia_le => |e| {
                const c = e.coeffOf(var_id);
                if (c == -1) {
                    // `-x + beta <= 0` <=> `x >= beta`!
                    var sp = try e.splitVar(self.allocator, var_id);
                    var already = false;
                    for (lowers.items) |ex| {
                        if (LinearExpr.eql(ex, sp.rest)) {
                            already = true;
                            break;
                        }
                    }
                    if (already) {
                        sp.rest.deinit(self.allocator);
                    } else {
                        errdefer sp.rest.deinit(self.allocator);
                        try lowers.append(self.allocator, sp.rest);
                    }
                } else if (c == 1) {
                    // `x + neg_alpha <= 0` <=> `x <= -neg_alpha`!
                    var sp = try e.splitVar(self.allocator, var_id);
                    defer sp.rest.deinit(self.allocator);
                    var alpha = try LinearExpr.combine(self.allocator, sp.rest, -1, LinearExpr.constantOnly(0), 0, 0);
                    var already = false;
                    for (uppers.items) |ex| {
                        if (LinearExpr.eql(ex, alpha)) {
                            already = true;
                            break;
                        }
                    }
                    if (already) {
                        alpha.deinit(self.allocator);
                    } else {
                        errdefer alpha.deinit(self.allocator);
                        try uppers.append(self.allocator, alpha);
                    }
                }
            },
            .lia_div => |d| {
                const c = d.expr.coeffOf(var_id);
                if (c != 0) {
                    const g = gcdU128(@intCast(d.divisor), absU128(c));
                    const period: i128 = @divExact(d.divisor, @as(i128, @intCast(g)));
                    if (period > 1) div_lcm.* = try lcmI128Pos(div_lcm.*, period);
                }
            },
            .and_, .or_ => |ch| {
                for (ch) |child| try self.collectUnitBoundsAndDivLcm(child, var_id, lowers, uppers, div_lcm);
            },
            else => unreachable,
        }
    }

    /// Evaluates $\Phi_{-\infty}(j)$ (`is_minus_inf = true`) or $\Phi_{+\infty}(j)$ (`is_minus_inf = false`).
    fn evalLiaAtInfinity(self: *QeArena, fid: QeFormulaId, var_id: u32, is_minus_inf: bool, j_val: i128) QeError!QeFormulaId {
        if (!self.mentionsVar(fid, var_id)) return fid;
        switch (self.nodes.items[fid]) {
            .true_, .false_ => return fid,
            .lia_le => |e| {
                const c = e.coeffOf(var_id);
                if (c == 0) return fid;
                // At `-oo`: `c * (-oo) <= ...` is `true` iff `c > 0`, `false` iff `c < 0`!
                //Wait: check `-x + beta <= 0` (`x >= beta`, `c == -1`) at `x -> -oo`!
                // At `x -> -oo`, `x >= beta` (`c == -1`) is **FALSE** and `x <= alpha` (`c == +1`) is **TRUE**!!
                if (is_minus_inf) {
                    return if (c > 0) id_true else id_false;
                } else {
                    // At `+oo`: `x <= alpha` (`c == +1`) is **FALSE**, `x >= beta` (`c == -1`) is **TRUE**!
                    return if (c < 0) id_true else id_false;
                }
            },
            .lia_div => {
                const j_expr = LinearExpr.constantOnly(j_val);
                return self.substLiaRational(fid, var_id, j_expr, 1);
            },
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.evalLiaAtInfinity(ch, var_id, is_minus_inf, j_val);
                return self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.evalLiaAtInfinity(ch, var_id, is_minus_inf, j_val);
                return self.mkOr(mapped);
            },
            else => unreachable,
        }
    }

    fn maxEquationCoeffInConj(self: *QeArena, ch: []const QeFormulaId, var_id: u32) QeError!u128 {
        var best: u128 = 0;
        for (ch, 0..) |id_a, i| {
            const na = self.nodes.items[id_a];
            if (na != .lia_le) continue;
            const ca = na.lia_le.coeffOf(var_id);
            if (ca == 0) continue;
            const abs_ca = absU128(ca);
            if (abs_ca <= best) continue;
            for ((i + 1)..ch.len) |j| {
                const nb = self.nodes.items[ch[j]];
                if (nb != .lia_le) continue;
                var sum_ab = try LinearExpr.combine(self.allocator, na.lia_le, 1, nb.lia_le, 1, 0);
                const is_eq = (sum_ab.terms.len == 0 and sum_ab.constant == 0);
                sum_ab.deinit(self.allocator);
                if (is_eq) {
                    best = abs_ca;
                    break;
                }
            }
        }
        return best;
    }

    pub fn eliminateOneLia(self: *QeArena, var_id: u32, body_in: QeFormulaId) QeError!QeFormulaId {
        const nnf = try self.toLiaPositiveNnf(body_in, false);
        return self.eliminateOneLiaNnf(var_id, nnf);
    }

    fn eliminateOneLiaNnf(self: *QeArena, var_id: u32, phi: QeFormulaId) QeError!QeFormulaId {
        if (!self.mentionsVar(phi, var_id)) return phi;

        // 1. Distribute `exists x` across top-level disjunctions:
        if (self.nodes.items[phi] == .or_) {
            const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[phi].or_);
            defer self.allocator.free(orig);
            var disj: std.ArrayList(QeFormulaId) = .empty;
            defer disj.deinit(self.allocator);
            for (orig) |branch| {
                const eb = try self.eliminateOneLiaNnf(var_id, branch);
                if (eb == id_true) return id_true;
                if (eb != id_false) try disj.append(self.allocator, eb);
            }
            return self.mkOr(disj.items);
        }

        // 2. Pull `var_id`-free conjuncts outside & check Gauss–Presburger Equality Fast-Path!
        if (self.nodes.items[phi] == .and_) {
            const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[phi].and_);
            defer self.allocator.free(orig);

            var indep: std.ArrayList(QeFormulaId) = .empty;
            defer indep.deinit(self.allocator);
            var dep: std.ArrayList(QeFormulaId) = .empty;
            defer dep.deinit(self.allocator);

            for (orig) |ch| {
                if (self.mentionsVar(ch, var_id)) {
                    try dep.append(self.allocator, ch);
                } else {
                    try indep.append(self.allocator, ch);
                }
            }
            if (indep.items.len > 0) {
                const dep_conj = try self.mkAnd(dep.items);
                const proj_dep = try self.eliminateOneLiaNnf(var_id, dep_conj);
                try indep.append(self.allocator, proj_dep);
                return self.mkAnd(indep.items);
            }

            // Scan `dep` for opposing inequality pair `(a*x + rest <= 0)` and `(-a*x - rest <= 0)` (`a*x == -rest`):
            if (self.enable_gauss_eq) {
                for (dep.items, 0..) |id_a, i| {
                    const na = self.nodes.items[id_a];
                    if (na != .lia_le) continue;
                    const ca = na.lia_le.coeffOf(var_id);
                    if (ca == 0) continue;
                    for ((i + 1)..dep.items.len) |j| {
                        const id_b = dep.items[j];
                        const nb = self.nodes.items[id_b];
                        if (nb != .lia_le) continue;
                        // Check `na.lia_le + nb.lia_le == 0`:
                        var sum_ab = try LinearExpr.combine(self.allocator, na.lia_le, 1, nb.lia_le, 1, 0);
                        const is_eq = (sum_ab.terms.len == 0 and sum_ab.constant == 0);
                        sum_ab.deinit(self.allocator);
                        if (is_eq) {
                            // Exact equation `pos_a * x = tau`!
                            const pos_id = if (ca > 0) id_a else id_b;
                            var sp = try self.nodes.items[pos_id].lia_le.splitVar(self.allocator, var_id);
                            defer sp.rest.deinit(self.allocator);
                            const denom = sp.coeff; // > 0
                            var tau = try LinearExpr.combine(self.allocator, sp.rest, -1, LinearExpr.constantOnly(0), 0, 0);
                            defer tau.deinit(self.allocator);

                            var out_conj: std.ArrayList(QeFormulaId) = .empty;
                            defer out_conj.deinit(self.allocator);
                            if (denom > 1) {
                                try out_conj.append(self.allocator, try self.mkLiaDiv(denom, tau));
                            }
                            for (dep.items, 0..) |ch, k| {
                                if (k == i or k == j) continue;
                                try out_conj.append(self.allocator, try self.substLiaRational(ch, var_id, tau, denom));
                            }
                            return self.mkAnd(out_conj.items);
                        }
                    }
                }
            }
        }

        // 3. General Dual Cooper NNF Elimination:
        var lcm_scale: i128 = 1;
        try self.collectLiaCoeffLcm(phi, var_id, &lcm_scale);

        var unit_phi = try self.unitizeLiaVar(phi, var_id, lcm_scale);
        if (lcm_scale > 1) {
            var x_only = try LinearExpr.singleVar(self.allocator, var_id, 1, 0);
            const div_atom = try self.mkLiaDivOwned(lcm_scale, x_only);
            _ = &x_only;
            unit_phi = try self.mkAnd(&.{ unit_phi, div_atom });
        }

        var lowers: std.ArrayList(LinearExpr) = .empty;
        defer {
            for (lowers.items) |*le| le.deinit(self.allocator);
            lowers.deinit(self.allocator);
        }
        var uppers: std.ArrayList(LinearExpr) = .empty;
        defer {
            for (uppers.items) |*ue| ue.deinit(self.allocator);
            uppers.deinit(self.allocator);
        }
        var div_lcm: i128 = 1;
        try self.collectUnitBoundsAndDivLcm(unit_phi, var_id, &lowers, &uppers, &div_lcm);

        const use_minus_inf = (lowers.items.len <= uppers.items.len);
        const bound_count = if (use_minus_inf) lowers.items.len else uppers.items.len;
        const est_steps = (@as(usize, 1) + bound_count) * @as(usize, @intCast(@min(div_lcm, 1_000_000)));

        // Exact Finite-Interval Collapse: if `unit_phi` is a conjunction imposing constant
        // bounds `c_lo <= x' <= c_hi` whose span `c_hi - c_lo + 1` is smaller than `est_steps`,
        // enumerate `[c_lo, c_hi]` directly without `div_lcm` padding!
        if (self.nodes.items[unit_phi] == .and_) {
            var const_lo: ?i128 = null;
            var const_hi: ?i128 = null;
            for (self.nodes.items[unit_phi].and_) |cid| {
                const cn = self.nodes.items[cid];
                if (cn != .lia_le or cn.lia_le.terms.len != 1) continue;
                if (cn.lia_le.terms[0].var_id != var_id) continue;
                if (cn.lia_le.terms[0].coeff == -1) {
                    const_lo = if (const_lo) |prev| @max(prev, cn.lia_le.constant) else cn.lia_le.constant;
                } else if (cn.lia_le.terms[0].coeff == 1) {
                    const hi_v = expr_mod.checkedSub(0, cn.lia_le.constant) orelse continue;
                    const_hi = if (const_hi) |prev| @min(prev, hi_v) else hi_v;
                }
            }
            if (const_lo != null and const_hi != null) {
                if (const_lo.? > const_hi.?) return id_false;
                if (expr_mod.checkedSub(const_hi.?, const_lo.?)) |span_m1| {
                    if (span_m1 < 4096 and @as(usize, @intCast(span_m1)) + 1 < est_steps) {
                        const span: usize = @as(usize, @intCast(span_m1)) + 1;
                        if (self.expansion_steps + span > self.max_expansion_steps) return error.ExpansionLimitExceeded;
                        self.expansion_steps += span;
                        var fin_disj: std.ArrayList(QeFormulaId) = .empty;
                        defer fin_disj.deinit(self.allocator);
                        var v_cur = const_lo.?;
                        while (v_cur <= const_hi.?) : (v_cur += 1) {
                            const pt = LinearExpr.constantOnly(v_cur);
                            const sf = try self.substLiaRational(unit_phi, var_id, pt, 1);
                            if (sf == id_true) return id_true;
                            if (sf != id_false) try fin_disj.append(self.allocator, sf);
                        }
                        return self.mkOr(fin_disj.items);
                    }
                }
            }
        }
        if (self.expansion_steps + est_steps > self.max_expansion_steps) {
            return error.ExpansionLimitExceeded;
        }
        self.expansion_steps += est_steps;

        var disj: std.ArrayList(QeFormulaId) = .empty;
        defer disj.deinit(self.allocator);

        // 3a. Infinity projection `OR_{j=0..D-1} Phi_{±oo}(±j)`:
        var j: i128 = 0;
        while (j < div_lcm) : (j += 1) {
            const j_pt = if (use_minus_inf) j else -j;
            const inf_f = try self.evalLiaAtInfinity(unit_phi, var_id, use_minus_inf, j_pt);
            if (inf_f == id_true) return id_true;
            if (inf_f != id_false) try disj.append(self.allocator, inf_f);
        }

        // 3b. Boundary offset projection `OR_{b in B} OR_{j=0..D-1} unit_phi[x' := b ± j]`:
        const chosen_bounds = if (use_minus_inf) lowers.items else uppers.items;
        for (chosen_bounds) |bnd| {
            var off: i128 = 0;
            while (off < div_lcm) : (off += 1) {
                const delta = if (use_minus_inf) off else -off;
                var test_pt = try LinearExpr.combine(self.allocator, bnd, 1, LinearExpr.constantOnly(0), 0, delta);
                defer test_pt.deinit(self.allocator);
                const sub_f = try self.substLiaRational(unit_phi, var_id, test_pt, 1);
                if (sub_f == id_true) return id_true;
                if (sub_f != id_false) try disj.append(self.allocator, sub_f);
            }
        }

        return self.mkOr(disj.items);
    }

    /// Single-Cube Model-Based Projection (`MBP`, $O(|C|)$):
    /// Given a satisfiable conjunction `cube` and integer assignment `model` (`model |= cube`),
    /// eliminates `var_id` into a **single conjunction** `proj_cube` such that `model |= proj_cube`
    /// and `proj_cube => exists var_id. cube`!
    pub fn projectLiaCube(
        self: *QeArena,
        var_id: u32,
        cube_in: QeFormulaId,
        model: []const i128,
    ) QeError!QeFormulaId {
        const nnf = try self.toLiaPositiveNnf(cube_in, false);
        if (!self.mentionsVar(nnf, var_id)) return nnf;

        var lcm_scale: i128 = 1;
        try self.collectLiaCoeffLcm(nnf, var_id, &lcm_scale);
        var unit_phi = try self.unitizeLiaVar(nnf, var_id, lcm_scale);
        if (lcm_scale > 1) {
            const x_only = try LinearExpr.singleVar(self.allocator, var_id, 1, 0);
            unit_phi = try self.mkAnd(&.{ unit_phi, try self.mkLiaDivOwned(lcm_scale, x_only) });
        }

        var lowers: std.ArrayList(LinearExpr) = .empty;
        defer {
            for (lowers.items) |*le| le.deinit(self.allocator);
            lowers.deinit(self.allocator);
        }
        var uppers: std.ArrayList(LinearExpr) = .empty;
        defer {
            for (uppers.items) |*ue| ue.deinit(self.allocator);
            uppers.deinit(self.allocator);
        }
        var div_lcm: i128 = 1;
        try self.collectUnitBoundsAndDivLcm(unit_phi, var_id, &lowers, &uppers, &div_lcm);

        const xv = if (var_id < model.len) model[var_id] else 0;
        const x_scaled = expr_mod.checkedMul(lcm_scale, xv) orelse return error.Overflow;

        if (lowers.items.len == 0) {
            const j_rem = @mod(x_scaled, div_lcm);
            return self.evalLiaAtInfinity(unit_phi, var_id, true, j_rem);
        }

        // Select the model-tightest lower bound `beta_*` maximizing `eval(beta_i, model)`:
        var best_idx: usize = 0;
        var best_val = try lowers.items[0].eval(model);
        for (lowers.items[1..], 1..) |lb, idx| {
            const v = try lb.eval(model);
            if (v > best_val) {
                best_val = v;
                best_idx = idx;
            }
        }
        const gap = expr_mod.checkedSub(x_scaled, best_val) orelse return error.Overflow;
        const j_off = @mod(gap, div_lcm);

        var witness_pt = try LinearExpr.combine(self.allocator, lowers.items[best_idx], 1, LinearExpr.constantOnly(0), 0, j_off);
        defer witness_pt.deinit(self.allocator);

        var out_lits: std.ArrayList(QeFormulaId) = .empty;
        defer out_lits.deinit(self.allocator);

        // Enforce `beta_other <= beta_*` so `beta_*` remains the maximum lower bound:
        for (lowers.items, 0..) |lb, idx| {
            if (idx == best_idx) continue;
            const diff = try LinearExpr.combine(self.allocator, lb, 1, lowers.items[best_idx], -1, 0);
            try out_lits.append(self.allocator, try self.mkLiaLeOwned(diff));
        }
        try out_lits.append(self.allocator, try self.substLiaRational(unit_phi, var_id, witness_pt, 1));
        return self.mkAnd(out_lits.items);
    }

    // -----------------------------------------------------------------------
    // 2. Real `LRA` Loos–Weispfenning Infinitesimal Virtual Substitution
    // -----------------------------------------------------------------------

    fn toLraPositiveNnf(self: *QeArena, fid: QeFormulaId, negated: bool) QeError!QeFormulaId {
        switch (self.nodes.items[fid]) {
            .true_ => return if (negated) id_false else id_true,
            .false_ => return if (negated) id_true else id_false,
            .not => |c| return self.toLraPositiveNnf(c, !negated),
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.toLraPositiveNnf(ch, negated);
                return if (negated) self.mkOr(mapped) else self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.toLraPositiveNnf(ch, negated);
                return if (negated) self.mkAnd(mapped) else self.mkOr(mapped);
            },
            .lra_le => |r| {
                if (!negated) return fid;
                const neg_e = try LinearExpr.combine(self.allocator, r.expr, -1, LinearExpr.constantOnly(0), 0, 0);
                return self.mkLraLeOwned(!r.strict, neg_e);
            },
            .lia_le => |e| {
                // Allow promoting `lia_le` (`e <= 0`) inside pure real context if needed:
                if (!negated) return self.mkLraLe(false, e);
                const neg_e = try LinearExpr.combine(self.allocator, e, -1, LinearExpr.constantOnly(0), 0, 0);
                return self.mkLraLeOwned(true, neg_e);
            },
            .lia_div, .exists => return error.UnsupportedQuantifierDomain,
        }
    }

    const LraTestPoint = struct {
        num: LinearExpr, // numerator `N` of `N / den`
        den: i128, // `> 0`
        eps_dir: i8, // `-1`, `0`, or `+1`
    };

    fn collectLraBounds(
        self: *const QeArena,
        fid: QeFormulaId,
        var_id: u32,
        lowers: *std.ArrayList(LraTestPoint),
        uppers: *std.ArrayList(LraTestPoint),
    ) QeError!void {
        switch (self.nodes.items[fid]) {
            .true_, .false_ => {},
            .lra_le => |r| {
                const c = r.expr.coeffOf(var_id);
                if (c < 0) {
                    // `c * x + rest <=/< 0` with `c = -a < 0` => `x >=/> rest / a`!
                    var sp = try r.expr.splitVar(self.allocator, var_id);
                    const a_den = -sp.coeff;
                    const eps: i8 = if (r.strict) 1 else 0;
                    var dup = false;
                    for (lowers.items) |pt| {
                        if (pt.den == a_den and pt.eps_dir == eps and LinearExpr.eql(pt.num, sp.rest)) {
                            dup = true;
                            break;
                        }
                    }
                    if (dup) {
                        sp.rest.deinit(self.allocator);
                    } else {
                        errdefer sp.rest.deinit(self.allocator);
                        try lowers.append(self.allocator, .{ .num = sp.rest, .den = a_den, .eps_dir = eps });
                    }
                } else if (c > 0) {
                    // `a * x + rest <=/< 0` with `a > 0` => `x <=/< (-rest) / a`!
                    var sp = try r.expr.splitVar(self.allocator, var_id);
                    defer sp.rest.deinit(self.allocator);
                    var neg_rest = try LinearExpr.combine(self.allocator, sp.rest, -1, LinearExpr.constantOnly(0), 0, 0);
                    const eps: i8 = if (r.strict) -1 else 0;
                    var dup = false;
                    for (uppers.items) |pt| {
                        if (pt.den == sp.coeff and pt.eps_dir == eps and LinearExpr.eql(pt.num, neg_rest)) {
                            dup = true;
                            break;
                        }
                    }
                    if (dup) {
                        neg_rest.deinit(self.allocator);
                    } else {
                        errdefer neg_rest.deinit(self.allocator);
                        try uppers.append(self.allocator, .{ .num = neg_rest, .den = sp.coeff, .eps_dir = eps });
                    }
                }
            },
            .and_, .or_ => |ch| {
                for (ch) |child| try self.collectLraBounds(child, var_id, lowers, uppers);
            },
            else => unreachable,
        }
    }

    fn evalLraAtInfinity(self: *QeArena, fid: QeFormulaId, var_id: u32, is_minus_inf: bool) QeError!QeFormulaId {
        if (!self.mentionsVar(fid, var_id)) return fid;
        switch (self.nodes.items[fid]) {
            .true_, .false_ => return fid,
            .lra_le => |r| {
                const c = r.expr.coeffOf(var_id);
                if (c == 0) return fid;
                if (is_minus_inf) {
                    return if (c > 0) id_true else id_false;
                } else {
                    return if (c < 0) id_true else id_false;
                }
            },
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.evalLraAtInfinity(ch, var_id, is_minus_inf);
                return self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.evalLraAtInfinity(ch, var_id, is_minus_inf);
                return self.mkOr(mapped);
            },
            else => unreachable,
        }
    }

    fn substLraTestPoint(self: *QeArena, fid: QeFormulaId, var_id: u32, pt: LraTestPoint) QeError!QeFormulaId {
        if (!self.mentionsVar(fid, var_id)) return fid;
        switch (self.nodes.items[fid]) {
            .true_, .false_ => return fid,
            .lra_le => {
                const orig_strict = self.nodes.items[fid].lra_le.strict;
                var sp = try self.nodes.items[fid].lra_le.expr.splitVar(self.allocator, var_id);
                defer sp.rest.deinit(self.allocator);
                const c = sp.coeff;
                const w_expr = try LinearExpr.combine(self.allocator, pt.num, c, sp.rest, pt.den, 0);
                // `W + (c * eps_dir) * eps <=/< 0`:
                const eps_sign: i128 = c * @as(i128, pt.eps_dir);
                const out_strict = if (eps_sign == 0) orig_strict else (eps_sign > 0);
                return self.mkLraLeOwned(out_strict, w_expr);
            },
            .and_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].and_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.substLraTestPoint(ch, var_id, pt);
                return self.mkAnd(mapped);
            },
            .or_ => {
                const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[fid].or_);
                defer self.allocator.free(orig);
                var mapped = try self.allocator.alloc(QeFormulaId, orig.len);
                defer self.allocator.free(mapped);
                for (orig, 0..) |ch, i| mapped[i] = try self.substLraTestPoint(ch, var_id, pt);
                return self.mkOr(mapped);
            },
            else => unreachable,
        }
    }

    pub fn eliminateOneLra(self: *QeArena, var_id: u32, body_in: QeFormulaId) QeError!QeFormulaId {
        const nnf = try self.toLraPositiveNnf(body_in, false);
        return self.eliminateOneLraNnf(var_id, nnf);
    }

    fn eliminateOneLraNnf(self: *QeArena, var_id: u32, phi: QeFormulaId) QeError!QeFormulaId {
        if (!self.mentionsVar(phi, var_id)) return phi;

        if (self.nodes.items[phi] == .or_) {
            const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[phi].or_);
            defer self.allocator.free(orig);
            var disj: std.ArrayList(QeFormulaId) = .empty;
            defer disj.deinit(self.allocator);
            for (orig) |branch| {
                const eb = try self.eliminateOneLraNnf(var_id, branch);
                if (eb == id_true) return id_true;
                if (eb != id_false) try disj.append(self.allocator, eb);
            }
            return self.mkOr(disj.items);
        }

        if (self.nodes.items[phi] == .and_) {
            const orig = try self.allocator.dupe(QeFormulaId, self.nodes.items[phi].and_);
            defer self.allocator.free(orig);

            var indep: std.ArrayList(QeFormulaId) = .empty;
            defer indep.deinit(self.allocator);
            var dep: std.ArrayList(QeFormulaId) = .empty;
            defer dep.deinit(self.allocator);

            for (orig) |ch| {
                if (self.mentionsVar(ch, var_id)) {
                    try dep.append(self.allocator, ch);
                } else {
                    try indep.append(self.allocator, ch);
                }
            }
            if (indep.items.len > 0) {
                const dep_conj = try self.mkAnd(dep.items);
                const proj_dep = try self.eliminateOneLraNnf(var_id, dep_conj);
                try indep.append(self.allocator, proj_dep);
                return self.mkAnd(indep.items);
            }

            // Gauss Equality Fast-Path (`a*x + rest <= 0` and `-a*x - rest <= 0`):
            for (dep.items, 0..) |id_a, i| {
                const na = self.nodes.items[id_a];
                if (na != .lra_le or na.lra_le.strict) continue;
                const ca = na.lra_le.expr.coeffOf(var_id);
                if (ca == 0) continue;
                for ((i + 1)..dep.items.len) |j| {
                    const id_b = dep.items[j];
                    const nb = self.nodes.items[id_b];
                    if (nb != .lra_le or nb.lra_le.strict) continue;
                    var sum_ab = try LinearExpr.combine(self.allocator, na.lra_le.expr, 1, nb.lra_le.expr, 1, 0);
                    const is_eq = (sum_ab.terms.len == 0 and sum_ab.constant == 0);
                    sum_ab.deinit(self.allocator);
                    if (is_eq) {
                        const pos_id = if (ca > 0) id_a else id_b;
                        var sp = try self.nodes.items[pos_id].lra_le.expr.splitVar(self.allocator, var_id);
                        defer sp.rest.deinit(self.allocator);
                        var tau = try LinearExpr.combine(self.allocator, sp.rest, -1, LinearExpr.constantOnly(0), 0, 0);
                        defer tau.deinit(self.allocator);
                        const pt: LraTestPoint = .{ .num = tau, .den = sp.coeff, .eps_dir = 0 };

                        var out_conj: std.ArrayList(QeFormulaId) = .empty;
                        defer out_conj.deinit(self.allocator);
                        for (dep.items, 0..) |ch, k| {
                            if (k == i or k == j) continue;
                            try out_conj.append(self.allocator, try self.substLraTestPoint(ch, var_id, pt));
                        }
                        return self.mkAnd(out_conj.items);
                    }
                }
            }
        }

        var lowers: std.ArrayList(LraTestPoint) = .empty;
        defer {
            for (lowers.items) |*pt| pt.num.deinit(self.allocator);
            lowers.deinit(self.allocator);
        }
        var uppers: std.ArrayList(LraTestPoint) = .empty;
        defer {
            for (uppers.items) |*pt| pt.num.deinit(self.allocator);
            uppers.deinit(self.allocator);
        }
        try self.collectLraBounds(phi, var_id, &lowers, &uppers);

        const use_minus_inf = (lowers.items.len <= uppers.items.len);
        const pts = if (use_minus_inf) lowers.items else uppers.items;
        if (self.expansion_steps + 1 + pts.len > self.max_expansion_steps) {
            return error.ExpansionLimitExceeded;
        }
        self.expansion_steps += 1 + pts.len;

        var disj: std.ArrayList(QeFormulaId) = .empty;
        defer disj.deinit(self.allocator);

        const inf_f = try self.evalLraAtInfinity(phi, var_id, use_minus_inf);
        if (inf_f == id_true) return id_true;
        if (inf_f != id_false) try disj.append(self.allocator, inf_f);

        for (pts) |pt| {
            const sub_f = try self.substLraTestPoint(phi, var_id, pt);
            if (sub_f == id_true) return id_true;
            if (sub_f != id_false) try disj.append(self.allocator, sub_f);
        }

        return self.mkOr(disj.items);
    }

    // -----------------------------------------------------------------------
    // 3. Canonical SMT-LIB2 Quantifier-Free Formula Serializer
    // -----------------------------------------------------------------------

    pub fn formatSmtLib(
        self: *const QeArena,
        allocator: Allocator,
        fid: QeFormulaId,
        var_names: []const []const u8,
    ) Allocator.Error![]u8 {
        var buf: std.ArrayList(u8) = .empty;
        errdefer buf.deinit(allocator);
        try self.writeNodeSmtLib(allocator, &buf, fid, var_names);
        return buf.toOwnedSlice(allocator);
    }

    fn writeI128(allocator: Allocator, buf: *std.ArrayList(u8), v: i128) Allocator.Error!void {
        var tmp: [64]u8 = undefined;
        if (v < 0) {
            try buf.appendSlice(allocator, "(- ");
            const mag = absU128(v);
            const s = std.fmt.bufPrint(&tmp, "{d}", .{mag}) catch unreachable;
            try buf.appendSlice(allocator, s);
            try buf.append(allocator, ')');
        } else {
            const s = std.fmt.bufPrint(&tmp, "{d}", .{v}) catch unreachable;
            try buf.appendSlice(allocator, s);
        }
    }

    fn writeLinearTermsOnly(
        allocator: Allocator,
        buf: *std.ArrayList(u8),
        terms: []const LinearTerm,
        var_names: []const []const u8,
    ) Allocator.Error!void {
        if (terms.len == 0) {
            try buf.append(allocator, '0');
            return;
        }
        if (terms.len > 1) {
            try buf.appendSlice(allocator, "(+");
        }
        for (terms, 0..) |t, idx| {
            if (terms.len > 1 or idx > 0) try buf.append(allocator, ' ');
            var fallback_name: [24]u8 = undefined;
            const vname = if (t.var_id < var_names.len)
                var_names[t.var_id]
            else
                (std.fmt.bufPrint(&fallback_name, "v{d}", .{t.var_id}) catch unreachable);

            if (t.coeff == 1) {
                try buf.appendSlice(allocator, vname);
            } else if (t.coeff == -1) {
                try buf.appendSlice(allocator, "(- ");
                try buf.appendSlice(allocator, vname);
                try buf.append(allocator, ')');
            } else {
                try buf.appendSlice(allocator, "(* ");
                try writeI128(allocator, buf, t.coeff);
                try buf.append(allocator, ' ');
                try buf.appendSlice(allocator, vname);
                try buf.append(allocator, ')');
            }
        }
        if (terms.len > 1) {
            try buf.append(allocator, ')');
        }
    }

    fn writeLinearExpr(
        allocator: Allocator,
        buf: *std.ArrayList(u8),
        e: LinearExpr,
        var_names: []const []const u8,
    ) Allocator.Error!void {
        if (e.terms.len == 0) {
            return writeI128(allocator, buf, e.constant);
        }
        if (e.constant == 0) {
            return writeLinearTermsOnly(allocator, buf, e.terms, var_names);
        }
        try buf.appendSlice(allocator, "(+ ");
        try writeLinearTermsOnly(allocator, buf, e.terms, var_names);
        try buf.append(allocator, ' ');
        try writeI128(allocator, buf, e.constant);
        try buf.append(allocator, ')');
    }

    fn writeNodeSmtLib(
        self: *const QeArena,
        allocator: Allocator,
        buf: *std.ArrayList(u8),
        fid: QeFormulaId,
        var_names: []const []const u8,
    ) Allocator.Error!void {
        switch (self.nodes.items[fid]) {
            .true_ => try buf.appendSlice(allocator, "true"),
            .false_ => try buf.appendSlice(allocator, "false"),
            .lia_le => |e| {
                // If single term with `-1` (`-x + c <= 0`), print readable `(>= x c)`!
                if (e.terms.len == 1 and e.terms[0].coeff == -1) {
                    var fb: [24]u8 = undefined;
                    const vn = if (e.terms[0].var_id < var_names.len)
                        var_names[e.terms[0].var_id]
                    else
                        (std.fmt.bufPrint(&fb, "v{d}", .{e.terms[0].var_id}) catch unreachable);
                    try buf.appendSlice(allocator, "(>= ");
                    try buf.appendSlice(allocator, vn);
                    try buf.append(allocator, ' ');
                    try writeI128(allocator, buf, e.constant);
                    try buf.append(allocator, ')');
                    return;
                }
                const rhs = expr_mod.checkedSub(0, e.constant) orelse 0;
                try buf.appendSlice(allocator, "(<= ");
                try writeLinearTermsOnly(allocator, buf, e.terms, var_names);
                try buf.append(allocator, ' ');
                try writeI128(allocator, buf, rhs);
                try buf.append(allocator, ')');
            },
            .lia_div => |d| {
                // Standard SMT-LIB2 Ints theory `(= (mod expr d) 0)`:
                try buf.appendSlice(allocator, "(= (mod ");
                try writeLinearExpr(allocator, buf, d.expr, var_names);
                try buf.append(allocator, ' ');
                try writeI128(allocator, buf, d.divisor);
                try buf.appendSlice(allocator, ") 0)");
            },
            .lra_le => |r| {
                const rhs = expr_mod.checkedSub(0, r.expr.constant) orelse 0;
                try buf.appendSlice(allocator, if (r.strict) "(< " else "(<= ");
                try writeLinearTermsOnly(allocator, buf, r.expr.terms, var_names);
                try buf.append(allocator, ' ');
                try writeI128(allocator, buf, rhs);
                try buf.append(allocator, ')');
            },
            .not => |c| {
                try buf.appendSlice(allocator, "(not ");
                try self.writeNodeSmtLib(allocator, buf, c, var_names);
                try buf.append(allocator, ')');
            },
            .and_ => |ch| {
                // Fuse opposing pairs `e <= 0 /\ -e <= 0` into readable `(= lhs rhs)`!
                const used = try allocator.alloc(bool, ch.len);
                defer allocator.free(used);
                @memset(used, false);

                var parts: std.ArrayList([]u8) = .empty;
                defer {
                    for (parts.items) |p| allocator.free(p);
                    parts.deinit(allocator);
                }

                for (ch, 0..) |id_a, i| {
                    if (used[i]) continue;
                    const na = self.nodes.items[id_a];
                    var fused = false;
                    if (na == .lia_le) {
                        for ((i + 1)..ch.len) |j| {
                            if (used[j]) continue;
                            const nb = self.nodes.items[ch[j]];
                            if (nb != .lia_le) continue;
                            if (na.lia_le.terms.len == nb.lia_le.terms.len and
                                expr_mod.checkedAdd(na.lia_le.constant, nb.lia_le.constant) == @as(?i128, 0))
                            {
                                var opp = true;
                                for (na.lia_le.terms, nb.lia_le.terms) |ta, tb| {
                                    if (ta.var_id != tb.var_id or expr_mod.checkedAdd(ta.coeff, tb.coeff) != @as(?i128, 0)) {
                                        opp = false;
                                        break;
                                    }
                                }
                                if (opp) {
                                    used[i] = true;
                                    used[j] = true;
                                    var sub_b: std.ArrayList(u8) = .empty;
                                    errdefer sub_b.deinit(allocator);
                                    const pos_e = if (na.lia_le.terms.len > 0 and na.lia_le.terms[0].coeff > 0) na.lia_le else nb.lia_le;
                                    const rhs = expr_mod.checkedSub(0, pos_e.constant) orelse 0;
                                    try sub_b.appendSlice(allocator, "(= ");
                                    try writeLinearTermsOnly(allocator, &sub_b, pos_e.terms, var_names);
                                    try sub_b.append(allocator, ' ');
                                    try writeI128(allocator, &sub_b, rhs);
                                    try sub_b.append(allocator, ')');
                                    const p_slice = try sub_b.toOwnedSlice(allocator);
                                    errdefer allocator.free(p_slice);
                                    try parts.append(allocator, p_slice);
                                    fused = true;
                                    break;
                                }
                            }
                        }
                    }
                    if (!fused) {
                        used[i] = true;
                        var sub_b: std.ArrayList(u8) = .empty;
                        errdefer sub_b.deinit(allocator);
                        try self.writeNodeSmtLib(allocator, &sub_b, id_a, var_names);
                        const p_slice = try sub_b.toOwnedSlice(allocator);
                        errdefer allocator.free(p_slice);
                        try parts.append(allocator, p_slice);
                    }
                }

                if (parts.items.len == 1) {
                    try buf.appendSlice(allocator, parts.items[0]);
                } else {
                    try buf.appendSlice(allocator, "(and");
                    for (parts.items) |p| {
                        try buf.append(allocator, ' ');
                        try buf.appendSlice(allocator, p);
                    }
                    try buf.append(allocator, ')');
                }
            },
            .or_ => |ch| {
                try buf.appendSlice(allocator, "(or");
                for (ch) |c| {
                    try buf.append(allocator, ' ');
                    try self.writeNodeSmtLib(allocator, buf, c, var_names);
                }
                try buf.append(allocator, ')');
            },
            .exists => |ex| {
                try buf.appendSlice(allocator, "(exists (");
                const sort_str = switch (ex.domain) {
                    .int => "Int",
                    .real => "Real",
                };
                for (ex.vars, 0..) |vid, idx| {
                    if (idx > 0) try buf.append(allocator, ' ');
                    var fb: [24]u8 = undefined;
                    const vn = if (vid < var_names.len)
                        var_names[vid]
                    else
                        (std.fmt.bufPrint(&fb, "v{d}", .{vid}) catch unreachable);
                    try buf.append(allocator, '(');
                    try buf.appendSlice(allocator, vn);
                    try buf.append(allocator, ' ');
                    try buf.appendSlice(allocator, sort_str);
                    try buf.append(allocator, ')');
                }
                try buf.appendSlice(allocator, ") ");
                try self.writeNodeSmtLib(allocator, buf, ex.body, var_names);
                try buf.append(allocator, ')');
            },
        }
    }
};
