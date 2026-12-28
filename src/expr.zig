const std = @import("std");
const Allocator = std.mem.Allocator;

/// Dense identifier into an `ExprArena`.
pub const ExprId = u32;

/// Dense identifier for a symbolic variable declared in an `ExprArena`.
pub const VarId = u32;

/// Sentinel invalid expression id.
pub const invalid_expr: ExprId = std.math.maxInt(ExprId);

pub const Sort = enum(u8) {
    int,
    bool,
};

pub const AffineTerm = struct {
    var_id: VarId,
    coeff: i128,
};

pub const AffineRange = struct {
    offset: u32,
    len: u32,
    constant: i128,
};

pub const BinOp = struct {
    lhs: ExprId,
    rhs: ExprId,
};

pub const SelectOp = struct {
    cond: ExprId,
    then_expr: ExprId,
    else_expr: ExprId,
};

pub const Node = union(enum) {
    int_const: i128,
    bool_const: bool,
    int_var: VarId,
    bool_var: VarId,
    affine: AffineRange,
    add: BinOp,
    sub: BinOp,
    mul: BinOp,
    floordiv: BinOp,
    mod: BinOp,
    min: BinOp,
    max: BinOp,
    select: SelectOp,
    eq: BinOp,
    ne: BinOp,
    lt: BinOp,
    le: BinOp,
    gt: BinOp,
    ge: BinOp,
    bool_and: BinOp,
    bool_or: BinOp,
    bool_not: ExprId,
    implies: BinOp,
};

pub const Error = Allocator.Error || error{
    SortMismatch,
    ArenaFull,
};

/// Exact mathematical floor division `floor(a / b)` for `b != 0`.
/// Returns `null` on division by zero or `minInt(i128) / -1`.
pub fn floorDiv(a: i128, b: i128) ?i128 {
    if (b == 0) return null;
    if (a == std.math.minInt(i128) and b == -1) return null;
    const q = @divTrunc(a, b);
    const r = @rem(a, b);
    if (r != 0 and ((a > 0 and b < 0) or (a < 0 and b > 0))) {
        return q - 1;
    }
    return q;
}

/// Exact floor remainder paired with `floorDiv`: `a = floorDiv(a, b) * b + floorMod(a, b)`.
/// When `b > 0`, `0 <= floorMod(a, b) < b`.
pub fn floorMod(a: i128, b: i128) ?i128 {
    const q = floorDiv(a, b) orelse return null;
    const prod = @mulWithOverflow(q, b);
    if (prod[1] != 0) return null;
    const rem = @subWithOverflow(a, prod[0]);
    if (rem[1] != 0) return null;
    return rem[0];
}

/// Overflow-safe absolute value into `u128`.
pub fn absU128(x: i128) u128 {
    return if (x < 0) @as(u128, 0) -% @as(u128, @bitCast(x)) else @as(u128, @intCast(x));
}

/// Unsigned 128-bit GCD (`gcd(0, x) == x`, `gcd(0, 0) == 0`).
pub fn gcdU128(a_in: u128, b_in: u128) u128 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/// Checked `i128` addition.
pub fn checkedAdd(a: i128, b: i128) ?i128 {
    const res = @addWithOverflow(a, b);
    return if (res[1] == 0) res[0] else null;
}

/// Checked `i128` subtraction.
pub fn checkedSub(a: i128, b: i128) ?i128 {
    const res = @subWithOverflow(a, b);
    return if (res[1] == 0) res[0] else null;
}

/// Checked `i128` multiplication.
pub fn checkedMul(a: i128, b: i128) ?i128 {
    const res = @mulWithOverflow(a, b);
    return if (res[1] == 0) res[0] else null;
}

fn hashNodeParts(node: Node, affine_slice: []const AffineTerm) u64 {
    var hasher = std.hash.Wyhash.init(0x9e3779b97f4a7c15);
    const tag = std.meta.activeTag(node);
    hasher.update(std.mem.asBytes(&tag));
    switch (node) {
        .int_const => |v| hasher.update(std.mem.asBytes(&v)),
        .bool_const => |v| {
            const b: u8 = @intFromBool(v);
            hasher.update(std.mem.asBytes(&b));
        },
        .int_var, .bool_var => |vid| hasher.update(std.mem.asBytes(&vid)),
        .affine => |range| {
            hasher.update(std.mem.asBytes(&range.constant));
            const len_u32: u32 = @intCast(affine_slice.len);
            hasher.update(std.mem.asBytes(&len_u32));
            for (affine_slice) |term| {
                hasher.update(std.mem.asBytes(&term.var_id));
                hasher.update(std.mem.asBytes(&term.coeff));
            }
        },
        .add,
        .sub,
        .mul,
        .floordiv,
        .mod,
        .min,
        .max,
        .eq,
        .ne,
        .lt,
        .le,
        .gt,
        .ge,
        .bool_and,
        .bool_or,
        .implies,
        => |bin| {
            hasher.update(std.mem.asBytes(&bin.lhs));
            hasher.update(std.mem.asBytes(&bin.rhs));
        },
        .select => |sel| {
            hasher.update(std.mem.asBytes(&sel.cond));
            hasher.update(std.mem.asBytes(&sel.then_expr));
            hasher.update(std.mem.asBytes(&sel.else_expr));
        },
        .bool_not => |inner| hasher.update(std.mem.asBytes(&inner)),
    }
    return hasher.final();
}

fn nodesEqual(
    a: Node,
    a_affine: []const AffineTerm,
    b: Node,
    b_affine: []const AffineTerm,
) bool {
    if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
    return switch (a) {
        .int_const => |va| va == b.int_const,
        .bool_const => |va| va == b.bool_const,
        .int_var => |va| va == b.int_var,
        .bool_var => |va| va == b.bool_var,
        .affine => |ra| {
            const rb = b.affine;
            if (ra.constant != rb.constant or a_affine.len != b_affine.len) return false;
            for (a_affine, b_affine) |ta, tb| {
                if (ta.var_id != tb.var_id or ta.coeff != tb.coeff) return false;
            }
            return true;
        },
        .add => |ba| ba.lhs == b.add.lhs and ba.rhs == b.add.rhs,
        .sub => |ba| ba.lhs == b.sub.lhs and ba.rhs == b.sub.rhs,
        .mul => |ba| ba.lhs == b.mul.lhs and ba.rhs == b.mul.rhs,
        .floordiv => |ba| ba.lhs == b.floordiv.lhs and ba.rhs == b.floordiv.rhs,
        .mod => |ba| ba.lhs == b.mod.lhs and ba.rhs == b.mod.rhs,
        .min => |ba| ba.lhs == b.min.lhs and ba.rhs == b.min.rhs,
        .max => |ba| ba.lhs == b.max.lhs and ba.rhs == b.max.rhs,
        .select => |sa| sa.cond == b.select.cond and sa.then_expr == b.select.then_expr and sa.else_expr == b.select.else_expr,
        .eq => |ba| ba.lhs == b.eq.lhs and ba.rhs == b.eq.rhs,
        .ne => |ba| ba.lhs == b.ne.lhs and ba.rhs == b.ne.rhs,
        .lt => |ba| ba.lhs == b.lt.lhs and ba.rhs == b.lt.rhs,
        .le => |ba| ba.lhs == b.le.lhs and ba.rhs == b.le.rhs,
        .gt => |ba| ba.lhs == b.gt.lhs and ba.rhs == b.gt.rhs,
        .ge => |ba| ba.lhs == b.ge.lhs and ba.rhs == b.ge.rhs,
        .bool_and => |ba| ba.lhs == b.bool_and.lhs and ba.rhs == b.bool_and.rhs,
        .bool_or => |ba| ba.lhs == b.bool_or.lhs and ba.rhs == b.bool_or.rhs,
        .bool_not => |ia| ia == b.bool_not,
        .implies => |ba| ba.lhs == b.implies.lhs and ba.rhs == b.implies.rhs,
    };
}

const InternContext = struct {
    nodes: []const Node,
    affine_terms: []const AffineTerm,

    pub fn hash(ctx: InternContext, key: ExprId) u64 {
        const n = ctx.nodes[key];
        const slice: []const AffineTerm = if (n == .affine)
            ctx.affine_terms[n.affine.offset..][0..n.affine.len]
        else
            &.{};
        return hashNodeParts(n, slice);
    }

    pub fn eql(ctx: InternContext, a_id: ExprId, b_id: ExprId) bool {
        if (a_id == b_id) return true;
        const na = ctx.nodes[a_id];
        const nb = ctx.nodes[b_id];
        const sa: []const AffineTerm = if (na == .affine)
            ctx.affine_terms[na.affine.offset..][0..na.affine.len]
        else
            &.{};
        const sb: []const AffineTerm = if (nb == .affine)
            ctx.affine_terms[nb.affine.offset..][0..nb.affine.len]
        else
            &.{};
        return nodesEqual(na, sa, nb, sb);
    }
};

const LookupKey = struct {
    node: Node,
    affine_slice: []const AffineTerm,
};

const LookupAdapter = struct {
    nodes: []const Node,
    affine_terms: []const AffineTerm,

    pub fn hash(_: LookupAdapter, key: LookupKey) u64 {
        return hashNodeParts(key.node, key.affine_slice);
    }

    pub fn eql(ctx: LookupAdapter, key: LookupKey, existing_id: ExprId) bool {
        const existing = ctx.nodes[existing_id];
        const existing_slice: []const AffineTerm = if (existing == .affine)
            ctx.affine_terms[existing.affine.offset..][0..existing.affine.len]
        else
            &.{};
        return nodesEqual(key.node, key.affine_slice, existing, existing_slice);
    }
};

/// Flat hashconsed symbolic expression arena for integer and boolean expressions.
pub const ExprArena = struct {
    allocator: Allocator,
    nodes: std.ArrayList(Node) = .empty,
    affine_terms: std.ArrayList(AffineTerm) = .empty,
    var_names: std.ArrayList([]u8) = .empty,
    var_sorts: std.ArrayList(Sort) = .empty,
    var_by_name: std.StringHashMapUnmanaged(VarId) = .empty,
    intern_map: std.HashMapUnmanaged(ExprId, void, InternContext, std.hash_map.default_max_load_percentage) = .empty,

    pub fn init(allocator: Allocator) ExprArena {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *ExprArena) void {
        self.intern_map.deinit(self.allocator);
        self.var_by_name.deinit(self.allocator);
        for (self.var_names.items) |name| {
            self.allocator.free(name);
        }
        self.var_names.deinit(self.allocator);
        self.var_sorts.deinit(self.allocator);
        self.affine_terms.deinit(self.allocator);
        self.nodes.deinit(self.allocator);
    }

    pub fn nodeCount(self: *const ExprArena) usize {
        return self.nodes.items.len;
    }

    pub fn varCount(self: *const ExprArena) usize {
        return self.var_names.items.len;
    }

    pub fn node(self: *const ExprArena, id: ExprId) Node {
        return self.nodes.items[id];
    }

    pub fn affineSlice(self: *const ExprArena, range: AffineRange) []const AffineTerm {
        return self.affine_terms.items[range.offset..][0..range.len];
    }

    pub fn varName(self: *const ExprArena, var_id: VarId) []const u8 {
        return self.var_names.items[var_id];
    }

    pub fn varSort(self: *const ExprArena, var_id: VarId) Sort {
        return self.var_sorts.items[var_id];
    }

    pub fn sortOf(self: *const ExprArena, id: ExprId) Sort {
        return switch (self.nodes.items[id]) {
            .int_const, .int_var, .affine, .add, .sub, .mul, .floordiv, .mod, .min, .max => .int,
            .bool_const, .bool_var, .eq, .ne, .lt, .le, .gt, .ge, .bool_and, .bool_or, .bool_not, .implies => .bool,
            .select => |sel| self.sortOf(sel.then_expr),
        };
    }

    fn intern(self: *ExprArena, candidate: Node, candidate_affine: []const AffineTerm) Error!ExprId {
        const adapter: LookupAdapter = .{
            .nodes = self.nodes.items,
            .affine_terms = self.affine_terms.items,
        };
        const key: LookupKey = .{ .node = candidate, .affine_slice = candidate_affine };
        if (self.intern_map.getKeyAdapted(key, adapter)) |existing_id| {
            return existing_id;
        }
        if (self.nodes.items.len >= invalid_expr) return error.ArenaFull;

        const old_affine_len = self.affine_terms.items.len;
        const old_nodes_len = self.nodes.items.len;
        errdefer {
            self.affine_terms.shrinkRetainingCapacity(old_affine_len);
            self.nodes.shrinkRetainingCapacity(old_nodes_len);
        }

        var stored_node = candidate;
        if (candidate == .affine) {
            if (self.affine_terms.items.len + candidate_affine.len > std.math.maxInt(u32)) {
                return error.ArenaFull;
            }
            const offset: u32 = @intCast(self.affine_terms.items.len);
            try self.affine_terms.appendSlice(self.allocator, candidate_affine);
            stored_node = .{
                .affine = .{
                    .offset = offset,
                    .len = @intCast(candidate_affine.len),
                    .constant = candidate.affine.constant,
                },
            };
        }

        const new_id: ExprId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, stored_node);

        const ctx: InternContext = .{
            .nodes = self.nodes.items,
            .affine_terms = self.affine_terms.items,
        };
        try self.intern_map.putContext(self.allocator, new_id, {}, ctx);
        return new_id;
    }

    fn declareVar(self: *ExprArena, name: []const u8, sort: Sort) Error!VarId {
        if (self.var_by_name.get(name)) |existing| {
            if (self.var_sorts.items[existing] != sort) return error.SortMismatch;
            return existing;
        }
        if (self.var_names.items.len >= invalid_expr) return error.ArenaFull;

        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);

        const var_id: VarId = @intCast(self.var_names.items.len);
        try self.var_names.append(self.allocator, copy);
        errdefer _ = self.var_names.pop();

        try self.var_sorts.append(self.allocator, sort);
        errdefer _ = self.var_sorts.pop();

        try self.var_by_name.put(self.allocator, copy, var_id);
        return var_id;
    }

    pub fn declareIntVar(self: *ExprArena, name: []const u8) Error!VarId {
        return self.declareVar(name, .int);
    }

    pub fn declareBoolVar(self: *ExprArena, name: []const u8) Error!VarId {
        return self.declareVar(name, .bool);
    }

    pub fn intConst(self: *ExprArena, val: i128) Error!ExprId {
        return self.intern(.{ .int_const = val }, &.{});
    }

    pub fn int64(self: *ExprArena, val: i64) Error!ExprId {
        return self.intConst(@as(i128, val));
    }

    pub fn boolConst(self: *ExprArena, val: bool) Error!ExprId {
        return self.intern(.{ .bool_const = val }, &.{});
    }

    pub fn varExpr(self: *ExprArena, var_id: VarId) Error!ExprId {
        return switch (self.var_sorts.items[var_id]) {
            .int => self.intern(.{ .int_var = var_id }, &.{}),
            .bool => self.intern(.{ .bool_var = var_id }, &.{}),
        };
    }

    pub fn intVar(self: *ExprArena, name: []const u8) Error!ExprId {
        const vid = try self.declareIntVar(name);
        return self.varExpr(vid);
    }

    pub fn boolVar(self: *ExprArena, name: []const u8) Error!ExprId {
        const vid = try self.declareBoolVar(name);
        return self.varExpr(vid);
    }

    /// Canonicalizes and interns an affine sum `constant + sum(coeff_k * var_k)`.
    pub fn affine(self: *ExprArena, terms: []const AffineTerm, constant: i128) Error!ExprId {
        var buf: std.ArrayList(AffineTerm) = .empty;
        defer buf.deinit(self.allocator);
        try buf.ensureTotalCapacity(self.allocator, terms.len);

        for (terms) |term| {
            if (term.coeff != 0) {
                buf.appendAssumeCapacity(term);
            }
        }
        std.mem.sort(AffineTerm, buf.items, {}, struct {
            fn lessThan(_: void, a: AffineTerm, b: AffineTerm) bool {
                return a.var_id < b.var_id;
            }
        }.lessThan);

        // Merge duplicate variable ids in-place.
        var write_idx: usize = 0;
        var read_idx: usize = 0;
        while (read_idx < buf.items.len) {
            const vid = buf.items[read_idx].var_id;
            var sum: i128 = buf.items[read_idx].coeff;
            read_idx += 1;
            while (read_idx < buf.items.len and buf.items[read_idx].var_id == vid) : (read_idx += 1) {
                sum = checkedAdd(sum, buf.items[read_idx].coeff) orelse {
                    // Rare i128 overflow: fall back to raw addition tree.
                    return self.buildRawAffine(terms, constant);
                };
            }
            if (sum != 0) {
                buf.items[write_idx] = .{ .var_id = vid, .coeff = sum };
                write_idx += 1;
            }
        }
        const canonical = buf.items[0..write_idx];

        if (canonical.len == 0) {
            return self.intConst(constant);
        }
        if (canonical.len == 1 and canonical[0].coeff == 1 and constant == 0) {
            return self.intern(.{ .int_var = canonical[0].var_id }, &.{});
        }
        return self.intern(
            .{ .affine = .{ .offset = 0, .len = @intCast(canonical.len), .constant = constant } },
            canonical,
        );
    }

    fn buildRawAffine(self: *ExprArena, terms: []const AffineTerm, constant: i128) Error!ExprId {
        var acc = try self.intConst(constant);
        for (terms) |term| {
            if (term.coeff == 0) continue;
            const v_expr = try self.intern(.{ .int_var = term.var_id }, &.{});
            const c_expr = try self.intConst(term.coeff);
            const prod = try self.mul(c_expr, v_expr);
            acc = try self.add(acc, prod);
        }
        return acc;
    }

    pub fn add(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .add = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn sub(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .sub = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn mul(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .mul = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn floordiv(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .floordiv = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn mod(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .mod = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn min(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .min = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn max(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .max = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn select(self: *ExprArena, cond: ExprId, then_expr: ExprId, else_expr: ExprId) Error!ExprId {
        return self.intern(.{ .select = .{ .cond = cond, .then_expr = then_expr, .else_expr = else_expr } }, &.{});
    }

    pub fn eq(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .eq = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn ne(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .ne = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn lt(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .lt = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn le(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .le = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn gt(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .gt = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn ge(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .ge = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub fn boolAnd(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .bool_and = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn boolOr(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        const a = if (lhs <= rhs) lhs else rhs;
        const b = if (lhs <= rhs) rhs else lhs;
        return self.intern(.{ .bool_or = .{ .lhs = a, .rhs = b } }, &.{});
    }

    pub fn boolNot(self: *ExprArena, inner: ExprId) Error!ExprId {
        return self.intern(.{ .bool_not = inner }, &.{});
    }

    pub fn implies(self: *ExprArena, lhs: ExprId, rhs: ExprId) Error!ExprId {
        return self.intern(.{ .implies = .{ .lhs = lhs, .rhs = rhs } }, &.{});
    }

    pub const AffineView = struct {
        terms: []const AffineTerm,
        constant: i128,
        single_buf: [1]AffineTerm,
    };

    /// Extracts an affine representation if `id` is `int_const`, `int_var`, or `affine`.
    pub fn asAffine(self: *const ExprArena, id: ExprId, single_buf: *[1]AffineTerm) ?struct {
        terms: []const AffineTerm,
        constant: i128,
    } {
        return switch (self.nodes.items[id]) {
            .int_const => |c| .{ .terms = &.{}, .constant = c },
            .int_var => |vid| {
                single_buf[0] = .{ .var_id = vid, .coeff = 1 };
                return .{ .terms = single_buf[0..1], .constant = 0 };
            },
            .affine => |r| .{ .terms = self.affineSlice(r), .constant = r.constant },
            else => null,
        };
    }

    fn combineAffine(
        self: *ExprArena,
        lhs: ExprId,
        rhs: ExprId,
        rhs_scale: i128,
    ) Error!?ExprId {
        var b1: [1]AffineTerm = undefined;
        var b2: [1]AffineTerm = undefined;
        const a1 = self.asAffine(lhs, &b1) orelse return null;
        const a2 = self.asAffine(rhs, &b2) orelse return null;

        const c2_scaled = checkedMul(a2.constant, rhs_scale) orelse return null;
        const constant = checkedAdd(a1.constant, c2_scaled) orelse return null;

        var merged: std.ArrayList(AffineTerm) = .empty;
        defer merged.deinit(self.allocator);
        try merged.ensureTotalCapacity(self.allocator, a1.terms.len + a2.terms.len);

        var idx1: usize = 0;
        var idx2: usize = 0;
        while (idx1 < a1.terms.len and idx2 < a2.terms.len) {
            const t1 = a1.terms[idx1];
            const t2 = a2.terms[idx2];
            if (t1.var_id < t2.var_id) {
                merged.appendAssumeCapacity(t1);
                idx1 += 1;
            } else if (t2.var_id < t1.var_id) {
                const sc = checkedMul(t2.coeff, rhs_scale) orelse return null;
                if (sc != 0) merged.appendAssumeCapacity(.{ .var_id = t2.var_id, .coeff = sc });
                idx2 += 1;
            } else {
                const sc = checkedMul(t2.coeff, rhs_scale) orelse return null;
                const sum = checkedAdd(t1.coeff, sc) orelse return null;
                if (sum != 0) merged.appendAssumeCapacity(.{ .var_id = t1.var_id, .coeff = sum });
                idx1 += 1;
                idx2 += 1;
            }
        }
        while (idx1 < a1.terms.len) : (idx1 += 1) {
            merged.appendAssumeCapacity(a1.terms[idx1]);
        }
        while (idx2 < a2.terms.len) : (idx2 += 1) {
            const t2 = a2.terms[idx2];
            const sc = checkedMul(t2.coeff, rhs_scale) orelse return null;
            if (sc != 0) merged.appendAssumeCapacity(.{ .var_id = t2.var_id, .coeff = sc });
        }

        if (merged.items.len == 0) return try self.intConst(constant);
        if (merged.items.len == 1 and merged.items[0].coeff == 1 and constant == 0) {
            return try self.intern(.{ .int_var = merged.items[0].var_id }, &.{});
        }
        return try self.intern(
            .{ .affine = .{ .offset = 0, .len = @intCast(merged.items.len), .constant = constant } },
            merged.items,
        );
    }

    fn scaleAffine(self: *ExprArena, expr_id: ExprId, scale: i128) Error!?ExprId {
        if (scale == 0) return try self.intConst(0);
        if (scale == 1) return expr_id;
        var buf: [1]AffineTerm = undefined;
        const aff = self.asAffine(expr_id, &buf) orelse return null;
        const constant = checkedMul(aff.constant, scale) orelse return null;
        var scaled: std.ArrayList(AffineTerm) = .empty;
        defer scaled.deinit(self.allocator);
        try scaled.ensureTotalCapacity(self.allocator, aff.terms.len);
        for (aff.terms) |t| {
            const sc = checkedMul(t.coeff, scale) orelse return null;
            if (sc != 0) scaled.appendAssumeCapacity(.{ .var_id = t.var_id, .coeff = sc });
        }
        if (scaled.items.len == 0) return try self.intConst(constant);
        if (scaled.items.len == 1 and scaled.items[0].coeff == 1 and constant == 0) {
            return try self.intern(.{ .int_var = scaled.items[0].var_id }, &.{});
        }
        return try self.intern(
            .{ .affine = .{ .offset = 0, .len = @intCast(scaled.items.len), .constant = constant } },
            scaled.items,
        );
    }

    /// Deterministic canonicalization and constant folding.
    pub fn simplify(self: *ExprArena, root: ExprId) Error!ExprId {
        var memo: std.AutoHashMapUnmanaged(ExprId, ExprId) = .empty;
        defer memo.deinit(self.allocator);
        return self.simplifyRec(root, &memo);
    }

    fn simplifyRec(
        self: *ExprArena,
        id: ExprId,
        memo: *std.AutoHashMapUnmanaged(ExprId, ExprId),
    ) Error!ExprId {
        if (memo.get(id)) |cached| return cached;

        const current = self.nodes.items[id];
        const result: ExprId = switch (current) {
            .int_const, .bool_const, .int_var, .bool_var, .affine => id,
            .add => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (try self.combineAffine(lhs, rhs, 1)) |comb| break :blk comb;
                if (self.nodes.items[lhs] == .int_const and self.nodes.items[lhs].int_const == 0) break :blk rhs;
                if (self.nodes.items[rhs] == .int_const and self.nodes.items[rhs].int_const == 0) break :blk lhs;
                break :blk try self.add(lhs, rhs);
            },
            .sub => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk try self.intConst(0);
                if (try self.combineAffine(lhs, rhs, -1)) |comb| break :blk comb;
                if (self.nodes.items[rhs] == .int_const and self.nodes.items[rhs].int_const == 0) break :blk lhs;
                break :blk try self.sub(lhs, rhs);
            },
            .mul => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                const nl = self.nodes.items[lhs];
                const nr = self.nodes.items[rhs];
                if (nl == .int_const) {
                    if (nl.int_const == 0) break :blk try self.intConst(0);
                    if (nl.int_const == 1) break :blk rhs;
                    if (try self.scaleAffine(rhs, nl.int_const)) |scaled| break :blk scaled;
                }
                if (nr == .int_const) {
                    if (nr.int_const == 0) break :blk try self.intConst(0);
                    if (nr.int_const == 1) break :blk lhs;
                    if (try self.scaleAffine(lhs, nr.int_const)) |scaled| break :blk scaled;
                }
                break :blk try self.mul(lhs, rhs);
            },
            .floordiv => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                const nl = self.nodes.items[lhs];
                const nr = self.nodes.items[rhs];
                if (nr == .int_const) {
                    const d = nr.int_const;
                    if (d == 1) break :blk lhs;
                    if (d != 0 and nl == .int_const) {
                        if (floorDiv(nl.int_const, d)) |q| break :blk try self.intConst(q);
                    }
                    // Exact affine division: floor((d * sum(q_i * x_i) + c) / d) == sum(q_i * x_i) + floor(c / d) for d > 0.
                    if (d > 0) {
                        var abuf: [1]AffineTerm = undefined;
                        if (self.asAffine(lhs, &abuf)) |aff| {
                            var all_divisible = true;
                            for (aff.terms) |t| {
                                if (@rem(t.coeff, d) != 0) {
                                    all_divisible = false;
                                    break;
                                }
                            }
                            if (all_divisible) {
                                if (floorDiv(aff.constant, d)) |cq| {
                                    var qterms: std.ArrayList(AffineTerm) = .empty;
                                    defer qterms.deinit(self.allocator);
                                    try qterms.ensureTotalCapacity(self.allocator, aff.terms.len);
                                    for (aff.terms) |t| {
                                        qterms.appendAssumeCapacity(.{
                                            .var_id = t.var_id,
                                            .coeff = @divExact(t.coeff, d),
                                        });
                                    }
                                    break :blk try self.affine(qterms.items, cq);
                                }
                            }
                        }
                    }
                }
                break :blk try self.floordiv(lhs, rhs);
            },
            .mod => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                const nl = self.nodes.items[lhs];
                const nr = self.nodes.items[rhs];
                if (nr == .int_const) {
                    const d = nr.int_const;
                    if (d == 1 or d == -1) break :blk try self.intConst(0);
                    if (d != 0 and nl == .int_const) {
                        if (floorMod(nl.int_const, d)) |r| break :blk try self.intConst(r);
                    }
                    // If `d > 0` divides every coefficient in an affine expression, `mod(lhs, d) == floorMod(const, d)`.
                    if (d > 0) {
                        var abuf: [1]AffineTerm = undefined;
                        if (self.asAffine(lhs, &abuf)) |aff| {
                            var all_divisible = true;
                            for (aff.terms) |t| {
                                if (@rem(t.coeff, d) != 0) {
                                    all_divisible = false;
                                    break;
                                }
                            }
                            if (all_divisible) {
                                if (floorMod(aff.constant, d)) |cr| break :blk try self.intConst(cr);
                            }
                        }
                    }
                }
                break :blk try self.mod(lhs, rhs);
            },
            .min => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk lhs;
                if (self.nodes.items[lhs] == .int_const and self.nodes.items[rhs] == .int_const) {
                    break :blk try self.intConst(@min(self.nodes.items[lhs].int_const, self.nodes.items[rhs].int_const));
                }
                break :blk try self.min(lhs, rhs);
            },
            .max => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk lhs;
                if (self.nodes.items[lhs] == .int_const and self.nodes.items[rhs] == .int_const) {
                    break :blk try self.intConst(@max(self.nodes.items[lhs].int_const, self.nodes.items[rhs].int_const));
                }
                break :blk try self.max(lhs, rhs);
            },
            .select => |sel| blk: {
                const cond = try self.simplifyRec(sel.cond, memo);
                const then_e = try self.simplifyRec(sel.then_expr, memo);
                const else_e = try self.simplifyRec(sel.else_expr, memo);
                if (self.nodes.items[cond] == .bool_const) {
                    break :blk if (self.nodes.items[cond].bool_const) then_e else else_e;
                }
                if (then_e == else_e) break :blk then_e;
                break :blk try self.select(cond, then_e, else_e);
            },
            .eq => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk try self.boolConst(true);
                if (self.nodes.items[lhs] == .bool_const and self.nodes.items[rhs] == .bool_const) {
                    break :blk try self.boolConst(self.nodes.items[lhs].bool_const == self.nodes.items[rhs].bool_const);
                }
                if (try self.combineAffine(lhs, rhs, -1)) |diff| {
                    if (self.nodes.items[diff] == .int_const) {
                        break :blk try self.boolConst(self.nodes.items[diff].int_const == 0);
                    }
                }
                break :blk try self.eq(lhs, rhs);
            },
            .ne => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk try self.boolConst(false);
                if (self.nodes.items[lhs] == .bool_const and self.nodes.items[rhs] == .bool_const) {
                    break :blk try self.boolConst(self.nodes.items[lhs].bool_const != self.nodes.items[rhs].bool_const);
                }
                if (try self.combineAffine(lhs, rhs, -1)) |diff| {
                    if (self.nodes.items[diff] == .int_const) {
                        break :blk try self.boolConst(self.nodes.items[diff].int_const != 0);
                    }
                }
                break :blk try self.ne(lhs, rhs);
            },
            .lt => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk try self.boolConst(false);
                if (try self.combineAffine(lhs, rhs, -1)) |diff| {
                    if (self.nodes.items[diff] == .int_const) {
                        break :blk try self.boolConst(self.nodes.items[diff].int_const < 0);
                    }
                }
                break :blk try self.lt(lhs, rhs);
            },
            .le => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk try self.boolConst(true);
                if (try self.combineAffine(lhs, rhs, -1)) |diff| {
                    if (self.nodes.items[diff] == .int_const) {
                        break :blk try self.boolConst(self.nodes.items[diff].int_const <= 0);
                    }
                }
                break :blk try self.le(lhs, rhs);
            },
            .gt => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                // Canonicalize `a > b` to `b < a`.
                if (lhs == rhs) break :blk try self.boolConst(false);
                if (try self.combineAffine(rhs, lhs, -1)) |diff| {
                    if (self.nodes.items[diff] == .int_const) {
                        break :blk try self.boolConst(self.nodes.items[diff].int_const < 0);
                    }
                }
                break :blk try self.lt(rhs, lhs);
            },
            .ge => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                // Canonicalize `a >= b` to `b <= a`.
                if (lhs == rhs) break :blk try self.boolConst(true);
                if (try self.combineAffine(rhs, lhs, -1)) |diff| {
                    if (self.nodes.items[diff] == .int_const) {
                        break :blk try self.boolConst(self.nodes.items[diff].int_const <= 0);
                    }
                }
                break :blk try self.le(rhs, lhs);
            },
            .bool_and => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk lhs;
                if (self.nodes.items[lhs] == .bool_const) {
                    break :blk if (self.nodes.items[lhs].bool_const) rhs else lhs;
                }
                if (self.nodes.items[rhs] == .bool_const) {
                    break :blk if (self.nodes.items[rhs].bool_const) lhs else rhs;
                }
                break :blk try self.boolAnd(lhs, rhs);
            },
            .bool_or => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk lhs;
                if (self.nodes.items[lhs] == .bool_const) {
                    break :blk if (self.nodes.items[lhs].bool_const) lhs else rhs;
                }
                if (self.nodes.items[rhs] == .bool_const) {
                    break :blk if (self.nodes.items[rhs].bool_const) rhs else lhs;
                }
                break :blk try self.boolOr(lhs, rhs);
            },
            .bool_not => |inner_id| blk: {
                const inner = try self.simplifyRec(inner_id, memo);
                switch (self.nodes.items[inner]) {
                    .bool_const => |b| break :blk try self.boolConst(!b),
                    .bool_not => |double_inner| break :blk double_inner,
                    else => break :blk try self.boolNot(inner),
                }
            },
            .implies => |bin| blk: {
                const lhs = try self.simplifyRec(bin.lhs, memo);
                const rhs = try self.simplifyRec(bin.rhs, memo);
                if (lhs == rhs) break :blk try self.boolConst(true);
                if (self.nodes.items[lhs] == .bool_const) {
                    break :blk if (self.nodes.items[lhs].bool_const) rhs else try self.boolConst(true);
                }
                if (self.nodes.items[rhs] == .bool_const) {
                    break :blk if (self.nodes.items[rhs].bool_const) rhs else try self.simplifyRec(try self.boolNot(lhs), memo);
                }
                break :blk try self.implies(lhs, rhs);
            },
        };

        try memo.put(self.allocator, id, result);
        return result;
    }
};
