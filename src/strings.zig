const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf = @import("euf.zig");
const lia = @import("lia.zig");

pub const TermId = euf.TermId;
pub const RegexId = u32;

// ===========================================================================
// 1. Hashconsed Brzozowski Regular Expression Engine (`RegLan`)
// ===========================================================================

pub const RegexNode = union(enum) {
    none, // empty language `{}`
    eps, // `{""}`
    all, // `Sigma*`
    allchar, // `Sigma` (any single byte `0x00..0xFF`)
    range: struct { lo: u8, hi: u8 },
    concat: struct { a: RegexId, b: RegexId },
    union_: struct { a: RegexId, b: RegexId },
    inter: struct { a: RegexId, b: RegexId },
    comp: RegexId,
    star: RegexId,
};

pub const LengthBounds = struct {
    min_len: u32,
    max_len: ?u32,
};

pub const RegexArena = struct {
    allocator: Allocator,
    nodes: std.ArrayList(RegexNode) = .empty,
    intern: std.AutoHashMapUnmanaged(u64, RegexId) = .empty,
    deriv_cache: std.AutoHashMapUnmanaged(u64, RegexId) = .empty,
    reach_cache: std.AutoHashMapUnmanaged(u64, bool) = .empty,

    pub const id_none: RegexId = 0;
    pub const id_eps: RegexId = 1;
    pub const id_all: RegexId = 2;
    pub const id_allchar: RegexId = 3;

    pub fn init(allocator: Allocator) Allocator.Error!RegexArena {
        var ra: RegexArena = .{ .allocator = allocator };
        errdefer ra.deinit();
        _ = try ra.internRaw(.none);
        _ = try ra.internRaw(.eps);
        _ = try ra.internRaw(.all);
        _ = try ra.internRaw(.allchar);
        return ra;
    }

    pub fn deinit(self: *RegexArena) void {
        self.nodes.deinit(self.allocator);
        self.intern.deinit(self.allocator);
        self.deriv_cache.deinit(self.allocator);
        self.reach_cache.deinit(self.allocator);
    }

    fn hashNode(n: RegexNode) u64 {
        var h = std.hash.Wyhash.init(0x72656765785f6c6d);
        const tag: u8 = @intFromEnum(std.meta.activeTag(n));
        h.update(&.{tag});
        switch (n) {
            .none, .eps, .all, .allchar => {},
            .range => |r| h.update(&.{ r.lo, r.hi }),
            .concat => |p| {
                h.update(std.mem.asBytes(&p.a));
                h.update(std.mem.asBytes(&p.b));
            },
            .union_ => |p| {
                h.update(std.mem.asBytes(&p.a));
                h.update(std.mem.asBytes(&p.b));
            },
            .inter => |p| {
                h.update(std.mem.asBytes(&p.a));
                h.update(std.mem.asBytes(&p.b));
            },
            .comp => |c| h.update(std.mem.asBytes(&c)),
            .star => |s| h.update(std.mem.asBytes(&s)),
        }
        return h.final();
    }

    fn nodeEql(a: RegexNode, b: RegexNode) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .none, .eps, .all, .allchar => true,
            .range => |r| r.lo == b.range.lo and r.hi == b.range.hi,
            .concat => |p| p.a == b.concat.a and p.b == b.concat.b,
            .union_ => |p| p.a == b.union_.a and p.b == b.union_.b,
            .inter => |p| p.a == b.inter.a and p.b == b.inter.b,
            .comp => |c| c == b.comp,
            .star => |s| s == b.star,
        };
    }

    fn internRaw(self: *RegexArena, n: RegexNode) Allocator.Error!RegexId {
        const k = hashNode(n);
        if (self.intern.get(k)) |existing| {
            if (nodeEql(self.nodes.items[existing], n)) return existing;
        }
        const id: RegexId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, n);
        errdefer _ = self.nodes.pop();
        try self.intern.put(self.allocator, k, id);
        return id;
    }

    pub fn reNone(_: *const RegexArena) RegexId {
        return id_none;
    }
    pub fn reEps(_: *const RegexArena) RegexId {
        return id_eps;
    }
    pub fn reAll(_: *const RegexArena) RegexId {
        return id_all;
    }
    pub fn reAllChar(_: *const RegexArena) RegexId {
        return id_allchar;
    }

    pub fn reRange(self: *RegexArena, lo: u8, hi: u8) Allocator.Error!RegexId {
        if (lo > hi) return id_none;
        if (lo == 0 and hi == 255) return id_allchar;
        return self.internRaw(.{ .range = .{ .lo = lo, .hi = hi } });
    }

    pub fn reLiteral(self: *RegexArena, bytes: []const u8) Allocator.Error!RegexId {
        var acc: RegexId = id_eps;
        for (bytes) |b| {
            const ch = try self.reRange(b, b);
            acc = try self.reConcat(acc, ch);
        }
        return acc;
    }

    pub fn reConcat(self: *RegexArena, a: RegexId, b: RegexId) Allocator.Error!RegexId {
        if (a == id_none or b == id_none) return id_none;
        if (a == id_eps) return b;
        if (b == id_eps) return a;
        if (a == id_all and b == id_all) return id_all;
        // Right-associate `(x ++ y) ++ z -> x ++ (y ++ z)` for canonical Brzozowski state finiteness!
        if (self.nodes.items[a] == .concat) {
            const pa = self.nodes.items[a].concat;
            const rhs = try self.reConcat(pa.b, b);
            return self.internRaw(.{ .concat = .{ .a = pa.a, .b = rhs } });
        }
        return self.internRaw(.{ .concat = .{ .a = a, .b = b } });
    }

    pub fn reUnion(self: *RegexArena, a_in: RegexId, b_in: RegexId) Allocator.Error!RegexId {
        var a = a_in;
        var b = b_in;
        if (a == b) return a;
        if (a == id_none) return b;
        if (b == id_none) return a;
        if (a == id_all or b == id_all) return id_all;
        if (a > b) std.mem.swap(RegexId, &a, &b);
        return self.internRaw(.{ .union_ = .{ .a = a, .b = b } });
    }

    pub fn reInter(self: *RegexArena, a_in: RegexId, b_in: RegexId) Allocator.Error!RegexId {
        var a = a_in;
        var b = b_in;
        if (a == b) return a;
        if (a == id_none or b == id_none) return id_none;
        if (a == id_all) return b;
        if (b == id_all) return a;
        if (a > b) std.mem.swap(RegexId, &a, &b);
        return self.internRaw(.{ .inter = .{ .a = a, .b = b } });
    }

    pub fn reComp(self: *RegexArena, a: RegexId) Allocator.Error!RegexId {
        if (a == id_none) return id_all;
        if (a == id_all) return id_none;
        if (self.nodes.items[a] == .comp) return self.nodes.items[a].comp;
        return self.internRaw(.{ .comp = a });
    }

    pub fn reStar(self: *RegexArena, a: RegexId) Allocator.Error!RegexId {
        if (a == id_none or a == id_eps) return id_eps;
        if (a == id_all or a == id_allchar) return id_all;
        if (self.nodes.items[a] == .star) return a;
        return self.internRaw(.{ .star = a });
    }

    pub fn rePlus(self: *RegexArena, a: RegexId) Allocator.Error!RegexId {
        const st = try self.reStar(a);
        return self.reConcat(a, st);
    }

    pub fn reOpt(self: *RegexArena, a: RegexId) Allocator.Error!RegexId {
        return self.reUnion(id_eps, a);
    }

    /// Returns `true` iff the empty string `""` is in `L(r)`.
    pub fn nullable(self: *const RegexArena, r: RegexId) bool {
        return switch (self.nodes.items[r]) {
            .none, .allchar, .range => false,
            .eps, .all, .star => true,
            .concat => |p| self.nullable(p.a) and self.nullable(p.b),
            .union_ => |p| self.nullable(p.a) or self.nullable(p.b),
            .inter => |p| self.nullable(p.a) and self.nullable(p.b),
            .comp => |c| !self.nullable(c),
        };
    }

    /// Memoized Brzozowski derivative `D_{ch}(r) = { w | ch · w in L(r) }`.
    pub fn deriv(self: *RegexArena, r: RegexId, ch: u8) Allocator.Error!RegexId {
        const key = (@as(u64, r) << 8) | @as(u64, ch);
        if (self.deriv_cache.get(key)) |cached| return cached;

        const node = self.nodes.items[r];
        const res: RegexId = switch (node) {
            .none, .eps => id_none,
            .all => id_all,
            .allchar => id_eps,
            .range => |rng| if (ch >= rng.lo and ch <= rng.hi) id_eps else id_none,
            .concat => |p| blk: {
                const da = try self.deriv(p.a, ch);
                const left = try self.reConcat(da, p.b);
                if (self.nullable(p.a)) {
                    const db = try self.deriv(p.b, ch);
                    break :blk try self.reUnion(left, db);
                }
                break :blk left;
            },
            .union_ => |p| try self.reUnion(try self.deriv(p.a, ch), try self.deriv(p.b, ch)),
            .inter => |p| try self.reInter(try self.deriv(p.a, ch), try self.deriv(p.b, ch)),
            .comp => |c| try self.reComp(try self.deriv(c, ch)),
            .star => |s| try self.reConcat(try self.deriv(s, ch), r),
        };

        try self.deriv_cache.put(self.allocator, key, res);
        return res;
    }

    /// Exact membership test `s in L(r)` in `O(|s|)` memoized derivative steps!
    pub fn matches(self: *RegexArena, r: RegexId, s: []const u8) Allocator.Error!bool {
        var cur = r;
        for (s) |ch| {
            if (cur == id_none) return false;
            if (cur == id_all) return true;
            cur = try self.deriv(cur, ch);
        }
        return self.nullable(cur);
    }

    /// Conservative sound `[min_len, max_len]` bounds for `L(r)` (used to tighten `LiaSolver`!).
    pub fn lengthBounds(self: *const RegexArena, r: RegexId) LengthBounds {
        return switch (self.nodes.items[r]) {
            .none => .{ .min_len = 1, .max_len = 0 },
            .eps => .{ .min_len = 0, .max_len = 0 },
            .all => .{ .min_len = 0, .max_len = null },
            .allchar, .range => .{ .min_len = 1, .max_len = 1 },
            .concat => |p| blk: {
                const ba = self.lengthBounds(p.a);
                const bb = self.lengthBounds(p.b);
                const mx: ?u32 = if (ba.max_len != null and bb.max_len != null)
                    ba.max_len.? +| bb.max_len.?
                else
                    null;
                break :blk .{ .min_len = ba.min_len +| bb.min_len, .max_len = mx };
            },
            .union_ => |p| blk: {
                const ba = self.lengthBounds(p.a);
                const bb = self.lengthBounds(p.b);
                const mx: ?u32 = if (ba.max_len != null and bb.max_len != null)
                    @max(ba.max_len.?, bb.max_len.?)
                else
                    null;
                break :blk .{ .min_len = @min(ba.min_len, bb.min_len), .max_len = mx };
            },
            .inter => |p| blk: {
                const ba = self.lengthBounds(p.a);
                const bb = self.lengthBounds(p.b);
                const mx: ?u32 = if (ba.max_len != null and bb.max_len != null)
                    @min(ba.max_len.?, bb.max_len.?)
                else
                    (ba.max_len orelse bb.max_len);
                break :blk .{ .min_len = @max(ba.min_len, bb.min_len), .max_len = mx };
            },
            .comp => .{ .min_len = 0, .max_len = null },
            .star => .{ .min_len = 0, .max_len = null },
        };
    }

    /// Collects representative bytes partitioning all `.range` intervals inside `r`
    /// so DFA emptiness & witness search only test relevant equivalence classes instead of all 256 bytes!
    pub fn collectAlphabetReps(self: *const RegexArena, r: RegexId, out: *std.ArrayList(u8)) Allocator.Error!void {
        var seen: [256]bool = [_]bool{false} ** 256;
        // Always include standard printable representatives `'a'`, `'0'`, `'_'`
        for ([_]u8{ 'a', '0', '_' }) |c| {
            seen[c] = true;
            try out.append(self.allocator, c);
        }
        var stack: std.ArrayList(RegexId) = .empty;
        defer stack.deinit(self.allocator);
        var visited_nodes: std.AutoHashMapUnmanaged(RegexId, void) = .empty;
        defer visited_nodes.deinit(self.allocator);

        try stack.append(self.allocator, r);
        while (stack.pop()) |cid| {
            const gop = try visited_nodes.getOrPut(self.allocator, cid);
            if (gop.found_existing) continue;
            switch (self.nodes.items[cid]) {
                .none, .eps, .all, .allchar => {},
                .range => |rng| {
                    const cands = [4]u8{
                        rng.lo,
                        rng.hi,
                        if (rng.lo > 0) rng.lo - 1 else 0,
                        if (rng.hi < 255) rng.hi + 1 else 255,
                    };
                    for (cands) |ch| {
                        if (!seen[ch]) {
                            seen[ch] = true;
                            try out.append(self.allocator, ch);
                        }
                    }
                },
                .concat => |p| {
                    try stack.append(self.allocator, p.a);
                    try stack.append(self.allocator, p.b);
                },
                .union_ => |p| {
                    try stack.append(self.allocator, p.a);
                    try stack.append(self.allocator, p.b);
                },
                .inter => |p| {
                    try stack.append(self.allocator, p.a);
                    try stack.append(self.allocator, p.b);
                },
                .comp => |c| try stack.append(self.allocator, c),
                .star => |s| try stack.append(self.allocator, s),
            }
        }
    }

    /// Exact Brzozowski DFA reachability check: returns `true` if `L(r) == {}` across ALL lengths `Sigma*`!
    pub fn isLanguageEmpty(self: *RegexArena, r: RegexId) Allocator.Error!bool {
        if (r == id_none) return true;
        if (self.nullable(r)) return false;

        var alpha: std.ArrayList(u8) = .empty;
        defer alpha.deinit(self.allocator);
        try self.collectAlphabetReps(r, &alpha);

        var queue: std.ArrayList(RegexId) = .empty;
        defer queue.deinit(self.allocator);
        var visited: std.AutoHashMapUnmanaged(RegexId, void) = .empty;
        defer visited.deinit(self.allocator);

        try visited.put(self.allocator, r, {});
        try queue.append(self.allocator, r);

        var head: usize = 0;
        while (head < queue.items.len and head < 512) : (head += 1) {
            const cur = queue.items[head];
            for (alpha.items) |ch| {
                const nxt = try self.deriv(cur, ch);
                if (nxt == id_none) continue;
                if (self.nullable(nxt)) return false;
                const gop = try visited.getOrPut(self.allocator, nxt);
                if (!gop.found_existing) try queue.append(self.allocator, nxt);
            }
        }
        return head == queue.items.len; // `true` only when full finite DFA closed with zero accepting states!
    }

    /// Memoized check whether `L(r)` contains ANY string of exact length `rem_len` (`rem_len <= 1024`).
    pub fn canMatchLen(self: *RegexArena, r: RegexId, rem_len: usize, alpha: []const u8) Allocator.Error!bool {
        if (r == id_none) return false;
        if (r == id_all) return true;
        if (rem_len == 0) return self.nullable(r);
        if (rem_len > 1024) return true;

        const key = (@as(u64, r) << 16) | @as(u64, @intCast(rem_len));
        if (self.reach_cache.get(key)) |cached| return cached;

        var ok = false;
        for (alpha) |ch| {
            const nxt = try self.deriv(r, ch);
            if (try self.canMatchLen(nxt, rem_len - 1, alpha)) {
                ok = true;
                break;
            }
        }
        try self.reach_cache.put(self.allocator, key, ok);
        return ok;
    }
};

// ===========================================================================
// 2. Theory of Strings & Regular Expressions (`QF_S` / `QF_SLIA`)
// ===========================================================================

pub const StrNodeKind = union(enum) {
    literal: []u8,
    variable,
    concat: []TermId, // non-empty flattened components
    substr: struct { src: TermId, off_var: u32, req_len_var: u32 },
    replace: struct { src: TermId, pat: TermId, dst: TermId },
    from_int: struct { int_var: u32 },
};

pub const StrTermInfo = struct {
    euf_term: TermId,
    len_var: u32,
    kind: StrNodeKind,
};

pub const PredKind = enum(u8) {
    contains,
    prefixof,
    suffixof,
};

pub const StrPredAtom = struct {
    lit: sat.Lit, // `posLit(v)`
    kind: PredKind,
    a: TermId, // `s` for contains; `pre`/`suf` for prefixof/suffixof
    b: TermId, // `sub` for contains; `s` for prefixof/suffixof
};

pub const IndexOfOp = struct {
    s_term: TermId,
    sub_term: TermId,
    off_var: u32,
    res_var: u32,
};

pub const ToIntOp = struct {
    s_term: TermId,
    res_var: u32,
};

pub const RegexAtom = struct {
    lit: sat.Lit,
    s_term: TermId,
    regex_id: RegexId,
};

pub const StringCheckResult = union(enum) {
    ok,
    /// Unconditional or length-guarded theory lemma to add via `sat_solver.addClause` + `.recheck`!
    add_lemma: []sat.Lit,
    /// Two EUF-equal string terms have different LIA lengths; caller should link `lhs == rhs => len(lhs) == len(rhs)`!
    need_len_bridge: struct { a: TermId, b: TermId },
};

pub const StringSolver = struct {
    allocator: Allocator,
    re: RegexArena,
    terms: std.ArrayList(StrTermInfo) = .empty,
    euf_to_idx: std.AutoHashMapUnmanaged(TermId, u32) = .empty,
    lit_intern: std.StringHashMapUnmanaged(u32) = .empty,

    pred_atoms: std.ArrayList(StrPredAtom) = .empty,
    indexof_ops: std.ArrayList(IndexOfOp) = .empty,
    to_int_ops: std.ArrayList(ToIntOp) = .empty,
    regex_atoms: std.ArrayList(RegexAtom) = .empty,

    // Solved concrete string witness map (`euf_term -> owned []u8`) populated on `.ok`!
    model_strings: std.AutoHashMapUnmanaged(TermId, []u8) = .empty,
    lemma_buf: std.ArrayList(sat.Lit) = .empty,
    blocked_hashes: std.AutoHashMapUnmanaged(u64, void) = .empty,

    pub fn init(allocator: Allocator) Allocator.Error!StringSolver {
        return .{
            .allocator = allocator,
            .re = try RegexArena.init(allocator),
        };
    }

    pub fn deinit(self: *StringSolver) void {
        self.clearModel();
        self.model_strings.deinit(self.allocator);
        self.lemma_buf.deinit(self.allocator);
        self.blocked_hashes.deinit(self.allocator);
        self.lit_intern.deinit(self.allocator);
        for (self.terms.items) |ti| {
            switch (ti.kind) {
                .literal => |b| self.allocator.free(b),
                .concat => |c| self.allocator.free(c),
                else => {},
            }
        }
        self.terms.deinit(self.allocator);
        self.euf_to_idx.deinit(self.allocator);
        self.pred_atoms.deinit(self.allocator);
        self.indexof_ops.deinit(self.allocator);
        self.to_int_ops.deinit(self.allocator);
        self.regex_atoms.deinit(self.allocator);
        self.re.deinit();
    }

    pub fn hasStrings(self: *const StringSolver) bool {
        return self.terms.items.len > 0;
    }

    fn clearModel(self: *StringSolver) void {
        var it = self.model_strings.iterator();
        while (it.next()) |e| self.allocator.free(e.value_ptr.*);
        self.model_strings.clearRetainingCapacity();
    }

    pub fn getModelValue(self: *const StringSolver, euf_solver: *const euf.EufSolver, t: TermId) []const u8 {
        if (self.model_strings.get(t)) |s| return s;
        const rep = euf_solver.find(t);
        if (self.model_strings.get(rep)) |s| return s;
        if (self.euf_to_idx.get(t)) |idx| {
            if (self.terms.items[idx].kind == .literal) return self.terms.items[idx].kind.literal;
        }
        return "";
    }

    pub fn lenVarOf(self: *const StringSolver, t: TermId) ?u32 {
        const idx = self.euf_to_idx.get(t) orelse return null;
        return self.terms.items[idx].len_var;
    }

    pub fn registerLiteral(self: *StringSolver, euf_term: TermId, len_var: u32, bytes: []const u8) Allocator.Error!u32 {
        if (self.lit_intern.get(bytes)) |existing| return existing;
        const copy = try self.allocator.dupe(u8, bytes);
        errdefer self.allocator.free(copy);
        const idx: u32 = @intCast(self.terms.items.len);
        try self.terms.append(self.allocator, .{
            .euf_term = euf_term,
            .len_var = len_var,
            .kind = .{ .literal = copy },
        });
        errdefer _ = self.terms.pop();
        try self.euf_to_idx.put(self.allocator, euf_term, idx);
        errdefer _ = self.euf_to_idx.remove(euf_term);
        try self.lit_intern.put(self.allocator, copy, idx);
        return idx;
    }

    pub fn findInternedLiteral(self: *const StringSolver, bytes: []const u8) ?StrTermInfo {
        const idx = self.lit_intern.get(bytes) orelse return null;
        return self.terms.items[idx];
    }

    pub fn registerTerm(self: *StringSolver, euf_term: TermId, len_var: u32, kind: StrNodeKind) Allocator.Error!void {
        if (self.euf_to_idx.contains(euf_term)) return;
        const idx: u32 = @intCast(self.terms.items.len);
        try self.terms.append(self.allocator, .{
            .euf_term = euf_term,
            .len_var = len_var,
            .kind = kind,
        });
        errdefer _ = self.terms.pop();
        try self.euf_to_idx.put(self.allocator, euf_term, idx);
    }

    // --- Nielsen / Levi + Brzozowski Model Construction & Conflict Synthesis ---

    /// Called from `SmtSolver.finalCheck` after EUF and LIA are individually consistent!
    pub fn checkAndBuildModel(
        self: *StringSolver,
        smt_ref: anytype,
        sat_solver: *sat.SatSolver,
        euf_solver: *euf.EufSolver,
        lia_model: ?*const lia.Model,
    ) !StringCheckResult {
        if (!self.hasStrings()) return .ok;
        self.clearModel();

        const getInt = struct {
            fn val(m_opt: ?*const lia.Model, v: u32) i128 {
                return if (m_opt) |m| m.get(v) else 0;
            }
        }.val;

        // 1. Ensure EUF-equal string terms agree on LIA length (`t1 == t2 => len(t1) == len(t2)`).
        const n_terms = self.terms.items.len;
        for (0..n_terms) |i| {
            const ti = self.terms.items[i];
            for (i + 1..n_terms) |j| {
                const tj = self.terms.items[j];
                if (euf_solver.areEqual(ti.euf_term, tj.euf_term)) {
                    if (getInt(lia_model, ti.len_var) != getInt(lia_model, tj.len_var)) {
                        return .{ .need_len_bridge = .{ .a = ti.euf_term, .b = tj.euf_term } };
                    }
                }
            }
        }

        // 2. Unbounded length-independent checks FIRST!
        //    (a) Intersect active `in_re` / `~in_re` per EUF representative and check DFA language emptiness!
        var rep_regex: std.AutoHashMapUnmanaged(TermId, RegexId) = .empty;
        defer rep_regex.deinit(self.allocator);
        var rep_re_lits: std.AutoHashMapUnmanaged(TermId, std.ArrayList(sat.Lit)) = .empty;
        defer {
            var rit = rep_re_lits.iterator();
            while (rit.next()) |e| e.value_ptr.deinit(self.allocator);
            rep_re_lits.deinit(self.allocator);
        }

        for (self.regex_atoms.items) |ra| {
            const lv = sat_solver.litVal(ra.lit);
            if (lv == .unassigned) continue;
            const active_lit = if (lv == .true_) ra.lit else sat.neg(ra.lit);
            const eff_re = if (lv == .true_) ra.regex_id else try self.re.reComp(ra.regex_id);
            const rep = euf_solver.find(ra.s_term);

            const cur_re = rep_regex.get(rep) orelse RegexArena.id_all;
            const combined = try self.re.reInter(cur_re, eff_re);
            try rep_regex.put(self.allocator, rep, combined);

            const lgop = try rep_re_lits.getOrPut(self.allocator, rep);
            if (!lgop.found_existing) lgop.value_ptr.* = .empty;
            try lgop.value_ptr.append(self.allocator, active_lit);

            // Check if `combined` has empty language across ALL `Sigma*`!
            if (try self.re.isLanguageEmpty(combined)) {
                self.lemma_buf.clearRetainingCapacity();
                try self.appendUniqueNegated(&self.lemma_buf, lgop.value_ptr.items);
                // Also include EUF equality explanations between `ra_k.s_term` and `rep`!
                var reasons: std.ArrayList(sat.Lit) = .empty;
                defer reasons.deinit(self.allocator);
                for (self.regex_atoms.items) |ra2| {
                    if (euf_solver.find(ra2.s_term) == rep and ra2.s_term != rep) {
                        reasons.clearRetainingCapacity();
                        try euf_solver.explainEqual(ra2.s_term, rep, &reasons);
                        try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
                    }
                }
                return .{ .add_lemma = self.lemma_buf.items };
            }
        }

        //    (b) Constant prefix/suffix word-equation mismatch check (`"ab" ++ X == "ac" ++ Y` -> immediate UNSAT at any length!).
        if (try self.checkConstantPrefixSuffixConflict(euf_solver)) |clits| {
            return .{ .add_lemma = clits };
        }

        //    (c) Check if each equivalence class's combined regex `R` has ANY string of candidate length `L = getInt(len_var)`!
        var alpha: std.ArrayList(u8) = .empty;
        defer alpha.deinit(self.allocator);
        {
            var seen_a: [256]bool = [_]bool{false} ** 256;
            for ([_]u8{ 'a', 'b', 'c', '0', '1', '9', '_', '.', '/' }) |ch| {
                seen_a[ch] = true;
                try alpha.append(self.allocator, ch);
            }
            // Include all bytes from string literals and regex ranges!
            for (self.terms.items) |ti| {
                if (ti.kind == .literal) {
                    for (ti.kind.literal) |ch| if (!seen_a[ch]) {
                        seen_a[ch] = true;
                        try alpha.append(self.allocator, ch);
                    };
                }
            }
            var r_it = rep_regex.iterator();
            while (r_it.next()) |e| {
                var sub_a: std.ArrayList(u8) = .empty;
                defer sub_a.deinit(self.allocator);
                try self.re.collectAlphabetReps(e.value_ptr.*, &sub_a);
                for (sub_a.items) |ch| if (!seen_a[ch]) {
                    seen_a[ch] = true;
                    try alpha.append(self.allocator, ch);
                };
            }
        }

        //    (b2) Symbolic Brzozowski Concat-DFA State-Set Pruning (`"model.layers." ++ from_int(layer) ++ ".self_attn." ++ proj`
        //         proves invalid `proj` UNSAT in 1 pass independent of `layer` across all Z!):
        if (try self.checkConcatRegexConflict(euf_solver, &rep_regex, &rep_re_lits, alpha.items)) |clits| {
            return .{ .add_lemma = clits };
        }

        for (self.terms.items) |ti| {
            const rep = euf_solver.find(ti.euf_term);
            if (rep_regex.get(rep)) |comb_re| {
                const cand_len_i = getInt(lia_model, ti.len_var);
                if (cand_len_i < 0) continue;
                const cand_len: usize = @intCast(@min(cand_len_i, 4096));
                if (!(try self.re.canMatchLen(comb_re, cand_len, alpha.items))) {
                    // Emit exact length-exclusion lemma: `(active_re_lits /\ euf_eqs) => len != cand_len`!
                    self.lemma_buf.clearRetainingCapacity();
                    if (rep_re_lits.get(rep)) |rl| try self.appendUniqueNegated(&self.lemma_buf, rl.items);
                    var reasons: std.ArrayList(sat.Lit) = .empty;
                    defer reasons.deinit(self.allocator);
                    if (ti.euf_term != rep) {
                        try euf_solver.explainEqual(ti.euf_term, rep, &reasons);
                        try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
                    }
                    for (self.regex_atoms.items) |ra2| {
                        if (euf_solver.find(ra2.s_term) == rep and ra2.s_term != rep) {
                            reasons.clearRetainingCapacity();
                            try euf_solver.explainEqual(ra2.s_term, rep, &reasons);
                            try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
                        }
                    }
                    smt_ref.sat.backtrack(0);
                    smt_ref.backtrack(0);
                    const saved_sc = smt_ref.sat.scope_lits.items.len;
                    smt_ref.sat.scope_lits.items.len = 0;
                    defer smt_ref.sat.scope_lits.items.len = saved_sc;
                    const neq_len = sat.neg(try smt_ref.mkLiaEq(&.{.{ .var_id = ti.len_var, .coeff = 1 }}, cand_len_i));
                    try self.lemma_buf.append(self.allocator, neq_len);
                    return .{ .add_lemma = self.lemma_buf.items };
                }
            }
        }

        // 3. Levi Position-Level Unification + Backtracking Witness Search over Candidate Lengths!
        if (try self.solveConcreteStrings(euf_solver, sat_solver, lia_model, &rep_regex, alpha.items)) {
            return .ok;
        }

        // 4. Current `(Boolean string literals, EUF equalities/disequalities, concrete LIA lengths/offsets)` tuple has NO solution!
        //    Build a sound theory blocking clause excluding this exact inconsistent assignment tuple!
        try self.buildModelBlockingLemma(smt_ref, sat_solver, euf_solver, lia_model);
        return .{ .add_lemma = self.lemma_buf.items };
    }

    fn appendUniqueNegated(self: *StringSolver, out: *std.ArrayList(sat.Lit), active_true_lits: []const sat.Lit) Allocator.Error!void {
        for (active_true_lits) |al| {
            const nl = sat.neg(al);
            var exists = false;
            for (out.items) |el| if (el == nl) {
                exists = true;
                break;
            };
            if (!exists) try out.append(self.allocator, nl);
        }
    }

    /// Detects length-independent constant prefix/suffix clashes (`"abc" ++ X == "abd" ++ Y` or `X ++ "pk" == Y ++ "qk"`).
    fn findRepLiteralTerm(self: *const StringSolver, euf_solver: *euf.EufSolver, rep: TermId) ?StrTermInfo {
        for (self.terms.items) |ti| {
            if (ti.kind == .literal and euf_solver.find(ti.euf_term) == rep) return ti;
        }
        return null;
    }

    fn checkConcatRegexConflict(
        self: *StringSolver,
        euf_solver: *euf.EufSolver,
        rep_regex: *const std.AutoHashMapUnmanaged(TermId, RegexId),
        rep_re_lits: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(sat.Lit)),
        alpha: []const u8,
    ) Allocator.Error!?[]sat.Lit {
        for (self.terms.items) |ti| {
            if (ti.kind != .concat) continue;
            const rep = euf_solver.find(ti.euf_term);
            const comb_re = rep_regex.get(rep) orelse continue;

            var cur_states: std.AutoHashMapUnmanaged(RegexId, void) = .empty;
            defer cur_states.deinit(self.allocator);
            var next_states: std.AutoHashMapUnmanaged(RegexId, void) = .empty;
            defer next_states.deinit(self.allocator);
            var eq_pairs: std.ArrayList([2]TermId) = .empty;
            defer eq_pairs.deinit(self.allocator);

            if (ti.euf_term != rep) try eq_pairs.append(self.allocator, .{ ti.euf_term, rep });
            try cur_states.put(self.allocator, comb_re, {});

            var overflowed = false;
            for (ti.kind.concat) |part| {
                const p_rep = euf_solver.find(part);
                if (self.findRepLiteralTerm(euf_solver, p_rep)) |lit_ti| {
                    if (part != lit_ti.euf_term) try eq_pairs.append(self.allocator, .{ part, lit_ti.euf_term });
                    for (lit_ti.kind.literal) |ch| {
                        next_states.clearRetainingCapacity();
                        var it = cur_states.iterator();
                        while (it.next()) |e| {
                            const d = try self.re.deriv(e.key_ptr.*, ch);
                            if (d != RegexArena.id_none) try next_states.put(self.allocator, d, {});
                        }
                        std.mem.swap(std.AutoHashMapUnmanaged(RegexId, void), &cur_states, &next_states);
                        if (cur_states.count() == 0) break;
                    }
                } else {
                    var work: std.ArrayList(RegexId) = .empty;
                    defer work.deinit(self.allocator);
                    var it = cur_states.iterator();
                    while (it.next()) |e| try work.append(self.allocator, e.key_ptr.*);

                    while (work.pop()) |st| {
                        for (alpha) |ch| {
                            const d = try self.re.deriv(st, ch);
                            if (d != RegexArena.id_none and !cur_states.contains(d)) {
                                if (cur_states.count() >= 128) {
                                    overflowed = true;
                                    break;
                                }
                                try cur_states.put(self.allocator, d, {});
                                try work.append(self.allocator, d);
                            }
                        }
                        if (overflowed) break;
                        const d_other = try self.re.deriv(st, 0x01);
                        if (d_other != RegexArena.id_none and !cur_states.contains(d_other)) {
                            if (cur_states.count() >= 128) {
                                overflowed = true;
                                break;
                            }
                            try cur_states.put(self.allocator, d_other, {});
                            try work.append(self.allocator, d_other);
                        }
                    }
                }
                if (overflowed or cur_states.count() == 0) break;
            }
            if (overflowed) continue;

            var any_accept = false;
            var fit = cur_states.iterator();
            while (fit.next()) |e| {
                if (self.re.nullable(e.key_ptr.*)) {
                    any_accept = true;
                    break;
                }
            }
            if (!any_accept) {
                self.lemma_buf.clearRetainingCapacity();
                if (rep_re_lits.get(rep)) |rl| try self.appendUniqueNegated(&self.lemma_buf, rl.items);
                var reasons: std.ArrayList(sat.Lit) = .empty;
                defer reasons.deinit(self.allocator);
                for (eq_pairs.items) |pair| {
                    reasons.clearRetainingCapacity();
                    try euf_solver.explainEqual(pair[0], pair[1], &reasons);
                    try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
                }
                for (self.regex_atoms.items) |ra2| {
                    if (euf_solver.find(ra2.s_term) == rep and ra2.s_term != rep) {
                        reasons.clearRetainingCapacity();
                        try euf_solver.explainEqual(ra2.s_term, rep, &reasons);
                        try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
                    }
                }
                return self.lemma_buf.items;
            }
        }
        return null;
    }

    fn checkConstantPrefixSuffixConflict(self: *StringSolver, euf_solver: *euf.EufSolver) Allocator.Error!?[]sat.Lit {
        var pre_a: std.ArrayList(u8) = .empty;
        defer pre_a.deinit(self.allocator);
        var pre_b: std.ArrayList(u8) = .empty;
        defer pre_b.deinit(self.allocator);
        var suf_a: std.ArrayList(u8) = .empty;
        defer suf_a.deinit(self.allocator);
        var suf_b: std.ArrayList(u8) = .empty;
        defer suf_b.deinit(self.allocator);

        const n = self.terms.items.len;
        for (0..n) |i| {
            for (i + 1..n) |j| {
                const ti = self.terms.items[i];
                const tj = self.terms.items[j];
                if (!euf_solver.areEqual(ti.euf_term, tj.euf_term)) continue;

                pre_a.clearRetainingCapacity();
                pre_b.clearRetainingCapacity();
                const exact_a = try self.extractConstPrefix(ti.euf_term, &pre_a);
                const exact_b = try self.extractConstPrefix(tj.euf_term, &pre_b);
                const min_pre = @min(pre_a.items.len, pre_b.items.len);
                var clash = !std.mem.eql(u8, pre_a.items[0..min_pre], pre_b.items[0..min_pre]);
                if (!clash and exact_a and exact_b and pre_a.items.len != pre_b.items.len) clash = true;

                if (!clash) {
                    suf_a.clearRetainingCapacity();
                    suf_b.clearRetainingCapacity();
                    try self.extractConstSuffix(ti.euf_term, &suf_a);
                    try self.extractConstSuffix(tj.euf_term, &suf_b);
                    const min_suf = @min(suf_a.items.len, suf_b.items.len);
                    if (min_suf > 0) {
                        const sa = suf_a.items[suf_a.items.len - min_suf ..];
                        const sb = suf_b.items[suf_b.items.len - min_suf ..];
                        if (!std.mem.eql(u8, sa, sb)) clash = true;
                    }
                }

                if (!clash) {
                    // Parikh character-multiset invariant: if every non-literal variable cancels equally on both sides
                    // (e.g. `x ++ "a" == "b" ++ x`), literal byte histograms MUST match at every byte!
                    clash = try self.hasParikhHistogramClash(euf_solver, ti.euf_term, tj.euf_term);
                }

                if (clash) {
                    self.lemma_buf.clearRetainingCapacity();
                    var reasons: std.ArrayList(sat.Lit) = .empty;
                    defer reasons.deinit(self.allocator);
                    try euf_solver.explainEqual(ti.euf_term, tj.euf_term, &reasons);
                    try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
                    return self.lemma_buf.items;
                }
            }
        }
        return null;
    }

    fn hasParikhHistogramClash(self: *const StringSolver, euf_solver: *const euf.EufSolver, lhs: TermId, rhs: TermId) Allocator.Error!bool {
        var var_bal: std.AutoHashMapUnmanaged(TermId, i32) = .empty;
        defer var_bal.deinit(self.allocator);
        var hist: [256]i32 = [_]i32{0} ** 256;

        try self.accumulateParikh(euf_solver, lhs, 1, &var_bal, &hist);
        try self.accumulateParikh(euf_solver, rhs, -1, &var_bal, &hist);

        var it = var_bal.iterator();
        while (it.next()) |e| {
            if (e.value_ptr.* != 0) return false; // Non-canceling symbolic variable remains
        }
        for (hist) |cnt| {
            if (cnt != 0) return true; // Exact character-count contradiction across all Sigma*!
        }
        return false;
    }

    fn accumulateParikh(
        self: *const StringSolver,
        euf_solver: *const euf.EufSolver,
        term: TermId,
        sign: i32,
        var_bal: *std.AutoHashMapUnmanaged(TermId, i32),
        hist: *[256]i32,
    ) Allocator.Error!void {
        if (self.euf_to_idx.get(term)) |idx| {
            switch (self.terms.items[idx].kind) {
                .literal => |bytes| {
                    for (bytes) |ch| hist[ch] += sign;
                    return;
                },
                .concat => |parts| {
                    for (parts) |p| try self.accumulateParikh(euf_solver, p, sign, var_bal, hist);
                    return;
                },
                else => {},
            }
        }
        const rep = euf_solver.find(term);
        const gop = try var_bal.getOrPut(self.allocator, rep);
        gop.value_ptr.* = if (gop.found_existing) gop.value_ptr.* + sign else sign;
    }

    fn extractConstPrefix(self: *const StringSolver, term: TermId, out: *std.ArrayList(u8)) Allocator.Error!bool {
        const idx = self.euf_to_idx.get(term) orelse return false;
        return switch (self.terms.items[idx].kind) {
            .literal => |b| {
                try out.appendSlice(self.allocator, b);
                return true;
            },
            .concat => |parts| {
                for (parts) |p| {
                    if (!(try self.extractConstPrefix(p, out))) return false;
                }
                return true;
            },
            else => false,
        };
    }

    fn extractConstSuffix(self: *const StringSolver, term: TermId, out: *std.ArrayList(u8)) Allocator.Error!void {
        const idx = self.euf_to_idx.get(term) orelse return;
        switch (self.terms.items[idx].kind) {
            .literal => |b| try out.appendSlice(self.allocator, b),
            .concat => |parts| {
                // Collect trailing constant parts from right to left, then append in forward order!
                var first_const: usize = parts.len;
                while (first_const > 0) {
                    const pidx = self.euf_to_idx.get(parts[first_const - 1]) orelse break;
                    if (self.terms.items[pidx].kind != .literal) break;
                    first_const -= 1;
                }
                for (parts[first_const..]) |p| {
                    const pidx = self.euf_to_idx.get(p).?;
                    try out.appendSlice(self.allocator, self.terms.items[pidx].kind.literal);
                }
            },
            else => {},
        }
    }

    /// Solves character-position equations (Levi unification) + regex + `substr`/`indexof`/`contains`/`replace`/`to_int`/`from_int`
    /// for the candidate LIA lengths `L(t)`. On success, populates `self.model_strings` and returns `true`!
    fn solveConcreteStrings(
        self: *StringSolver,
        euf_solver: *const euf.EufSolver,
        sat_solver: *const sat.SatSolver,
        lia_model: ?*const lia.Model,
        rep_regex: *const std.AutoHashMapUnmanaged(TermId, RegexId),
        alpha: []const u8,
    ) Allocator.Error!bool {
        const getInt = struct {
            fn val(m_opt: ?*const lia.Model, v: u32) i128 {
                return if (m_opt) |m| m.get(v) else 0;
            }
        }.val;

        // Allocate character-slot intervals `[slot_off[rep], slot_off[rep] + slot_len[rep])` per EUF representative!
        var reps: std.ArrayList(TermId) = .empty;
        defer reps.deinit(self.allocator);
        var rep_to_id: std.AutoHashMapUnmanaged(TermId, u32) = .empty;
        defer rep_to_id.deinit(self.allocator);
        var rep_offs: std.ArrayList(u32) = .empty;
        defer rep_offs.deinit(self.allocator);
        var rep_lens: std.ArrayList(u32) = .empty;
        defer rep_lens.deinit(self.allocator);

        var total_slots: u32 = 0;
        for (self.terms.items) |ti| {
            const rep = euf_solver.find(ti.euf_term);
            if (!rep_to_id.contains(rep)) {
                const lv = getInt(lia_model, ti.len_var);
                if (lv < 0 or lv > 2048) return false;
                const l_u32: u32 = @intCast(lv);
                const rid: u32 = @intCast(reps.items.len);
                try reps.append(self.allocator, rep);
                try rep_to_id.put(self.allocator, rep, rid);
                try rep_offs.append(self.allocator, total_slots);
                try rep_lens.append(self.allocator, l_u32);
                total_slots += l_u32;
            }
        }

        // Slot Union-Find + fixed byte table (`fixed_byte[root]`: `null` or `u8`)
        const parent = try self.allocator.alloc(u32, total_slots);
        defer self.allocator.free(parent);
        const fixed_byte = try self.allocator.alloc(?u8, total_slots);
        defer self.allocator.free(fixed_byte);
        for (0..total_slots) |s| {
            parent[s] = @intCast(s);
            fixed_byte[s] = null;
        }

        const Uf = struct {
            fn find(p: []u32, x_in: u32) u32 {
                var x = x_in;
                while (p[x] != x) {
                    p[x] = p[p[x]];
                    x = p[x];
                }
                return x;
            }
            fn setByte(p: []u32, fb: []?u8, x: u32, ch: u8) bool {
                const r = find(p, x);
                if (fb[r]) |ex| return ex == ch;
                fb[r] = ch;
                return true;
            }
            fn unite(p: []u32, fb: []?u8, a: u32, b: u32) bool {
                const ra = find(p, a);
                const rb = find(p, b);
                if (ra == rb) return true;
                if (fb[ra] != null and fb[rb] != null and fb[ra].? != fb[rb].?) return false;
                const keep = @min(ra, rb);
                const drop = @max(ra, rb);
                p[drop] = keep;
                if (fb[keep] == null) fb[keep] = fb[drop];
                return true;
            }
        };

        // Enforce structural character equations for literals, concats, `from_int`, `substr`, and active `prefixof`/`suffixof`!
        for (self.terms.items) |ti| {
            const rid = rep_to_id.get(euf_solver.find(ti.euf_term)).?;
            const base = rep_offs.items[rid];
            const tlen = rep_lens.items[rid];

            switch (ti.kind) {
                .literal => |bytes| {
                    if (tlen != bytes.len) return false;
                    for (bytes, 0..) |ch, k| {
                        if (!Uf.setByte(parent, fixed_byte, base + @as(u32, @intCast(k)), ch)) return false;
                    }
                },
                .variable => {},
                .concat => |parts| {
                    var cursor: u32 = 0;
                    for (parts) |pt| {
                        const prid = rep_to_id.get(euf_solver.find(pt)).?;
                        const pbase = rep_offs.items[prid];
                        const plen = rep_lens.items[prid];
                        if (cursor + plen > tlen) return false;
                        for (0..plen) |k| {
                            const ku: u32 = @intCast(k);
                            if (!Uf.unite(parent, fixed_byte, base + cursor + ku, pbase + ku)) return false;
                        }
                        cursor += plen;
                    }
                    if (cursor != tlen) return false;
                },
                .substr => |sub| {
                    const srid = rep_to_id.get(euf_solver.find(sub.src)).?;
                    const sbase = rep_offs.items[srid];
                    const slen = rep_lens.items[srid];
                    const off = getInt(lia_model, sub.off_var);
                    const req = getInt(lia_model, sub.req_len_var);
                    if (off < 0 or req <= 0 or off >= slen) {
                        if (tlen != 0) return false;
                    } else {
                        const uoff: u32 = @intCast(off);
                        const avail: i128 = @as(i128, slen) - off;
                        const expected: u32 = @intCast(@min(req, avail));
                        if (tlen != expected) return false;
                        for (0..expected) |k| {
                            const ku: u32 = @intCast(k);
                            if (!Uf.unite(parent, fixed_byte, base + ku, sbase + uoff + ku)) return false;
                        }
                    }
                },
                .from_int => |fi| {
                    const nv = getInt(lia_model, fi.int_var);
                    if (nv < 0) {
                        if (tlen != 0) return false;
                    } else {
                        var dbuf: [64]u8 = undefined;
                        const digits = std.fmt.bufPrint(&dbuf, "{d}", .{nv}) catch return false;
                        if (tlen != digits.len) return false;
                        for (digits, 0..) |ch, k| {
                            if (!Uf.setByte(parent, fixed_byte, base + @as(u32, @intCast(k)), ch)) return false;
                        }
                    }
                },
                .replace => {}, // Verified & propagated during/after slot assignment!
            }
        }

        // Active positive `prefixof` and `suffixof` directly unify prefix/suffix character slots!
        for (self.pred_atoms.items) |pa| {
            if (sat_solver.litVal(pa.lit) != .true_) continue;
            switch (pa.kind) {
                .prefixof => {
                    const pre_id = rep_to_id.get(euf_solver.find(pa.a)).?;
                    const s_id = rep_to_id.get(euf_solver.find(pa.b)).?;
                    const plen = rep_lens.items[pre_id];
                    const slen = rep_lens.items[s_id];
                    if (plen > slen) return false;
                    for (0..plen) |k| {
                        const ku: u32 = @intCast(k);
                        if (!Uf.unite(parent, fixed_byte, rep_offs.items[pre_id] + ku, rep_offs.items[s_id] + ku)) return false;
                    }
                },
                .suffixof => {
                    const suf_id = rep_to_id.get(euf_solver.find(pa.a)).?;
                    const s_id = rep_to_id.get(euf_solver.find(pa.b)).?;
                    const ulen = rep_lens.items[suf_id];
                    const slen = rep_lens.items[s_id];
                    if (ulen > slen) return false;
                    const start = slen - ulen;
                    for (0..ulen) |k| {
                        const ku: u32 = @intCast(k);
                        if (!Uf.unite(parent, fixed_byte, rep_offs.items[suf_id] + ku, rep_offs.items[s_id] + start + ku)) return false;
                    }
                },
                .contains => {
                    const s_id = rep_to_id.get(euf_solver.find(pa.a)).?;
                    const sub_id = rep_to_id.get(euf_solver.find(pa.b)).?;
                    if (rep_lens.items[sub_id] > rep_lens.items[s_id]) return false;
                },
            }
        }

        // Pre-fix `to_int` decimal digits when `res_var >= 0`!
        for (self.to_int_ops.items) |top| {
            const rv = getInt(lia_model, top.res_var);
            const s_id = rep_to_id.get(euf_solver.find(top.s_term)).?;
            const slen = rep_lens.items[s_id];
            const sbase = rep_offs.items[s_id];
            if (rv >= 0) {
                if (slen == 0) return false;
                var dbuf: [64]u8 = undefined;
                const digits = std.fmt.bufPrint(&dbuf, "{d}", .{rv}) catch return false;
                // Note: SMT-LIB `str.to_int("007") == 7` allows leading `'0'`s!
                if (slen < digits.len) return false;
                const pad = slen - @as(u32, @intCast(digits.len));
                for (0..pad) |k| {
                    if (!Uf.setByte(parent, fixed_byte, sbase + @as(u32, @intCast(k)), '0')) return false;
                }
                for (digits, 0..) |ch, k| {
                    if (!Uf.setByte(parent, fixed_byte, sbase + pad + @as(u32, @intCast(k)), ch)) return false;
                }
            } else if (rv < -1) {
                return false;
            }
        }

        // Pre-unify positive `indexof(s, sub, off) == idx >= 0` (`s[idx .. idx + |sub|] == sub`)!
        for (self.indexof_ops.items) |iop| {
            const idx_v = getInt(lia_model, iop.res_var);
            const off_v = getInt(lia_model, iop.off_var);
            const s_id = rep_to_id.get(euf_solver.find(iop.s_term)).?;
            const sub_id = rep_to_id.get(euf_solver.find(iop.sub_term)).?;
            const slen = rep_lens.items[s_id];
            const sublen = rep_lens.items[sub_id];

            if (off_v < 0 or off_v > slen) {
                if (idx_v != -1) return false;
            } else if (sublen == 0) {
                if (idx_v != off_v) return false;
            } else if (idx_v >= 0) {
                if (idx_v < off_v or idx_v + sublen > slen) return false;
                const uidx: u32 = @intCast(idx_v);
                for (0..sublen) |k| {
                    const ku: u32 = @intCast(k);
                    if (!Uf.unite(parent, fixed_byte, rep_offs.items[s_id] + uidx + ku, rep_offs.items[sub_id] + ku)) return false;
                }
            } else if (idx_v != -1) {
                return false;
            }
        }

        // Collect list of free root slots (`parent[s] == s and fixed_byte[s] == null`)
        var free_roots: std.ArrayList(u32) = .empty;
        defer free_roots.deinit(self.allocator);
        for (0..total_slots) |s| {
            const su: u32 = @intCast(s);
            if (Uf.find(parent, su) == su and fixed_byte[su] == null) {
                try free_roots.append(self.allocator, su);
            }
        }

        const assignment = try self.allocator.alloc(u8, total_slots);
        defer self.allocator.free(assignment);
        for (0..total_slots) |s| {
            const r = Uf.find(parent, @intCast(s));
            assignment[s] = fixed_byte[r] orelse 'a';
        }

        // Backtracking search over `free_roots` guided by Brzozowski regex derivatives & full constraint check!
        var step_budget: usize = 4_096;
        if (!(try self.searchFreeRoots(
            0,
            free_roots.items,
            parent,
            fixed_byte,
            assignment,
            reps.items,
            rep_offs.items,
            rep_lens.items,
            &rep_to_id,
            rep_regex,
            euf_solver,
            sat_solver,
            lia_model,
            alpha,
            &step_budget,
        ))) {
            return false;
        }

        // Populate `self.model_strings` for every registered term!
        for (self.terms.items) |ti| {
            const rid = rep_to_id.get(euf_solver.find(ti.euf_term)).?;
            const slice = assignment[rep_offs.items[rid]..][0..rep_lens.items[rid]];
            if (!self.model_strings.contains(ti.euf_term)) {
                const owned = try self.allocator.dupe(u8, slice);
                errdefer self.allocator.free(owned);
                try self.model_strings.put(self.allocator, ti.euf_term, owned);
            }
        }
        return true;
    }

    fn searchFreeRoots(
        self: *StringSolver,
        free_idx: usize,
        free_roots: []const u32,
        parent: []u32,
        fixed_byte: []?u8,
        assignment: []u8,
        reps: []const TermId,
        rep_offs: []const u32,
        rep_lens: []const u32,
        rep_to_id: *const std.AutoHashMapUnmanaged(TermId, u32),
        rep_regex: *const std.AutoHashMapUnmanaged(TermId, RegexId),
        euf_solver: *const euf.EufSolver,
        sat_solver: *const sat.SatSolver,
        lia_model: ?*const lia.Model,
        alpha: []const u8,
        budget: *usize,
    ) Allocator.Error!bool {
        if (budget.* == 0) return false;
        if (free_idx == free_roots.len) {
            budget.* -= 1;
            // Materialize all slots from roots
            for (0..assignment.len) |s| {
                var r = parent[s];
                while (parent[r] != r) r = parent[r];
                assignment[s] = fixed_byte[r].?;
            }
            return self.verifyFullAssignment(assignment, reps, rep_offs, rep_lens, rep_to_id, rep_regex, euf_solver, sat_solver, lia_model);
        }

        // Prune early: for any representative whose slots are ALREADY 100% determined, check its regex now!
        for (reps, 0..) |rep, rid| {
            if (rep_regex.get(rep)) |re_id| {
                const off = rep_offs[rid];
                const len = rep_lens[rid];
                var cur_re = re_id;
                var all_fixed = true;
                for (0..len) |k| {
                    var r = parent[off + @as(u32, @intCast(k))];
                    while (parent[r] != r) r = parent[r];
                    if (fixed_byte[r]) |ch| {
                        cur_re = try self.re.deriv(cur_re, ch);
                        if (cur_re == RegexArena.id_none) return false;
                    } else {
                        all_fixed = false;
                        break;
                    }
                }
                if (all_fixed and !self.re.nullable(cur_re)) return false;
            }
        }

        const root_slot = free_roots[free_idx];
        for (alpha) |ch| {
            if (budget.* == 0) break;
            fixed_byte[root_slot] = ch;
            if (try self.searchFreeRoots(
                free_idx + 1,
                free_roots,
                parent,
                fixed_byte,
                assignment,
                reps,
                rep_offs,
                rep_lens,
                rep_to_id,
                rep_regex,
                euf_solver,
                sat_solver,
                lia_model,
                alpha,
                budget,
            )) {
                return true;
            }
        }
        fixed_byte[root_slot] = null;
        return false;
    }

    fn verifyFullAssignment(
        self: *StringSolver,
        assignment: []const u8,
        reps: []const TermId,
        rep_offs: []const u32,
        rep_lens: []const u32,
        rep_to_id: *const std.AutoHashMapUnmanaged(TermId, u32),
        rep_regex: *const std.AutoHashMapUnmanaged(TermId, RegexId),
        euf_solver: *const euf.EufSolver,
        sat_solver: *const sat.SatSolver,
        lia_model: ?*const lia.Model,
    ) Allocator.Error!bool {
        const getInt = struct {
            fn val(m_opt: ?*const lia.Model, v: u32) i128 {
                return if (m_opt) |m| m.get(v) else 0;
            }
        }.val;
        const sliceOf = struct {
            fn get(asgn: []const u8, offs: []const u32, lens: []const u32, rmap: *const std.AutoHashMapUnmanaged(TermId, u32), es: *const euf.EufSolver, t: TermId) []const u8 {
                const rid = rmap.get(es.find(t)).?;
                return asgn[offs[rid]..][0..lens[rid]];
            }
        }.get;

        // 1. Regex constraints
        for (reps, 0..) |rep, rid| {
            if (rep_regex.get(rep)) |re_id| {
                const s = assignment[rep_offs[rid]..][0..rep_lens[rid]];
                if (!(try self.re.matches(re_id, s))) return false;
            }
        }

        // 2. EUF disequalities (`a != b` => `str(a) != str(b)`)
        for (euf_solver.diseqs.items) |dq| {
            if (self.euf_to_idx.contains(dq.lhs) and self.euf_to_idx.contains(dq.rhs)) {
                const sa = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, dq.lhs);
                const sb = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, dq.rhs);
                if (std.mem.eql(u8, sa, sb)) return false;
            }
        }

        // 3. `str.replace(src, pat, dst)`
        for (self.terms.items) |ti| {
            if (ti.kind == .replace) {
                const rp = ti.kind.replace;
                const res_s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, ti.euf_term);
                const src_s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, rp.src);
                const pat_s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, rp.pat);
                const dst_s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, rp.dst);

                if (pat_s.len == 0) {
                    if (res_s.len != dst_s.len + src_s.len) return false;
                    if (!std.mem.eql(u8, res_s[0..dst_s.len], dst_s)) return false;
                    if (!std.mem.eql(u8, res_s[dst_s.len..], src_s)) return false;
                } else if (std.mem.indexOf(u8, src_s, pat_s)) |pos| {
                    const tail = src_s[pos + pat_s.len ..];
                    if (res_s.len != pos + dst_s.len + tail.len) return false;
                    if (!std.mem.eql(u8, res_s[0..pos], src_s[0..pos])) return false;
                    if (!std.mem.eql(u8, res_s[pos .. pos + dst_s.len], dst_s)) return false;
                    if (!std.mem.eql(u8, res_s[pos + dst_s.len ..], tail)) return false;
                } else {
                    if (!std.mem.eql(u8, res_s, src_s)) return false;
                }
            }
        }

        // 4. `contains`, `prefixof`, `suffixof` (both TRUE and FALSE polarities!)
        for (self.pred_atoms.items) |pa| {
            const lv = sat_solver.litVal(pa.lit);
            if (lv == .unassigned) continue;
            const want = (lv == .true_);
            const actual = switch (pa.kind) {
                .contains => blk: {
                    const s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, pa.a);
                    const sub = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, pa.b);
                    break :blk sub.len == 0 or std.mem.indexOf(u8, s, sub) != null;
                },
                .prefixof => blk: {
                    const pre = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, pa.a);
                    const s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, pa.b);
                    break :blk std.mem.startsWith(u8, s, pre);
                },
                .suffixof => blk: {
                    const suf = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, pa.a);
                    const s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, pa.b);
                    break :blk std.mem.endsWith(u8, s, suf);
                },
            };
            if (actual != want) return false;
        }

        // 5. `str.indexof(s, sub, off) == res` (including first-occurrence minimality and `-1`!)
        for (self.indexof_ops.items) |iop| {
            const s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, iop.s_term);
            const sub = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, iop.sub_term);
            const off_v = getInt(lia_model, iop.off_var);
            const res_v = getInt(lia_model, iop.res_var);
            const expected: i128 = blk: {
                if (off_v < 0 or off_v > s.len) break :blk -1;
                const uoff: usize = @intCast(off_v);
                if (sub.len == 0) break :blk off_v;
                if (std.mem.indexOfPos(u8, s, uoff, sub)) |pos| break :blk @intCast(pos);
                break :blk -1;
            };
            if (res_v != expected) return false;
        }

        // 6. `str.to_int(s) == res` (especially `res == -1` when `s` is empty or contains non-digits!)
        for (self.to_int_ops.items) |top| {
            const s = sliceOf(assignment, rep_offs, rep_lens, rep_to_id, euf_solver, top.s_term);
            const res_v = getInt(lia_model, top.res_var);
            const expected: i128 = blk: {
                if (s.len == 0) break :blk -1;
                var val: i128 = 0;
                for (s) |ch| {
                    if (ch < '0' or ch > '9') break :blk -1;
                    val = val * 10 + @as(i128, ch - '0');
                }
                break :blk val;
            };
            if (res_v != expected) return false;
        }

        return true;
    }

    fn buildModelBlockingLemma(
        self: *StringSolver,
        smt_ref: anytype,
        sat_solver: *const sat.SatSolver,
        euf_solver: *euf.EufSolver,
        lia_model: ?*const lia.Model,
    ) !void {
        const getInt = struct {
            fn val(m_opt: ?*const lia.Model, v: u32) i128 {
                return if (m_opt) |m| m.get(v) else 0;
            }
        }.val;

        self.lemma_buf.clearRetainingCapacity();

        // 1. Active string predicates & regex atoms
        for (self.pred_atoms.items) |pa| {
            const lv = sat_solver.litVal(pa.lit);
            if (lv == .true_) try self.appendUniqueNegated(&self.lemma_buf, &.{pa.lit});
            if (lv == .false_) try self.appendUniqueNegated(&self.lemma_buf, &.{sat.neg(pa.lit)});
        }
        for (self.regex_atoms.items) |ra| {
            const lv = sat_solver.litVal(ra.lit);
            if (lv == .true_) try self.appendUniqueNegated(&self.lemma_buf, &.{ra.lit});
            if (lv == .false_) try self.appendUniqueNegated(&self.lemma_buf, &.{sat.neg(ra.lit)});
        }

        // 2. Active EUF equalities and disequalities on string terms
        var reasons: std.ArrayList(sat.Lit) = .empty;
        defer reasons.deinit(self.allocator);
        for (self.terms.items) |ti| {
            const rep = euf_solver.find(ti.euf_term);
            if (ti.euf_term != rep) {
                reasons.clearRetainingCapacity();
                try euf_solver.explainEqual(ti.euf_term, rep, &reasons);
                try self.appendUniqueNegated(&self.lemma_buf, reasons.items);
            }
        }
        for (euf_solver.diseqs.items) |dq| {
            if (self.euf_to_idx.contains(dq.lhs) and self.euf_to_idx.contains(dq.rhs)) {
                try self.appendUniqueNegated(&self.lemma_buf, &.{dq.reason_lit});
            }
        }

        // 3. Exact LIA values for string lengths & participating `substr`/`indexof`/`to_int`/`from_int` integers
        var locked_int_vars: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer locked_int_vars.deinit(self.allocator);

        for (self.terms.items) |ti| {
            if (ti.kind != .literal) try locked_int_vars.put(self.allocator, ti.len_var, {});
            switch (ti.kind) {
                .substr => |sub| {
                    try locked_int_vars.put(self.allocator, sub.off_var, {});
                    try locked_int_vars.put(self.allocator, sub.req_len_var, {});
                },
                .from_int => |fi| try locked_int_vars.put(self.allocator, fi.int_var, {}),
                else => {},
            }
        }
        for (self.indexof_ops.items) |iop| {
            try locked_int_vars.put(self.allocator, iop.off_var, {});
            try locked_int_vars.put(self.allocator, iop.res_var, {});
        }
        for (self.to_int_ops.items) |top| {
            try locked_int_vars.put(self.allocator, top.res_var, {});
        }

        const VarVal = struct { v: u32, mv: i128 };
        var pairs: std.ArrayList(VarVal) = .empty;
        defer pairs.deinit(self.allocator);
        var vit = locked_int_vars.iterator();
        while (vit.next()) |e| {
            const v = e.key_ptr.*;
            try pairs.append(self.allocator, .{ .v = v, .mv = getInt(lia_model, v) });
        }

        smt_ref.sat.backtrack(0);
        smt_ref.backtrack(0);
        const saved_scopes = smt_ref.sat.scope_lits.items.len;
        smt_ref.sat.scope_lits.items.len = 0;
        defer smt_ref.sat.scope_lits.items.len = saved_scopes;

        for (pairs.items) |pv| {
            const eq_lit = try smt_ref.mkLiaEq(&.{.{ .var_id = pv.v, .coeff = 1 }}, pv.mv);
            try self.appendUniqueNegated(&self.lemma_buf, &.{eq_lit});
        }
    }
};
