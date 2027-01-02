const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");

/// AIG literal: `(node_id << 1) | inverted`.
/// `aig_false = 0`, `aig_true = 1`.
pub const AigLit = u32;
pub const aig_false: AigLit = 0;
pub const aig_true: AigLit = 1;

pub inline fn aigNot(l: AigLit) AigLit {
    return l ^ 1;
}

pub inline fn aigNode(l: AigLit) u32 {
    return l >> 1;
}

pub inline fn aigIsInv(l: AigLit) bool {
    return (l & 1) != 0;
}

pub const BvError = Allocator.Error || error{
    WidthMismatch,
    InvalidWidth,
    InvalidExtract,
};

pub const AigGate = struct {
    lhs: AigLit, // canonical lhs < rhs
    rhs: AigLit,
};

pub const AigNode = union(enum) {
    const_zero,
    input: u32,
    and_gate: AigGate,
};

/// Structurally hashconsed And-Inverter Graph (AIG) with constant propagation,
/// complement-edge simplification, and lazy Tseitin bit-blasting into `SatSolver`.
pub const Aig = struct {
    allocator: Allocator,
    nodes: std.ArrayList(AigNode) = .empty,
    and_map: std.AutoHashMapUnmanaged(u64, AigLit) = .empty,
    // Memoized AIG node -> SAT literal mapping during Tseitin lowering.
    sat_map: std.ArrayList(sat.Lit) = .empty,
    // Owned per-solver scratch, provisioned with nodes so model queries allocate
    // nothing. Recomputed on each lazy evaluation: no stale values across pop.
    model_scratch: std.ArrayList(bool) = .empty,
    num_inputs: u32 = 0,

    pub fn init(allocator: Allocator) Allocator.Error!Aig {
        var g: Aig = .{ .allocator = allocator };
        errdefer g.deinit();
        try g.appendNode(.const_zero); // node 0 = false/true
        return g;
    }

    pub fn deinit(self: *Aig) void {
        self.nodes.deinit(self.allocator);
        self.and_map.deinit(self.allocator);
        self.sat_map.deinit(self.allocator);
        self.model_scratch.deinit(self.allocator);
    }

    fn appendNode(self: *Aig, node: AigNode) Allocator.Error!void {
        try self.nodes.ensureUnusedCapacity(self.allocator, 1);
        try self.model_scratch.ensureUnusedCapacity(self.allocator, 1);
        self.nodes.appendAssumeCapacity(node);
        self.model_scratch.appendAssumeCapacity(false);
    }

    pub fn newInput(self: *Aig) Allocator.Error!AigLit {
        const node_id: u32 = @intCast(self.nodes.items.len);
        const inp_id = self.num_inputs;
        try self.appendNode(.{ .input = inp_id });
        self.num_inputs += 1;
        return node_id << 1;
    }

    pub fn mkAnd(self: *Aig, a_in: AigLit, b_in: AigLit) Allocator.Error!AigLit {
        if (a_in == aig_false or b_in == aig_false) return aig_false;
        if (a_in == aig_true) return b_in;
        if (b_in == aig_true) return a_in;
        if (a_in == b_in) return a_in;
        if (a_in == aigNot(b_in)) return aig_false;

        // 1-level AIG Boolean absorption / contradiction (`(x & y) & x -> x & y`, `(x & y) & ~x -> 0`, `~(x & y) & x -> ~y & x`)!
        if (self.nodes.items[aigNode(a_in)] == .and_gate) {
            const g = self.nodes.items[aigNode(a_in)].and_gate;
            if (!aigIsInv(a_in)) {
                if (b_in == g.lhs or b_in == g.rhs) return a_in;
                if (b_in == aigNot(g.lhs) or b_in == aigNot(g.rhs)) return aig_false;
            } else {
                if (b_in == g.lhs) return self.mkAnd(aigNot(g.rhs), b_in);
                if (b_in == g.rhs) return self.mkAnd(aigNot(g.lhs), b_in);
            }
        }
        if (self.nodes.items[aigNode(b_in)] == .and_gate) {
            const g = self.nodes.items[aigNode(b_in)].and_gate;
            if (!aigIsInv(b_in)) {
                if (a_in == g.lhs or a_in == g.rhs) return b_in;
                if (a_in == aigNot(g.lhs) or a_in == aigNot(g.rhs)) return aig_false;
            } else {
                if (a_in == g.lhs) return self.mkAnd(a_in, aigNot(g.rhs));
                if (a_in == g.rhs) return self.mkAnd(a_in, aigNot(g.lhs));
            }
        }

        // 2-gate Shannon complement absorption (`~(x & y) & ~(x & ~y) -> ~x`, which folds `(x & y) | (x & ~y) -> x`
        // and `(x | y) & (x | ~y) -> x` in O(1) without touching `mkXor` polarity!):
        if (self.nodes.items[aigNode(a_in)] == .and_gate and self.nodes.items[aigNode(b_in)] == .and_gate) {
            const ga = self.nodes.items[aigNode(a_in)].and_gate;
            const gb = self.nodes.items[aigNode(b_in)].and_gate;
            if (aigIsInv(a_in) and aigIsInv(b_in)) {
                if (ga.lhs == gb.lhs and ga.rhs == aigNot(gb.rhs)) return aigNot(ga.lhs);
                if (ga.lhs == gb.rhs and ga.rhs == aigNot(gb.lhs)) return aigNot(ga.lhs);
                if (ga.rhs == gb.lhs and ga.lhs == aigNot(gb.rhs)) return aigNot(ga.rhs);
                if (ga.rhs == gb.rhs and ga.lhs == aigNot(gb.lhs)) return aigNot(ga.rhs);
            } else if (!aigIsInv(a_in) and !aigIsInv(b_in)) {
                if ((ga.lhs == gb.lhs and ga.rhs == aigNot(gb.rhs)) or
                    (ga.lhs == gb.rhs and ga.rhs == aigNot(gb.lhs)) or
                    (ga.rhs == gb.lhs and ga.lhs == aigNot(gb.rhs)) or
                    (ga.rhs == gb.rhs and ga.lhs == aigNot(gb.lhs)))
                {
                    return aig_false;
                }
            }
        }

        const lhs = if (a_in < b_in) a_in else b_in;
        const rhs = if (a_in < b_in) b_in else a_in;
        const key: u64 = (@as(u64, lhs) << 32) | @as(u64, rhs);
        if (self.and_map.get(key)) |existing| return existing;

        const node_id: u32 = @intCast(self.nodes.items.len);
        const lit: AigLit = node_id << 1;
        try self.appendNode(.{ .and_gate = .{ .lhs = lhs, .rhs = rhs } });
        errdefer {
            _ = self.nodes.pop();
            _ = self.model_scratch.pop();
        }
        try self.and_map.put(self.allocator, key, lit);
        return lit;
    }

    pub fn mkOr(self: *Aig, a: AigLit, b: AigLit) Allocator.Error!AigLit {
        return aigNot(try self.mkAnd(aigNot(a), aigNot(b)));
    }

    pub fn mkXor(self: *Aig, a: AigLit, b: AigLit) Allocator.Error!AigLit {
        if (a == aig_false) return b;
        if (b == aig_false) return a;
        if (a == aig_true) return aigNot(b);
        if (b == aig_true) return aigNot(a);
        if (a == b) return aig_false;
        if (a == aigNot(b)) return aig_true;
        const t1 = try self.mkAnd(a, aigNot(b));
        const t2 = try self.mkAnd(aigNot(a), b);
        return self.mkOr(t1, t2);
    }

    pub fn mkEq(self: *Aig, a: AigLit, b: AigLit) Allocator.Error!AigLit {
        return aigNot(try self.mkXor(a, b));
    }

    pub fn mkIte(self: *Aig, c: AigLit, t: AigLit, e: AigLit) Allocator.Error!AigLit {
        if (c == aig_true) return t;
        if (c == aig_false) return e;
        if (t == e) return t;
        if (t == aig_true and e == aig_false) return c;
        if (t == aig_false and e == aig_true) return aigNot(c);
        if (t == aig_true) return self.mkOr(c, e);
        if (e == aig_false) return self.mkAnd(c, t);
        if (t == aig_false) return self.mkAnd(aigNot(c), e);
        if (e == aig_true) return self.mkOr(aigNot(c), t);
        const ct = try self.mkAnd(c, t);
        const ce = try self.mkAnd(aigNot(c), e);
        return self.mkOr(ct, ce);
    }

    const unmapped_sat_lit: sat.Lit = std.math.maxInt(u32);

    /// Lazily lowers `root` (and its cone of influence) into `solver` via Tseitin transformation.
    /// Returns a `sat.Lit` equivalent to `root` (or `null` if `root` is constant `aig_false`/`aig_true`,
    /// handled via `blastLit` helper).
    pub fn blastToSat(self: *Aig, solver: *sat.SatSolver, root: AigLit) sat.Error!sat.Lit {
        // AIG Tseitin gate definitions (`sat_map`) are globally cached across `push()`/`pop()`
        // scopes and form a conservative extension, so emit them unscoped at root!
        const saved_scopes = solver.scope_lits.items.len;
        solver.scope_lits.items.len = 0;
        defer solver.scope_lits.items.len = saved_scopes;
        if (self.sat_map.items.len < self.nodes.items.len) {
            const old = self.sat_map.items.len;
            try self.sat_map.resize(self.allocator, self.nodes.items.len);
            @memset(self.sat_map.items[old..], unmapped_sat_lit);
        }
        // Node 0 represents constant false; allocate a unit-false SAT var only if needed.
        if (self.sat_map.items[0] == unmapped_sat_lit) {
            const v0 = try solver.newVar();
            try solver.addUnit(sat.negLit(v0));
            self.sat_map.items[0] = sat.posLit(v0);
        }

        const target_node = aigNode(root);
        if (self.sat_map.items[target_node] == unmapped_sat_lit) {
            // Iterative post-order DFS to avoid deep recursion on wide circuits.
            const Frame = struct { nid: u32, visited: bool };
            var stack: std.ArrayList(Frame) = .empty;
            defer stack.deinit(self.allocator);
            try stack.append(self.allocator, .{ .nid = target_node, .visited = false });

            while (stack.items.len > 0) {
                const top = stack.pop().?;
                if (self.sat_map.items[top.nid] != unmapped_sat_lit) continue;
                switch (self.nodes.items[top.nid]) {
                    .const_zero => unreachable,
                    .input => {
                        const sv = try solver.newVar();
                        self.sat_map.items[top.nid] = sat.posLit(sv);
                    },
                    .and_gate => |g| {
                        if (!top.visited) {
                            try stack.append(self.allocator, .{ .nid = top.nid, .visited = true });
                            const ln = aigNode(g.lhs);
                            const rn = aigNode(g.rhs);
                            if (self.sat_map.items[ln] == unmapped_sat_lit) {
                                try stack.append(self.allocator, .{ .nid = ln, .visited = false });
                            }
                            if (self.sat_map.items[rn] == unmapped_sat_lit) {
                                try stack.append(self.allocator, .{ .nid = rn, .visited = false });
                            }
                        } else {
                            const la = self.mappedLit(g.lhs);
                            const lb = self.mappedLit(g.rhs);
                            const sv = try solver.newVar();
                            const y = sat.posLit(sv);
                            // Tseitin clauses for `y <=> (la & lb)`:
                            // (~y | la), (~y | lb), (y | ~la | ~lb)
                            try solver.addBinary(sat.neg(y), la);
                            try solver.addBinary(sat.neg(y), lb);
                            try solver.addTernary(y, sat.neg(la), sat.neg(lb));
                            self.sat_map.items[top.nid] = y;
                        }
                    },
                }
            }
        }
        return self.mappedLit(root);
    }

    /// Asserts `root == true` directly in `solver` (with constant short-circuit).
    pub fn assertTrue(self: *Aig, solver: *sat.SatSolver, root: AigLit) sat.Error!void {
        if (root == aig_true) return;
        if (root == aig_false) {
            try solver.addClause(&.{});
            return;
        }
        const lit = try self.blastToSat(solver, root);
        try solver.addUnit(lit);
    }

    fn mappedLit(self: *const Aig, l: AigLit) sat.Lit {
        const base = self.sat_map.items[aigNode(l)];
        return if (aigIsInv(l)) sat.neg(base) else base;
    }

    pub fn evalLit(self: *const Aig, solver: *const sat.SatSolver, l: AigLit) bool {
        if (l == aig_false) return false;
        if (l == aig_true) return true;
        const nid = aigNode(l);
        if (nid < self.sat_map.items.len and self.sat_map.items[nid] != unmapped_sat_lit) {
            const sl = self.mappedLit(l);
            switch (if (sat.varOf(sl) < solver.assigns.items.len) solver.litVal(sl) else .unassigned) {
                .true_ => return true,
                .false_ => return false,
                .unassigned => {},
            }
        }
        // Lazy word-level array/EUF terms need not have been Tseitin-lowered.
        // Complete only unassigned INPUTS with false, then evaluate the DAG.
        // Treating every unlowered gate as false can make p=x+8 and q=x
        // appear equal and suppress the Nelson-Oppen bridge (a false model).
        // Iterate in topological order, not recursively: shared carry/multiply
        // subgraphs must take linear time, not exponential recomputation.
        const values = self.model_scratch.items;
        for (self.nodes.items[0 .. @as(usize, nid) + 1], 0..) |node, i| {
            if (i < self.sat_map.items.len and self.sat_map.items[i] != unmapped_sat_lit) {
                const sl = self.sat_map.items[i];
                switch (if (sat.varOf(sl) < solver.assigns.items.len) solver.litVal(sl) else .unassigned) {
                    .true_ => {
                        values[i] = true;
                        continue;
                    },
                    .false_ => {
                        values[i] = false;
                        continue;
                    },
                    .unassigned => {},
                }
            }
            values[i] = switch (node) {
                .const_zero, .input => false,
                .and_gate => |g| (values[aigNode(g.lhs)] != aigIsInv(g.lhs)) and
                    (values[aigNode(g.rhs)] != aigIsInv(g.rhs)),
            };
        }
        return values[nid] != aigIsInv(l);
    }

    /// Bit-parallel 64-lane AIG simulator: evaluates 64 candidate input assignments per pass
    /// (`rounds * 64` vectors) to find satisfying bit-vector witnesses without Tseitin bit-blasting!
    pub fn trySimSat64(self: *const Aig, allocator: Allocator, root: AigLit, rounds: usize) Allocator.Error!?[]bool {
        if (root == aig_false) return null;
        if (root == aig_true) {
            const m = try allocator.alloc(bool, self.num_inputs);
            @memset(m, false);
            return m;
        }
        const n_nodes = self.nodes.items.len;
        const n_inps = self.num_inputs;
        const sim = try allocator.alloc(u64, n_nodes);
        defer allocator.free(sim);
        const inp_words = try allocator.alloc(u64, n_inps);
        defer allocator.free(inp_words);

        var rng_state: u64 = 0x9e3779b97f4a7c15;
        const nextRand = struct {
            fn next(st: *u64) u64 {
                st.* +%= 0x9e3779b97f4a7c15;
                var z = st.*;
                z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
                z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
                return z ^ (z >> 31);
            }
        }.next;

        const root_nid = aigNode(root);
        const root_inv = aigIsInv(root);

        for (0..rounds) |r| {
            for (0..n_inps) |ii| {
                var w = nextRand(&rng_state);
                if (r == 0) {
                    // Seed lane 0 with all-0s and lane 1 with all-1s!
                    w = (w & ~@as(u64, 3)) | @as(u64, 2);
                }
                inp_words[ii] = w;
            }
            sim[0] = 0;
            for (self.nodes.items[1..], 1..) |node, nid| {
                sim[nid] = switch (node) {
                    .const_zero => 0,
                    .input => |ii| inp_words[ii],
                    .and_gate => |g| blk: {
                        const lv = if (aigIsInv(g.lhs)) ~sim[aigNode(g.lhs)] else sim[aigNode(g.lhs)];
                        const rv = if (aigIsInv(g.rhs)) ~sim[aigNode(g.rhs)] else sim[aigNode(g.rhs)];
                        break :blk lv & rv;
                    },
                };
            }
            const out_w = if (root_inv) ~sim[root_nid] else sim[root_nid];
            if (out_w != 0) {
                const lane: u6 = @intCast(@ctz(out_w));
                const bit: u64 = @as(u64, 1) << lane;
                const witness = try allocator.alloc(bool, n_inps);
                for (0..n_inps) |ii| witness[ii] = (inp_words[ii] & bit) != 0;
                return witness;
            }
        }
        return null;
    }
};

pub const BvSymOp = enum(u8) {
    none,
    leaf,
    add,
    sub,
    neg,
    xor,
};

/// Fixed-width Bit-Vector value represented as `width` (`1..64`) AIG bit literals (LSB at index 0).
pub const BvVal = struct {
    width: u8,
    bits: [64]AigLit = [_]AigLit{aig_false} ** 64,
    /// Non-zero when equal to `base + affine_offset (mod 2^width)` for canonical input `affine_base_id`.
    affine_base_id: u32 = 0,
    affine_offset: u64 = 0,
    /// Optional word-level symbolic provenance ID (`0` = untracked) for O(1) algebraic cancellation.
    sym_id: u32 = 0,

    pub fn isConst(self: BvVal) ?u64 {
        var acc: u64 = 0;
        var idx: u8 = 0;
        while (idx < self.width) : (idx += 1) {
            if (self.bits[idx] == aig_true) {
                acc |= (@as(u64, 1) << @intCast(idx));
            } else if (self.bits[idx] != aig_false) {
                return null;
            }
        }
        return acc;
    }

    pub fn eqlBits(a: BvVal, b: BvVal) bool {
        if (a.width != b.width) return false;
        return std.mem.eql(AigLit, a.bits[0..a.width], b.bits[0..b.width]);
    }
};

pub inline fn widthMask(width: u8) u64 {
    if (width >= 64) return std.math.maxInt(u64);
    return (@as(u64, 1) << @intCast(width)) - 1;
}

fn signExtendU64(val: u64, width: u8) i64 {
    if (width >= 64) return @bitCast(val);
    const shift: u6 = @intCast(64 - width);
    const shifted: i64 = @bitCast(val << shift);
    return shifted >> shift;
}

fn powerOfTwoShift(val: u64) ?u8 {
    if (val == 0 or (val & (val - 1)) != 0) return null;
    return @intCast(@ctz(val));
}

/// Fixed-Width Bit-Vector (`QF_BV`) Builder & Algebraic Simplifier backed by a structural AIG.
/// Supports widths `1..64` (including `u8`, `u16`, `u32`, `u64`, FP16/BF16/FP8/NVFP4 bit-packing).
pub const BvBuilder = struct {
    pub const SymEntry = struct {
        op: BvSymOp,
        lhs: u32,
        rhs: u32,
        val: BvVal,
    };

    allocator: Allocator,
    aig: Aig,
    vars: std.StringHashMapUnmanaged(BvVal) = .empty,
    var_names: std.ArrayList([]u8) = .empty,
    sym_table: std.ArrayList(SymEntry) = .empty,
    next_affine_id: u32 = 1,

    pub fn init(allocator: Allocator) Allocator.Error!BvBuilder {
        return .{
            .allocator = allocator,
            .aig = try Aig.init(allocator),
        };
    }

    pub fn deinit(self: *BvBuilder) void {
        self.vars.deinit(self.allocator);
        for (self.var_names.items) |name| self.allocator.free(name);
        self.var_names.deinit(self.allocator);
        self.sym_table.deinit(self.allocator);
        self.aig.deinit();
    }

    fn ensureSymId(self: *BvBuilder, v: *BvVal) Allocator.Error!u32 {
        if (v.sym_id != 0 and v.sym_id <= self.sym_table.items.len) return v.sym_id;
        if (self.sym_table.items.len <= 256) {
            for (self.sym_table.items, 0..) |entry, idx| {
                if (BvVal.eqlBits(entry.val, v.*)) {
                    const eid: u32 = @intCast(idx + 1);
                    v.sym_id = eid;
                    return eid;
                }
            }
        }
        const id: u32 = @intCast(self.sym_table.items.len + 1);
        v.sym_id = id;
        try self.sym_table.append(self.allocator, .{ .op = .leaf, .lhs = 0, .rhs = 0, .val = v.* });
        return id;
    }

    fn recordSym(self: *BvBuilder, v: *BvVal, op: BvSymOp, lhs: u32, rhs: u32) Allocator.Error!void {
        const id: u32 = @intCast(self.sym_table.items.len + 1);
        v.sym_id = id;
        try self.sym_table.append(self.allocator, .{ .op = op, .lhs = lhs, .rhs = rhs, .val = v.* });
    }

    pub fn getSym(self: *const BvBuilder, id: u32) ?SymEntry {
        if (id == 0 or id > self.sym_table.items.len) return null;
        return self.sym_table.items[id - 1];
    }

    pub fn bvConst(width: u8, val: u64) BvError!BvVal {
        if (width == 0 or width > 64) return error.InvalidWidth;
        var out: BvVal = .{ .width = width };
        const masked = val & widthMask(width);
        var bit: u8 = 0;
        while (bit < width) : (bit += 1) {
            out.bits[bit] = if (((masked >> @intCast(bit)) & 1) != 0) aig_true else aig_false;
        }
        return out;
    }

    pub fn bvVar(self: *BvBuilder, name: []const u8, width: u8) BvError!BvVal {
        if (width == 0 or width > 64) return error.InvalidWidth;
        if (self.vars.get(name)) |existing| {
            if (existing.width != width) return error.WidthMismatch;
            return existing;
        }
        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);

        var out: BvVal = .{ .width = width, .affine_base_id = self.next_affine_id, .affine_offset = 0 };
        var bit: u8 = 0;
        while (bit < width) : (bit += 1) {
            out.bits[bit] = try self.aig.newInput();
        }
        _ = try self.ensureSymId(&out);
        try self.var_names.append(self.allocator, copy);
        errdefer _ = self.var_names.pop();
        try self.vars.put(self.allocator, copy, out);
        self.next_affine_id +%= 1;
        if (self.next_affine_id == 0) self.next_affine_id = 1;
        return out;
    }

    pub fn bvFresh(self: *BvBuilder, width: u8) BvError!BvVal {
        if (width == 0 or width > 64) return error.InvalidWidth;
        var out: BvVal = .{ .width = width, .affine_base_id = self.next_affine_id, .affine_offset = 0 };
        var bit: u8 = 0;
        while (bit < width) : (bit += 1) {
            out.bits[bit] = try self.aig.newInput();
        }
        _ = try self.ensureSymId(&out);
        self.next_affine_id +%= 1;
        if (self.next_affine_id == 0) self.next_affine_id = 1;
        return out;
    }

    pub fn evalModel(self: *const BvBuilder, solver: *const sat.SatSolver, v: BvVal) u64 {
        var acc: u64 = 0;
        var bit: u8 = 0;
        while (bit < v.width) : (bit += 1) {
            if (self.aig.evalLit(solver, v.bits[bit])) {
                acc |= (@as(u64, 1) << @intCast(bit));
            }
        }
        return acc;
    }

    // --- Bitwise Operations ---

    pub fn bvNot(self: *BvBuilder, a: BvVal) BvVal {
        _ = self;
        var out: BvVal = .{ .width = a.width };
        for (0..a.width) |bit| out.bits[bit] = aigNot(a.bits[bit]);
        return out;
    }

    pub fn bvAnd(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        if (a.width != b.width) return error.WidthMismatch;
        var out: BvVal = .{ .width = a.width };
        for (0..a.width) |bit| out.bits[bit] = try self.aig.mkAnd(a.bits[bit], b.bits[bit]);
        return out;
    }

    pub fn bvOr(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        if (a.width != b.width) return error.WidthMismatch;
        var out: BvVal = .{ .width = a.width };
        for (0..a.width) |bit| out.bits[bit] = try self.aig.mkOr(a.bits[bit], b.bits[bit]);
        return out;
    }

    pub fn bvXor(self: *BvBuilder, a_in: BvVal, b_in: BvVal) BvError!BvVal {
        if (a_in.width != b_in.width) return error.WidthMismatch;
        if (BvVal.eqlBits(a_in, b_in)) return bvConst(a_in.width, 0);
        var a = a_in;
        var b = b_in;
        const sa = try self.ensureSymId(&a);
        const sb = try self.ensureSymId(&b);
        if (self.getSym(sa)) |ea| {
            if (ea.op == .xor) {
                if (ea.lhs == sb) return self.getSym(ea.rhs).?.val;
                if (ea.rhs == sb) return self.getSym(ea.lhs).?.val;
                if (self.getSym(sb)) |eb| {
                    if (eb.op == .xor) {
                        if (ea.lhs == eb.lhs) return self.bvXor(self.getSym(ea.rhs).?.val, self.getSym(eb.rhs).?.val);
                        if (ea.lhs == eb.rhs) return self.bvXor(self.getSym(ea.rhs).?.val, self.getSym(eb.lhs).?.val);
                        if (ea.rhs == eb.lhs) return self.bvXor(self.getSym(ea.lhs).?.val, self.getSym(eb.rhs).?.val);
                        if (ea.rhs == eb.rhs) return self.bvXor(self.getSym(ea.lhs).?.val, self.getSym(eb.lhs).?.val);
                    }
                }
            }
        }
        if (self.getSym(sb)) |eb| {
            if (eb.op == .xor) {
                if (eb.lhs == sa) return self.getSym(eb.rhs).?.val;
                if (eb.rhs == sa) return self.getSym(eb.lhs).?.val;
            }
        }
        var out: BvVal = .{ .width = a.width };
        for (0..a.width) |bit| out.bits[bit] = try self.aig.mkXor(a.bits[bit], b.bits[bit]);
        try self.recordSym(&out, .xor, @min(sa, sb), @max(sa, sb));
        return out;
    }

    pub fn bvIte(self: *BvBuilder, cond: AigLit, t: BvVal, e: BvVal) BvError!BvVal {
        if (t.width != e.width) return error.WidthMismatch;
        if (cond == aig_true) return t;
        if (cond == aig_false) return e;
        if (BvVal.eqlBits(t, e)) return t;
        var out: BvVal = .{ .width = t.width };
        for (0..t.width) |bit| out.bits[bit] = try self.aig.mkIte(cond, t.bits[bit], e.bits[bit]);
        return out;
    }

    // --- Concat, Extract & Extensions ---

    pub fn bvConcat(hi: BvVal, lo: BvVal) BvError!BvVal {
        const total = @as(u16, hi.width) + @as(u16, lo.width);
        if (total == 0 or total > 64) return error.InvalidWidth;
        var out: BvVal = .{ .width = @intCast(total) };
        for (0..lo.width) |bit| out.bits[bit] = lo.bits[bit];
        for (0..hi.width) |bit| out.bits[lo.width + bit] = hi.bits[bit];
        return out;
    }

    pub fn bvExtract(a: BvVal, hi_bit: u8, lo_bit: u8) BvError!BvVal {
        if (hi_bit < lo_bit or hi_bit >= a.width) return error.InvalidExtract;
        const w: u8 = hi_bit - lo_bit + 1;
        var out: BvVal = .{ .width = w };
        for (0..w) |idx| out.bits[idx] = a.bits[lo_bit + idx];
        return out;
    }

    pub fn bvZeroExt(a: BvVal, extra: u8) BvError!BvVal {
        const total = @as(u16, a.width) + @as(u16, extra);
        if (total > 64) return error.InvalidWidth;
        var out: BvVal = .{ .width = @intCast(total) };
        for (0..a.width) |bit| out.bits[bit] = a.bits[bit];
        for (a.width..total) |bit| out.bits[bit] = aig_false;
        return out;
    }

    pub fn bvSignExt(a: BvVal, extra: u8) BvError!BvVal {
        const total = @as(u16, a.width) + @as(u16, extra);
        if (total > 64) return error.InvalidWidth;
        var out: BvVal = .{ .width = @intCast(total) };
        const sign_bit = a.bits[a.width - 1];
        for (0..a.width) |bit| out.bits[bit] = a.bits[bit];
        for (a.width..total) |bit| out.bits[bit] = sign_bit;
        return out;
    }

    // --- Arithmetic Operations (with Algebraic Simplification & Power-of-2 Strength Reduction) ---

    fn addWithCarry(self: *BvBuilder, a: BvVal, b: BvVal, carry_in: AigLit) Allocator.Error!struct { sum: BvVal, cout: AigLit } {
        var out: BvVal = .{ .width = a.width };
        var carry = carry_in;
        for (0..a.width) |bit| {
            const ax = a.bits[bit];
            const bx = b.bits[bit];
            const axb = try self.aig.mkXor(ax, bx);
            out.bits[bit] = try self.aig.mkXor(axb, carry);
            const ab = try self.aig.mkAnd(ax, bx);
            const c_axb = try self.aig.mkAnd(carry, axb);
            carry = try self.aig.mkOr(ab, c_axb);
        }
        return .{ .sum = out, .cout = carry };
    }

    pub fn bvAdd(self: *BvBuilder, a_in: BvVal, b_in: BvVal) BvError!BvVal {
        if (a_in.width != b_in.width) return error.WidthMismatch;
        const mask = widthMask(a_in.width);
        if (a_in.isConst()) |ca| {
            if (b_in.isConst()) |cb| return bvConst(a_in.width, ca +% cb);
            if (ca == 0) return b_in;
            if (b_in.affine_base_id != 0) {
                if (self.getSym(b_in.sym_id)) |eb| {
                    if (eb.op == .add) {
                        const lv = self.getSym(eb.lhs).?.val;
                        const rv = self.getSym(eb.rhs).?.val;
                        if (lv.isConst()) |cl| return self.bvAdd(rv, try bvConst(a_in.width, (cl +% ca) & mask));
                        if (rv.isConst()) |cr| return self.bvAdd(lv, try bvConst(a_in.width, (cr +% ca) & mask));
                    }
                }
            }
        }
        if (b_in.isConst()) |cb| {
            if (cb == 0) return a_in;
            if (self.getSym(a_in.sym_id)) |ea| {
                if (ea.op == .add) {
                    const lv = self.getSym(ea.lhs).?.val;
                    const rv = self.getSym(ea.rhs).?.val;
                    if (lv.isConst()) |cl| return self.bvAdd(rv, try bvConst(a_in.width, (cl +% cb) & mask));
                    if (rv.isConst()) |cr| return self.bvAdd(lv, try bvConst(a_in.width, (cr +% cb) & mask));
                } else if (ea.op == .sub) {
                    const lv = self.getSym(ea.lhs).?.val;
                    const rv = self.getSym(ea.rhs).?.val;
                    if (rv.isConst()) |cr| return self.bvAdd(lv, try bvConst(a_in.width, (cb -% cr) & mask));
                }
            }
        }

        var a = a_in;
        var b = b_in;
        const sa = try self.ensureSymId(&a);
        const sb = try self.ensureSymId(&b);

        // Word-level additive cancellation: `(x - y) + y -> x`, `y + (x - y) -> x`, `x + (-y) -> x - y`!
        if (self.getSym(sa)) |ea| {
            if (ea.op == .sub and ea.rhs == sb) return self.getSym(ea.lhs).?.val;
            if (ea.op == .neg) {
                if (ea.lhs == sb) return bvConst(a.width, 0);
                return self.bvSub(b, self.getSym(ea.lhs).?.val);
            }
        }
        if (self.getSym(sb)) |eb| {
            if (eb.op == .sub and eb.rhs == sa) return self.getSym(eb.lhs).?.val;
            if (eb.op == .neg) {
                if (eb.lhs == sa) return bvConst(a.width, 0);
                return self.bvSub(a, self.getSym(eb.lhs).?.val);
            }
        }

        var out = (try self.addWithCarry(a, b, aig_false)).sum;
        if (a.isConst()) |ca| {
            if (b.affine_base_id != 0) {
                out.affine_base_id = b.affine_base_id;
                out.affine_offset = (b.affine_offset +% ca) & mask;
            }
        } else if (b.isConst()) |cb| {
            if (a.affine_base_id != 0) {
                out.affine_base_id = a.affine_base_id;
                out.affine_offset = (a.affine_offset +% cb) & mask;
            }
        }
        try self.recordSym(&out, .add, sa, sb);
        return out;
    }

    pub fn bvNeg(self: *BvBuilder, a_in: BvVal) BvError!BvVal {
        if (a_in.isConst()) |ca| return bvConst(a_in.width, 0 -% ca);
        var a = a_in;
        const sa = try self.ensureSymId(&a);
        if (self.getSym(sa)) |ea| {
            if (ea.op == .neg) return self.getSym(ea.lhs).?.val;
            if (ea.op == .sub) return self.bvSub(self.getSym(ea.rhs).?.val, self.getSym(ea.lhs).?.val);
        }
        const zero = try bvConst(a.width, 0);
        var out = (try self.addWithCarry(self.bvNot(a), zero, aig_true)).sum;
        try self.recordSym(&out, .neg, sa, 0);
        return out;
    }

    pub fn bvSub(self: *BvBuilder, a_in: BvVal, b_in: BvVal) BvError!BvVal {
        if (a_in.width != b_in.width) return error.WidthMismatch;
        const mask = widthMask(a_in.width);
        if (BvVal.eqlBits(a_in, b_in)) return bvConst(a_in.width, 0);
        if (a_in.affine_base_id != 0 and a_in.affine_base_id == b_in.affine_base_id) {
            return bvConst(a_in.width, (a_in.affine_offset -% b_in.affine_offset) & mask);
        }
        if (a_in.isConst()) |ca| {
            if (b_in.isConst()) |cb| return bvConst(a_in.width, ca -% cb);
            if (ca == 0) return self.bvNeg(b_in);
        }
        if (b_in.isConst()) |cb| {
            if (cb == 0) return a_in;
            if (self.getSym(a_in.sym_id)) |ea| {
                if (ea.op == .add) {
                    const lv = self.getSym(ea.lhs).?.val;
                    const rv = self.getSym(ea.rhs).?.val;
                    if (lv.isConst()) |cl| return self.bvAdd(rv, try bvConst(a_in.width, (cl -% cb) & mask));
                    if (rv.isConst()) |cr| return self.bvAdd(lv, try bvConst(a_in.width, (cr -% cb) & mask));
                } else if (ea.op == .sub) {
                    const lv = self.getSym(ea.lhs).?.val;
                    const rv = self.getSym(ea.rhs).?.val;
                    if (rv.isConst()) |cr| return self.bvSub(lv, try bvConst(a_in.width, (cr +% cb) & mask));
                }
            }
        }

        var a = a_in;
        var b = b_in;
        const sa = try self.ensureSymId(&a);
        const sb = try self.ensureSymId(&b);
        if (sa == sb) return bvConst(a.width, 0);

        // Word-level subtractive cancellation: `(x + y) - y -> x`, `(y + x) - y -> x`, `x - (x - y) -> y`,
        // `x - (x + y) -> -y`, `(x + z) - (y + z) -> x - y`!
        const ea_opt = self.getSym(sa);
        const eb_opt = self.getSym(sb);
        if (ea_opt) |ea| {
            if (ea.op == .add) {
                if (ea.lhs == sb) return self.getSym(ea.rhs).?.val;
                if (ea.rhs == sb) return self.getSym(ea.lhs).?.val;
            }
            if (ea.op == .sub and ea.lhs == sb) {
                return self.bvNeg(self.getSym(ea.rhs).?.val);
            }
        }
        if (eb_opt) |eb| {
            if (eb.op == .neg) return self.bvAdd(a, self.getSym(eb.lhs).?.val);
            if (eb.op == .sub and eb.lhs == sa) return self.getSym(eb.rhs).?.val;
            if (eb.op == .add) {
                if (eb.lhs == sa) return self.bvNeg(self.getSym(eb.rhs).?.val);
                if (eb.rhs == sa) return self.bvNeg(self.getSym(eb.lhs).?.val);
            }
        }
        if (ea_opt != null and eb_opt != null and ea_opt.?.op == .add and eb_opt.?.op == .add) {
            const ea = ea_opt.?;
            const eb = eb_opt.?;
            if (ea.lhs == eb.lhs) return self.bvSub(self.getSym(ea.rhs).?.val, self.getSym(eb.rhs).?.val);
            if (ea.lhs == eb.rhs) return self.bvSub(self.getSym(ea.rhs).?.val, self.getSym(eb.lhs).?.val);
            if (ea.rhs == eb.lhs) return self.bvSub(self.getSym(ea.lhs).?.val, self.getSym(eb.rhs).?.val);
            if (ea.rhs == eb.rhs) return self.bvSub(self.getSym(ea.lhs).?.val, self.getSym(eb.lhs).?.val);
        }

        var out = (try self.addWithCarry(a, self.bvNot(b), aig_true)).sum;
        if (b.isConst()) |cb| {
            if (a.affine_base_id != 0) {
                out.affine_base_id = a.affine_base_id;
                out.affine_offset = (a.affine_offset -% cb) & mask;
            }
        }
        try self.recordSym(&out, .sub, sa, sb);
        return out;
    }

    pub fn bvMul(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        if (a.width != b.width) return error.WidthMismatch;
        const mask = widthMask(a.width);
        if (a.isConst()) |ca_raw| {
            const ca = ca_raw & mask;
            if (b.isConst()) |cb| return bvConst(a.width, ca *% cb);
            if (ca == 0) return bvConst(a.width, 0);
            if (ca == 1) return b;
            if (ca == mask) return self.bvNeg(b);
            if (powerOfTwoShift(ca)) |sh| return shiftLeftConst(b, sh);
            if (ca > 2 and powerOfTwoShift(ca - 1) != null) {
                return self.bvAdd(shiftLeftConst(b, powerOfTwoShift(ca - 1).?), b);
            }
            if (ca > 2 and ca < mask and powerOfTwoShift(ca + 1) != null) {
                return self.bvSub(shiftLeftConst(b, powerOfTwoShift(ca + 1).?), b);
            }
        }
        if (b.isConst()) |cb_raw| {
            const cb = cb_raw & mask;
            if (cb == 0) return bvConst(a.width, 0);
            if (cb == 1) return a;
            if (cb == mask) return self.bvNeg(a);
            if (powerOfTwoShift(cb)) |sh| return shiftLeftConst(a, sh);
            if (cb > 2 and powerOfTwoShift(cb - 1) != null) {
                return self.bvAdd(shiftLeftConst(a, powerOfTwoShift(cb - 1).?), a);
            }
            if (cb > 2 and cb < mask and powerOfTwoShift(cb + 1) != null) {
                return self.bvSub(shiftLeftConst(a, powerOfTwoShift(cb + 1).?), a);
            }
        }

        // Shift-and-add partial products (AIG auto-prunes constant-0 bits!).
        var acc = try bvConst(a.width, 0);
        for (0..a.width) |bit| {
            if (b.bits[bit] == aig_false) continue;
            var partial: BvVal = .{ .width = a.width };
            for (0..bit) |z| partial.bits[z] = aig_false;
            for (bit..a.width) |dst| {
                partial.bits[dst] = try self.aig.mkAnd(a.bits[dst - bit], b.bits[bit]);
            }
            acc = try self.bvAdd(acc, partial);
        }
        return acc;
    }

    fn divRemUnsigned(self: *BvBuilder, a: BvVal, b: BvVal) BvError!struct { quot: BvVal, rem: BvVal } {
        if (a.width != b.width) return error.WidthMismatch;
        const w = a.width;
        const all_ones = widthMask(w);

        if (b.isConst()) |cb| {
            if (cb == 0) return .{ .quot = try bvConst(w, all_ones), .rem = a };
            if (a.isConst()) |ca| return .{ .quot = try bvConst(w, ca / cb), .rem = try bvConst(w, ca % cb) };
            if (cb == 1) return .{ .quot = a, .rem = try bvConst(w, 0) };
            if (powerOfTwoShift(cb)) |sh| {
                const q = shiftRightLogicalConst(a, sh);
                const r = try self.bvAnd(a, try bvConst(w, cb - 1));
                return .{ .quot = q, .rem = r };
            }
        }

        // Restoring unsigned binary long division over `w` stages.
        // Maintain (w+1)-bit remainder to avoid overflow when shifting left before subtracting `b`.
        var rem_bits: [65]AigLit = [_]AigLit{aig_false} ** 65;
        var quot: BvVal = .{ .width = w };

        var stage: usize = w;
        while (stage > 0) {
            stage -= 1;
            // Shift `rem` left by 1 and bring in `a.bits[stage]`.
            var k: usize = w;
            while (k > 0) : (k -= 1) {
                rem_bits[k] = rem_bits[k - 1];
            }
            rem_bits[0] = a.bits[stage];

            // Trial subtraction: `diff = rem - zeroExt1(b)` across `w + 1` bits.
            var diff_bits: [65]AigLit = undefined;
            var carry = aig_true;
            for (0..w + 1) |bit| {
                const ax = rem_bits[bit];
                const bx = if (bit < w) aigNot(b.bits[bit]) else aig_true; // ~0 = 1 at top bit
                const axb = try self.aig.mkXor(ax, bx);
                diff_bits[bit] = try self.aig.mkXor(axb, carry);
                const ab = try self.aig.mkAnd(ax, bx);
                const c_axb = try self.aig.mkAnd(carry, axb);
                carry = try self.aig.mkOr(ab, c_axb);
            }
            // `carry == 1` iff `rem >= b`!
            quot.bits[stage] = carry;
            for (0..w + 1) |bit| {
                rem_bits[bit] = try self.aig.mkIte(carry, diff_bits[bit], rem_bits[bit]);
            }
        }

        var rem: BvVal = .{ .width = w };
        for (0..w) |bit| rem.bits[bit] = rem_bits[bit];

        // SMT-LIB2 total semantics for division by 0: udiv(a, 0) = ~0, urem(a, 0) = a.
        const b_is_zero = try self.bvEq(b, try bvConst(w, 0));
        const final_q = try self.bvIte(b_is_zero, try bvConst(w, all_ones), quot);
        const final_r = try self.bvIte(b_is_zero, a, rem);
        return .{ .quot = final_q, .rem = final_r };
    }

    pub fn bvUdiv(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        return (try self.divRemUnsigned(a, b)).quot;
    }

    pub fn bvUrem(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        return (try self.divRemUnsigned(a, b)).rem;
    }

    /// Exact SMT-LIB2 `bvsdiv` (`FixedSizeBitVectors` total two's-complement semantics):
    /// `bvsdiv(s, 0) = (s <s 0) ? 1 : ~0`, `bvsdiv(INT_MIN, -1) = INT_MIN`.
    pub fn bvSdiv(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        if (a.width != b.width) return error.WidthMismatch;
        const w = a.width;
        const mask = widthMask(w);
        if (b.isConst()) |cb| {
            const sb: i128 = signExtendU64(cb, w);
            if (sb == 0) {
                return self.bvIte(a.bits[w - 1], try bvConst(w, 1), try bvConst(w, mask));
            }
            if (sb == 1) return a;
            if (sb == -1) return self.bvNeg(a);
            if (a.isConst()) |ca| {
                const sa: i128 = signExtendU64(ca, w);
                const q: i128 = @divTrunc(sa, sb);
                return bvConst(w, @as(u64, @truncate(@as(u128, @bitCast(q)))) & mask);
            }
        }
        const sa_neg = a.bits[w - 1];
        const sb_neg = b.bits[w - 1];
        const abs_a = try self.bvIte(sa_neg, try self.bvNeg(a), a);
        const abs_b = try self.bvIte(sb_neg, try self.bvNeg(b), b);
        const uq = try self.bvUdiv(abs_a, abs_b);
        const neg_uq = try self.bvNeg(uq);
        const diff_sign = try self.aig.mkXor(sa_neg, sb_neg);
        const b_is_zero = try self.bvEq(b, try bvConst(w, 0));
        const div0_val = try self.bvIte(sa_neg, try bvConst(w, 1), try bvConst(w, mask));
        return self.bvIte(b_is_zero, div0_val, try self.bvIte(diff_sign, neg_uq, uq));
    }

    /// Exact SMT-LIB2 `bvsrem` (remainder sign follows dividend `a`; `bvsrem(a, 0) == a`).
    pub fn bvSrem(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        if (a.width != b.width) return error.WidthMismatch;
        const w = a.width;
        const mask = widthMask(w);
        if (b.isConst()) |cb| {
            const sb: i128 = signExtendU64(cb, w);
            if (sb == 0) return a;
            if (sb == 1 or sb == -1) return bvConst(w, 0);
            if (a.isConst()) |ca| {
                const sa: i128 = signExtendU64(ca, w);
                const r: i128 = @rem(sa, sb);
                return bvConst(w, @as(u64, @truncate(@as(u128, @bitCast(r)))) & mask);
            }
        }
        const sa_neg = a.bits[w - 1];
        const sb_neg = b.bits[w - 1];
        const abs_a = try self.bvIte(sa_neg, try self.bvNeg(a), a);
        const abs_b = try self.bvIte(sb_neg, try self.bvNeg(b), b);
        const ur = try self.bvUrem(abs_a, abs_b);
        const signed_r = try self.bvIte(sa_neg, try self.bvNeg(ur), ur);
        const b_is_zero = try self.bvEq(b, try bvConst(w, 0));
        return self.bvIte(b_is_zero, a, signed_r);
    }

    /// Exact SMT-LIB2 `bvsmod` (modulo sign follows divisor `b`; `bvsmod(a, 0) == a`).
    pub fn bvSmod(self: *BvBuilder, a: BvVal, b: BvVal) BvError!BvVal {
        if (a.width != b.width) return error.WidthMismatch;
        const w = a.width;
        const mask = widthMask(w);
        if (b.isConst()) |cb| {
            const sb: i128 = signExtendU64(cb, w);
            if (sb == 0) return a;
            if (sb == 1 or sb == -1) return bvConst(w, 0);
            if (a.isConst()) |ca| {
                const sa: i128 = signExtendU64(ca, w);
                const r: i128 = @rem(sa, sb);
                const m_val: i128 = if (r == 0) 0 else if ((sa < 0) != (sb < 0)) r + sb else r;
                return bvConst(w, @as(u64, @truncate(@as(u128, @bitCast(m_val)))) & mask);
            }
        }
        const sa_neg = a.bits[w - 1];
        const sb_neg = b.bits[w - 1];
        const abs_a = try self.bvIte(sa_neg, try self.bvNeg(a), a);
        const abs_b = try self.bvIte(sb_neg, try self.bvNeg(b), b);
        const ur = try self.bvUrem(abs_a, abs_b);
        const neg_ur = try self.bvNeg(ur);
        const ur_is_zero = try self.bvEq(ur, try bvConst(w, 0));
        const case_p_p = ur;
        const case_n_p = try self.bvAdd(neg_ur, b);
        const case_p_n = try self.bvAdd(ur, b);
        const case_n_n = neg_ur;
        const when_b_pos = try self.bvIte(sa_neg, case_n_p, case_p_p);
        const when_b_neg = try self.bvIte(sa_neg, case_n_n, case_p_n);
        const non_zero_res = try self.bvIte(sb_neg, when_b_neg, when_b_pos);
        const b_is_zero = try self.bvEq(b, try bvConst(w, 0));
        return self.bvIte(b_is_zero, a, try self.bvIte(ur_is_zero, try bvConst(w, 0), non_zero_res));
    }

    // --- Shifts (Logarithmic Barrel Shifter, SMT-LIB2 Exact Semantics) ---

    fn shiftLeftConst(a: BvVal, sh: u8) BvVal {
        var out: BvVal = .{ .width = a.width };
        if (sh >= a.width) return out;
        for (0..a.width) |bit| {
            out.bits[bit] = if (bit >= sh) a.bits[bit - sh] else aig_false;
        }
        return out;
    }

    fn shiftRightLogicalConst(a: BvVal, sh: u8) BvVal {
        var out: BvVal = .{ .width = a.width };
        if (sh >= a.width) return out;
        for (0..a.width) |bit| {
            out.bits[bit] = if (bit + sh < a.width) a.bits[bit + sh] else aig_false;
        }
        return out;
    }

    fn shiftRightArithConst(a: BvVal, sh: u8) BvVal {
        var out: BvVal = .{ .width = a.width };
        const sign = a.bits[a.width - 1];
        for (0..a.width) |bit| {
            out.bits[bit] = if (bit + sh < a.width) a.bits[bit + sh] else sign;
        }
        return out;
    }

    fn barrelShift(self: *BvBuilder, a: BvVal, sh: BvVal, kind: enum { shl, lshr, ashr }) BvError!BvVal {
        if (a.width != sh.width) return error.WidthMismatch;
        const w = a.width;
        if (sh.isConst()) |cs| {
            const s_clamped: u8 = if (cs >= w) w else @intCast(cs);
            return switch (kind) {
                .shl => shiftLeftConst(a, s_clamped),
                .lshr => shiftRightLogicalConst(a, s_clamped),
                .ashr => shiftRightArithConst(a, s_clamped),
            };
        }

        const fill_bit: AigLit = if (kind == .ashr) a.bits[w - 1] else aig_false;
        var cur = a;
        var step: u8 = 1;
        var stage: u8 = 0;
        while (stage < w and step < w) : (stage += 1) {
            const shifted = switch (kind) {
                .shl => shiftLeftConst(cur, step),
                .lshr => shiftRightLogicalConst(cur, step),
                .ashr => shiftRightArithConst(cur, step),
            };
            cur = try self.bvIte(sh.bits[stage], shifted, cur);
            step = if (step <= 32) step * 2 else w;
        }

        // If `sh >= w`, result is all-fill (`0` for shl/lshr, sign-bit for ashr).
        var over_val: BvVal = .{ .width = w };
        for (0..w) |bit| over_val.bits[bit] = fill_bit;
        const is_over = try self.bvUge(sh, try bvConst(w, w));
        return self.bvIte(is_over, over_val, cur);
    }

    pub fn bvShl(self: *BvBuilder, a: BvVal, sh: BvVal) BvError!BvVal {
        return self.barrelShift(a, sh, .shl);
    }

    pub fn bvLshr(self: *BvBuilder, a: BvVal, sh: BvVal) BvError!BvVal {
        return self.barrelShift(a, sh, .lshr);
    }

    pub fn bvAshr(self: *BvBuilder, a: BvVal, sh: BvVal) BvError!BvVal {
        return self.barrelShift(a, sh, .ashr);
    }

    // --- Comparisons ---

    pub fn bvEq(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        if (a.width != b.width) return error.WidthMismatch;
        if (BvVal.eqlBits(a, b)) return aig_true;
        if (a.affine_base_id != 0 and a.affine_base_id == b.affine_base_id) {
            return if (a.affine_offset == b.affine_offset) aig_true else aig_false;
        }
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return if (ca == cb) aig_true else aig_false;
        }
        // Word-level additive/xor equality cancellation (`(x + z == y + z) -> (x == y)`):
        if (self.getSym(a.sym_id)) |ea| {
            if (self.getSym(b.sym_id)) |eb| {
                if ((ea.op == .add and eb.op == .add) or (ea.op == .xor and eb.op == .xor)) {
                    if (ea.lhs == eb.lhs) return self.bvEq(self.getSym(ea.rhs).?.val, self.getSym(eb.rhs).?.val);
                    if (ea.lhs == eb.rhs) return self.bvEq(self.getSym(ea.rhs).?.val, self.getSym(eb.lhs).?.val);
                    if (ea.rhs == eb.lhs) return self.bvEq(self.getSym(ea.lhs).?.val, self.getSym(eb.rhs).?.val);
                    if (ea.rhs == eb.rhs) return self.bvEq(self.getSym(ea.lhs).?.val, self.getSym(eb.lhs).?.val);
                }
            }
        }
        var acc: AigLit = aig_true;
        for (0..a.width) |bit| {
            const bit_eq = try self.aig.mkEq(a.bits[bit], b.bits[bit]);
            acc = try self.aig.mkAnd(acc, bit_eq);
            if (acc == aig_false) return aig_false;
        }
        return acc;
    }

    pub fn bvNe(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return aigNot(try self.bvEq(a, b));
    }

    pub fn bvUlt(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        if (a.width != b.width) return error.WidthMismatch;
        if (BvVal.eqlBits(a, b)) return aig_false;
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return if (ca < cb) aig_true else aig_false;
        }
        // `a < b` (unsigned) <=> borrow-out of `a - b`, i.e., `!cout(a + ~b + 1)`.
        const res = try self.addWithCarry(a, self.bvNot(b), aig_true);
        return aigNot(res.cout);
    }

    pub fn bvUle(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return aigNot(try self.bvUlt(b, a));
    }

    pub fn bvUgt(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return self.bvUlt(b, a);
    }

    pub fn bvUge(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return aigNot(try self.bvUlt(a, b));
    }

    pub fn bvSlt(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        if (a.width != b.width) return error.WidthMismatch;
        if (BvVal.eqlBits(a, b)) return aig_false;
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return if (signExtendU64(ca, a.width) < signExtendU64(cb, b.width)) aig_true else aig_false;
        }
        // Flip MSB of both operands, then unsigned less-than.
        var af = a;
        var bf = b;
        af.bits[a.width - 1] = aigNot(af.bits[a.width - 1]);
        bf.bits[b.width - 1] = aigNot(bf.bits[b.width - 1]);
        return self.bvUlt(af, bf);
    }

    pub fn bvSle(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return aigNot(try self.bvSlt(b, a));
    }

    pub fn bvSgt(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return self.bvSlt(b, a);
    }

    pub fn bvSge(self: *BvBuilder, a: BvVal, b: BvVal) BvError!AigLit {
        return aigNot(try self.bvSlt(a, b));
    }
};
