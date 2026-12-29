const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const expr = @import("expr.zig");

pub const PatTermId = u32;
pub const PatFormulaId = u32;
pub const TermId = euf_mod.TermId;

pub const PatTerm = union(enum) {
    bvar: u32,
    ground: TermId,
    app: struct {
        func_id: u32,
        args_offset: u32,
        args_len: u32,
    },
    /// First-class Theory-of-Arrays `select(arr, idx)`:
    /// participates in E-matching via `select_func_id` AND instantiates via `SmtSolver.mkSelect`
    /// so Read-Over-Write (`store`), `const-array`, and `(_ map f)` axioms fire automatically!
    array_select: struct {
        sort_id: u32,
        select_func_id: u32,
        arr: PatTermId,
        idx: PatTermId,
    },
    array_store: struct {
        sort_id: u32,
        arr: PatTermId,
        idx: PatTermId,
        val: PatTermId,
    },
    int_const: i128,
    int_add: struct { lhs: PatTermId, rhs: PatTermId },
    int_sub: struct { lhs: PatTermId, rhs: PatTermId },
    int_mul_const: struct { coeff: i128, inner: PatTermId },
};

pub const PatFormula = union(enum) {
    bool_const: bool,
    ground_lit: sat.Lit,
    eq: struct { lhs: PatTermId, rhs: PatTermId },
    neq: struct { lhs: PatTermId, rhs: PatTermId },
    int_le: struct { lhs: PatTermId, rhs: PatTermId },
    int_lt: struct { lhs: PatTermId, rhs: PatTermId },
    not_: PatFormulaId,
    and_: struct { lhs: PatFormulaId, rhs: PatFormulaId },
    or_: struct { lhs: PatFormulaId, rhs: PatFormulaId },
    implies: struct { lhs: PatFormulaId, rhs: PatFormulaId },
};

/// Symbolic affine bound `bound_term + offset` on an integer quantifier variable `bvar`
/// (`lo <= bvar` or `bvar <= hi`) or array `select(arr, bvar + offset)` occurrence!
pub const RangeBoundCand = struct {
    bvar: u32,
    base_pat: PatTermId, // ground-only PatTerm (`patternVarMask == 0`)
    offset: i128, // instantiate `bvar := base_pat + offset`
};

pub const RangeArrayAccess = struct {
    bvar: u32,
    sort_id: u32,
    arr_ground: ?TermId,
    idx_offset: i128, // `select(arr, bvar + idx_offset)` => critical index `k` maps to `bvar := k - idx_offset`
};

pub const QuantAxiom = struct {
    guard_lit: sat.Lit,
    num_vars: u32,
    triggers: []PatTermId,
    body: PatFormulaId,
    range_bounds: []RangeBoundCand = &.{},
    array_accesses: []RangeArrayAccess = &.{},
    range_seeded: bool = false,
    seeded_stores: usize = 0,
    seeded_selects: usize = 0,
};

pub const MatchBinding = struct {
    axiom_idx: u32,
    subst: []TermId, // length == axiom.num_vars (canonical EUF representatives)
};

pub const SigKey = packed struct(u64) {
    func_id: u32,
    arity: u32,
};

const ArgPostKey = struct {
    func_id: u32,
    arity: u16,
    arg_pos: u16,
    arg_rep: TermId,
};

const ClassSigKey = struct {
    rep: TermId,
    func_id: u32,
    arity: u32,
};

/// Bytecode operations in the de Moura-Bjorner Compiled E-Matching Code Tree!
pub const CodeOp = union(enum) {
    /// `reg[dst_reg] = euf.find(arg(reg[app_reg], arg_idx))`
    load_arg_rep: struct { app_reg: u16, arg_idx: u16, dst_reg: u16 },
    /// Prune unless `reg[reg] == euf.find(ground_term)`
    check_ground: struct { reg: u16, ground_term: TermId },
    /// Prune unless `reg[reg_a] == reg[reg_b]` (repeated bound variable inside pattern)
    compare_regs: struct { reg_a: u16, reg_b: u16 },
    /// Record `bvar_reg[bvar] = reg`
    bind_bvar: struct { bvar: u16, reg: u16 },
    /// Branch over all canonical ground applications `(func_id, arity)` in class `reg[class_reg]`,
    /// writing each candidate ground `TermId` into `reg[dst_app_reg]`.
    choose_app: struct { class_reg: u16, func_id: u32, arity: u16, dst_app_reg: u16 },
    /// Emit canonical `MatchBinding` for `axiom_idx` if `guard_lit == true` and unseen.
    yield_match: struct { axiom_idx: u32, num_vars: u16 },

    fn eql(a: CodeOp, b: CodeOp) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .load_arg_rep => |x| x.app_reg == b.load_arg_rep.app_reg and x.arg_idx == b.load_arg_rep.arg_idx and x.dst_reg == b.load_arg_rep.dst_reg,
            .check_ground => |x| x.reg == b.check_ground.reg and x.ground_term == b.check_ground.ground_term,
            .compare_regs => |x| x.reg_a == b.compare_regs.reg_a and x.reg_b == b.compare_regs.reg_b,
            .bind_bvar => |x| x.bvar == b.bind_bvar.bvar and x.reg == b.bind_bvar.reg,
            .choose_app => |x| x.class_reg == b.choose_app.class_reg and x.func_id == b.choose_app.func_id and x.arity == b.choose_app.arity and x.dst_app_reg == b.choose_app.dst_app_reg,
            .yield_match => |x| x.axiom_idx == b.yield_match.axiom_idx and x.num_vars == b.yield_match.num_vars,
        };
    }
};

const CodeNode = struct {
    op: CodeOp,
    children: std.ArrayList(u32) = .empty,

    fn deinit(self: *CodeNode, allocator: Allocator) void {
        self.children.deinit(allocator);
    }
};

const CodeRoot = struct {
    sig: SigKey,
    children: std.ArrayList(u32) = .empty,

    fn deinit(self: *CodeRoot, allocator: Allocator) void {
        self.children.deinit(allocator);
    }
};

pub const QuantStats = struct {
    indexed_candidates_visited: u64 = 0,
    code_tree_ops_executed: u64 = 0,
    multi_trigger_joins: u64 = 0,
    range_instantiations: u64 = 0,
};

/// Z3-Class Trigger-Based E-Matching Quantifier Instantiation Engine (`v1.2.0`):
/// - Fingerprint-filtered Congruence Signature Index (`SigKey` + `ArgPostKey` inverted lists),
/// - Shared-Prefix Compiled E-Matching Code Tree (`CodeNode` VM) for single-trigger axioms,
/// - Selectivity-ordered Leapfrog Inverted-Argument Joins for multi-triggers, and
/// - Symbolic Array/Range Critical-Index metadata (`forall i. lo <= i < hi => a[i] != b[i]`).
pub const QuantEngine = struct {
    allocator: Allocator,
    pat_terms: std.ArrayList(PatTerm) = .empty,
    pat_args: std.ArrayList(PatTermId) = .empty,
    pat_formulas: std.ArrayList(PatFormula) = .empty,
    axioms: std.ArrayList(QuantAxiom) = .empty,

    // Compiled shared-prefix Code Tree (`enable_code_tree == true`):
    enable_code_tree: bool = true,
    code_nodes: std.ArrayList(CodeNode) = .empty,
    code_roots: std.AutoHashMapUnmanaged(SigKey, CodeRoot) = .empty,
    registered_sigs: std.AutoHashMapUnmanaged(SigKey, void) = .empty,
    sig_bloom: u64 = 0,

    // Deduplication table of already-instantiated `(axiom_idx, canonical_subst)` tuples.
    seen_hashes: std.AutoHashMapUnmanaged(u64, void) = .empty,
    seen_range_hashes: std.AutoHashMapUnmanaged(u64, void) = .empty,
    total_instances: usize = 0,
    max_instances: usize = 512,
    max_rounds: u32 = 8,
    stats: QuantStats = .{},

    pub fn init(allocator: Allocator) QuantEngine {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *QuantEngine) void {
        for (self.axioms.items) |ax| {
            self.allocator.free(ax.triggers);
            if (ax.range_bounds.len > 0) self.allocator.free(ax.range_bounds);
            if (ax.array_accesses.len > 0) self.allocator.free(ax.array_accesses);
        }
        self.axioms.deinit(self.allocator);
        for (self.code_nodes.items) |*cn| cn.deinit(self.allocator);
        self.code_nodes.deinit(self.allocator);
        var rit = self.code_roots.valueIterator();
        while (rit.next()) |cr| cr.deinit(self.allocator);
        self.code_roots.deinit(self.allocator);
        self.registered_sigs.deinit(self.allocator);
        self.pat_terms.deinit(self.allocator);
        self.pat_args.deinit(self.allocator);
        self.pat_formulas.deinit(self.allocator);
        self.seen_hashes.deinit(self.allocator);
        self.seen_range_hashes.deinit(self.allocator);
    }

    pub fn hasAxioms(self: *const QuantEngine) bool {
        return self.axioms.items.len > 0;
    }

    pub fn resetDeduplication(self: *QuantEngine) void {
        self.seen_hashes.clearRetainingCapacity();
        self.seen_range_hashes.clearRetainingCapacity();
        self.total_instances = 0;
    }

    // --- Pattern AST Builders ---

    pub fn mkBVar(self: *QuantEngine, idx: u32) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .bvar = idx });
        return id;
    }

    pub fn mkGround(self: *QuantEngine, t: TermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .ground = t });
        return id;
    }

    pub fn mkPatApp(self: *QuantEngine, func_id: u32, args: []const PatTermId) Allocator.Error!PatTermId {
        const off: u32 = @intCast(self.pat_args.items.len);
        try self.pat_args.appendSlice(self.allocator, args);
        errdefer self.pat_args.shrinkRetainingCapacity(off);
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .app = .{
            .func_id = func_id,
            .args_offset = off,
            .args_len = @intCast(args.len),
        } });
        return id;
    }

    pub fn mkArraySelect(self: *QuantEngine, sort_id: u32, select_func_id: u32, arr: PatTermId, idx: PatTermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .array_select = .{
            .sort_id = sort_id,
            .select_func_id = select_func_id,
            .arr = arr,
            .idx = idx,
        } });
        return id;
    }

    pub fn mkArrayStore(self: *QuantEngine, sort_id: u32, arr: PatTermId, idx: PatTermId, val: PatTermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .array_store = .{
            .sort_id = sort_id,
            .arr = arr,
            .idx = idx,
            .val = val,
        } });
        return id;
    }

    pub fn mkIntConst(self: *QuantEngine, c: i128) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .int_const = c });
        return id;
    }

    pub fn mkIntAdd(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .int_add = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkIntSub(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .int_sub = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkIntMulConst(self: *QuantEngine, coeff: i128, inner: PatTermId) Allocator.Error!PatTermId {
        const id: PatTermId = @intCast(self.pat_terms.items.len);
        try self.pat_terms.append(self.allocator, .{ .int_mul_const = .{ .coeff = coeff, .inner = inner } });
        return id;
    }

    pub fn mkFConst(self: *QuantEngine, val: bool) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .bool_const = val });
        return id;
    }

    pub fn mkFGroundLit(self: *QuantEngine, lit: sat.Lit) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .ground_lit = lit });
        return id;
    }

    pub fn mkFEq(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .eq = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFNeq(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .neq = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFIntLe(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .int_le = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFIntLt(self: *QuantEngine, lhs: PatTermId, rhs: PatTermId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .int_lt = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFNot(self: *QuantEngine, inner: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .not_ = inner });
        return id;
    }

    pub fn mkFAnd(self: *QuantEngine, lhs: PatFormulaId, rhs: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .and_ = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFOr(self: *QuantEngine, lhs: PatFormulaId, rhs: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .or_ = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    pub fn mkFImplies(self: *QuantEngine, lhs: PatFormulaId, rhs: PatFormulaId) Allocator.Error!PatFormulaId {
        const id: PatFormulaId = @intCast(self.pat_formulas.items.len);
        try self.pat_formulas.append(self.allocator, .{ .implies = .{ .lhs = lhs, .rhs = rhs } });
        return id;
    }

    inline fn sigBloomBit(sig: SigKey) u64 {
        const raw: u64 = @bitCast(sig);
        const mixed = (raw ^ (raw >> 33)) *% 0xff51afd7ed558ccd;
        return @as(u64, 1) << @intCast((mixed >> 58) & 63);
    }

    fn registerPatternSignatures(self: *QuantEngine, tid: PatTermId) Allocator.Error!void {
        switch (self.pat_terms.items[tid]) {
            .app => |a| {
                const sk: SigKey = .{ .func_id = a.func_id, .arity = a.args_len };
                try self.registered_sigs.put(self.allocator, sk, {});
                self.sig_bloom |= sigBloomBit(sk);
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    try self.registerPatternSignatures(arg);
                }
            },
            .array_select => |s| {
                const sk: SigKey = .{ .func_id = s.select_func_id, .arity = 2 };
                try self.registered_sigs.put(self.allocator, sk, {});
                self.sig_bloom |= sigBloomBit(sk);
                try self.registerPatternSignatures(s.arr);
                try self.registerPatternSignatures(s.idx);
            },
            else => {},
        }
    }

    /// Registers a quantified axiom, compiles its triggers into the shared-prefix Code Tree
    /// (or multi-trigger index), and extracts symbolic range / array-index metadata!
    pub fn addAxiom(
        self: *QuantEngine,
        guard_lit: sat.Lit,
        num_vars: u32,
        explicit_triggers: []const PatTermId,
        body: PatFormulaId,
    ) Allocator.Error!void {
        const triggers = if (explicit_triggers.len > 0)
            try self.allocator.dupe(PatTermId, explicit_triggers)
        else
            try self.autoSelectTriggers(num_vars, body);
        errdefer self.allocator.free(triggers);

        var rbounds: std.ArrayList(RangeBoundCand) = .empty;
        defer rbounds.deinit(self.allocator);
        var aaccess: std.ArrayList(RangeArrayAccess) = .empty;
        defer aaccess.deinit(self.allocator);

        try self.extractRangeAndArrayInfo(body, &rbounds, &aaccess);
        const rb_slice: []RangeBoundCand = if (rbounds.items.len > 0) try rbounds.toOwnedSlice(self.allocator) else &.{};
        errdefer if (rb_slice.len > 0) self.allocator.free(rb_slice);

        const aa_slice: []RangeArrayAccess = if (aaccess.items.len > 0) try aaccess.toOwnedSlice(self.allocator) else &.{};
        errdefer if (aa_slice.len > 0) self.allocator.free(aa_slice);

        const ax_idx: u32 = @intCast(self.axioms.items.len);
        try self.axioms.append(self.allocator, .{
            .guard_lit = guard_lit,
            .num_vars = num_vars,
            .triggers = triggers,
            .body = body,
            .range_bounds = rb_slice,
            .array_accesses = aa_slice,
        });
        errdefer _ = self.axioms.pop();

        for (triggers) |trig| {
            try self.registerPatternSignatures(trig);
        }
        if (triggers.len == 1 and num_vars > 0 and num_vars <= 32) {
            _ = try self.tryCompileSingleTriggerCodeTree(ax_idx, num_vars, triggers[0]);
        }
    }

    // --- Affine `bvar + offset` decomposition for Range & Array Critical-Index Analysis ---

    fn decomposeUnitBVarOffset(self: *const QuantEngine, tid: PatTermId) ?struct { bvar: u32, offset: i128 } {
        return switch (self.pat_terms.items[tid]) {
            .bvar => |b| .{ .bvar = b, .offset = 0 },
            .int_add => |p| blk: {
                if (self.evalConstPatInt(p.rhs)) |c| {
                    if (self.decomposeUnitBVarOffset(p.lhs)) |d| {
                        break :blk .{ .bvar = d.bvar, .offset = expr.checkedAdd(d.offset, c) orelse return null };
                    }
                }
                if (self.evalConstPatInt(p.lhs)) |c| {
                    if (self.decomposeUnitBVarOffset(p.rhs)) |d| {
                        break :blk .{ .bvar = d.bvar, .offset = expr.checkedAdd(d.offset, c) orelse return null };
                    }
                }
                break :blk null;
            },
            .int_sub => |p| blk: {
                if (self.evalConstPatInt(p.rhs)) |c| {
                    if (self.decomposeUnitBVarOffset(p.lhs)) |d| {
                        break :blk .{ .bvar = d.bvar, .offset = expr.checkedSub(d.offset, c) orelse return null };
                    }
                }
                break :blk null;
            },
            .int_mul_const => |m| if (m.coeff == 1) self.decomposeUnitBVarOffset(m.inner) else null,
            else => null,
        };
    }

    fn evalConstPatInt(self: *const QuantEngine, tid: PatTermId) ?i128 {
        return switch (self.pat_terms.items[tid]) {
            .int_const => |c| c,
            .int_add => |p| expr.checkedAdd(self.evalConstPatInt(p.lhs) orelse return null, self.evalConstPatInt(p.rhs) orelse return null),
            .int_sub => |p| expr.checkedSub(self.evalConstPatInt(p.lhs) orelse return null, self.evalConstPatInt(p.rhs) orelse return null),
            .int_mul_const => |m| expr.checkedMul(m.coeff, self.evalConstPatInt(m.inner) orelse return null),
            else => null,
        };
    }

    fn appendUniqueRangeBound(allocator: Allocator, list: *std.ArrayList(RangeBoundCand), cand: RangeBoundCand) Allocator.Error!void {
        for (list.items) |ex| {
            if (ex.bvar == cand.bvar and ex.base_pat == cand.base_pat and ex.offset == cand.offset) return;
        }
        try list.append(allocator, cand);
    }

    fn appendUniqueArrayAccess(allocator: Allocator, list: *std.ArrayList(RangeArrayAccess), cand: RangeArrayAccess) Allocator.Error!void {
        for (list.items) |ex| {
            if (ex.bvar == cand.bvar and ex.sort_id == cand.sort_id and ex.arr_ground == cand.arr_ground and ex.idx_offset == cand.idx_offset) return;
        }
        try list.append(allocator, cand);
    }

    fn extractRangeAndArrayInTerm(
        self: *const QuantEngine,
        tid: PatTermId,
        aaccess: *std.ArrayList(RangeArrayAccess),
    ) Allocator.Error!void {
        switch (self.pat_terms.items[tid]) {
            .bvar, .ground, .int_const => {},
            .app => |a| {
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    try self.extractRangeAndArrayInTerm(arg, aaccess);
                }
            },
            .array_select => |s| {
                if (self.decomposeUnitBVarOffset(s.idx)) |d| {
                    const arr_g: ?TermId = if (self.pat_terms.items[s.arr] == .ground) self.pat_terms.items[s.arr].ground else null;
                    try appendUniqueArrayAccess(self.allocator, aaccess, .{
                        .bvar = d.bvar,
                        .sort_id = s.sort_id,
                        .arr_ground = arr_g,
                        .idx_offset = d.offset,
                    });
                }
                try self.extractRangeAndArrayInTerm(s.arr, aaccess);
                try self.extractRangeAndArrayInTerm(s.idx, aaccess);
            },
            .array_store => |st| {
                try self.extractRangeAndArrayInTerm(st.arr, aaccess);
                try self.extractRangeAndArrayInTerm(st.idx, aaccess);
                try self.extractRangeAndArrayInTerm(st.val, aaccess);
            },
            .int_add => |p| {
                try self.extractRangeAndArrayInTerm(p.lhs, aaccess);
                try self.extractRangeAndArrayInTerm(p.rhs, aaccess);
            },
            .int_sub => |p| {
                try self.extractRangeAndArrayInTerm(p.lhs, aaccess);
                try self.extractRangeAndArrayInTerm(p.rhs, aaccess);
            },
            .int_mul_const => |m| try self.extractRangeAndArrayInTerm(m.inner, aaccess),
        }
    }

    fn extractRangeAndArrayInfo(
        self: *const QuantEngine,
        fid: PatFormulaId,
        rbounds: *std.ArrayList(RangeBoundCand),
        aaccess: *std.ArrayList(RangeArrayAccess),
    ) Allocator.Error!void {
        switch (self.pat_formulas.items[fid]) {
            .bool_const, .ground_lit => {},
            .eq => |e| {
                try self.extractRangeAndArrayInTerm(e.lhs, aaccess);
                try self.extractRangeAndArrayInTerm(e.rhs, aaccess);
            },
            .neq => |e| {
                try self.extractRangeAndArrayInTerm(e.lhs, aaccess);
                try self.extractRangeAndArrayInTerm(e.rhs, aaccess);
            },
            .int_le => |e| {
                // `lhs <= rhs`:
                // - if `lhs` is ground and `rhs == bvar + c` -> `bvar >= lhs - c`
                // - if `rhs` is ground and `lhs == bvar + c` -> `bvar <= rhs - c`
                if (self.patternVarMask(e.lhs) == 0) {
                    if (self.decomposeUnitBVarOffset(e.rhs)) |d| {
                        try appendUniqueRangeBound(self.allocator, rbounds, .{
                            .bvar = d.bvar,
                            .base_pat = e.lhs,
                            .offset = -d.offset,
                        });
                    }
                }
                if (self.patternVarMask(e.rhs) == 0) {
                    if (self.decomposeUnitBVarOffset(e.lhs)) |d| {
                        try appendUniqueRangeBound(self.allocator, rbounds, .{
                            .bvar = d.bvar,
                            .base_pat = e.rhs,
                            .offset = -d.offset,
                        });
                    }
                }
                try self.extractRangeAndArrayInTerm(e.lhs, aaccess);
                try self.extractRangeAndArrayInTerm(e.rhs, aaccess);
            },
            .int_lt => |e| {
                // `lhs < rhs` over Int <=> `lhs <= rhs - 1`:
                // - if `lhs` is ground and `rhs == bvar + c` -> `bvar >= lhs + 1 - c`
                // - if `rhs` is ground and `lhs == bvar + c` -> `bvar <= rhs - 1 - c`
                if (self.patternVarMask(e.lhs) == 0) {
                    if (self.decomposeUnitBVarOffset(e.rhs)) |d| {
                        if (expr.checkedSub(1, d.offset)) |off| {
                            try appendUniqueRangeBound(self.allocator, rbounds, .{
                                .bvar = d.bvar,
                                .base_pat = e.lhs,
                                .offset = off,
                            });
                        }
                    }
                }
                if (self.patternVarMask(e.rhs) == 0) {
                    if (self.decomposeUnitBVarOffset(e.lhs)) |d| {
                        if (expr.checkedSub(-1, d.offset)) |off| {
                            try appendUniqueRangeBound(self.allocator, rbounds, .{
                                .bvar = d.bvar,
                                .base_pat = e.rhs,
                                .offset = off,
                            });
                        }
                    }
                }
                try self.extractRangeAndArrayInTerm(e.lhs, aaccess);
                try self.extractRangeAndArrayInTerm(e.rhs, aaccess);
            },
            .not_ => |inner| try self.extractRangeAndArrayInfo(inner, rbounds, aaccess),
            .and_ => |b| {
                try self.extractRangeAndArrayInfo(b.lhs, rbounds, aaccess);
                try self.extractRangeAndArrayInfo(b.rhs, rbounds, aaccess);
            },
            .or_ => |b| {
                try self.extractRangeAndArrayInfo(b.lhs, rbounds, aaccess);
                try self.extractRangeAndArrayInfo(b.rhs, rbounds, aaccess);
            },
            .implies => |b| {
                try self.extractRangeAndArrayInfo(b.lhs, rbounds, aaccess);
                try self.extractRangeAndArrayInfo(b.rhs, rbounds, aaccess);
            },
        }
    }

    // --- Trigger Extraction ---

    fn patternTopSig(self: *const QuantEngine, tid: PatTermId) ?struct { func_id: u32, args: [2]PatTermId, slice_opt: ?[]const PatTermId } {
        return switch (self.pat_terms.items[tid]) {
            .app => |a| .{
                .func_id = a.func_id,
                .args = .{ 0, 0 },
                .slice_opt = self.pat_args.items[a.args_offset..][0..a.args_len],
            },
            .array_select => |s| .{
                .func_id = s.select_func_id,
                .args = .{ s.arr, s.idx },
                .slice_opt = null,
            },
            else => null,
        };
    }

    fn isPureEufPatternSubterm(self: *const QuantEngine, tid: PatTermId) bool {
        return switch (self.pat_terms.items[tid]) {
            .bvar, .ground => true,
            .app => |a| blk: {
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    if (!self.isPureEufPatternSubterm(arg)) break :blk false;
                }
                break :blk true;
            },
            .array_select => |s| self.isPureEufPatternSubterm(s.arr) and self.isPureEufPatternSubterm(s.idx),
            else => false,
        };
    }

    fn autoSelectTriggers(self: *const QuantEngine, num_vars: u32, body: PatFormulaId) Allocator.Error![]PatTermId {
        var candidates: std.ArrayList(PatTermId) = .empty;
        defer candidates.deinit(self.allocator);
        try self.collectAppPatternsInFormula(body, &candidates);

        if (num_vars == 0 or num_vars > 64) {
            return self.allocator.alloc(PatTermId, 0);
        }
        const all_mask: u64 = if (num_vars == 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(num_vars)) - 1;

        var best_single: ?PatTermId = null;
        var best_size: usize = 0;
        for (candidates.items) |cand| {
            const mask = self.patternVarMask(cand);
            if ((mask & all_mask) == all_mask) {
                const sz = self.patternSize(cand);
                if (best_single == null or sz > best_size) {
                    best_single = cand;
                    best_size = sz;
                }
            }
        }
        if (best_single) |t| {
            const out = try self.allocator.alloc(PatTermId, 1);
            out[0] = t;
            return out;
        }

        var chosen: std.ArrayList(PatTermId) = .empty;
        errdefer chosen.deinit(self.allocator);
        var covered: u64 = 0;
        while ((covered & all_mask) != all_mask) {
            var best_cand: ?PatTermId = null;
            var best_gain: u32 = 0;
            for (candidates.items) |cand| {
                const m = self.patternVarMask(cand);
                const gain = @popCount((m & ~covered) & all_mask);
                if (gain > best_gain) {
                    best_gain = gain;
                    best_cand = cand;
                }
            }
            const pick = best_cand orelse break;
            try chosen.append(self.allocator, pick);
            covered |= self.patternVarMask(pick);
        }
        if ((covered & all_mask) != all_mask) {
            chosen.deinit(self.allocator);
            return self.allocator.alloc(PatTermId, 0);
        }
        return chosen.toOwnedSlice(self.allocator);
    }

    fn collectAppPatternsInFormula(self: *const QuantEngine, fid: PatFormulaId, out: *std.ArrayList(PatTermId)) Allocator.Error!void {
        switch (self.pat_formulas.items[fid]) {
            .bool_const, .ground_lit => {},
            .eq => |e| {
                try self.collectAppPatternsInTerm(e.lhs, out);
                try self.collectAppPatternsInTerm(e.rhs, out);
            },
            .neq => |e| {
                try self.collectAppPatternsInTerm(e.lhs, out);
                try self.collectAppPatternsInTerm(e.rhs, out);
            },
            .int_le => |e| {
                try self.collectAppPatternsInTerm(e.lhs, out);
                try self.collectAppPatternsInTerm(e.rhs, out);
            },
            .int_lt => |e| {
                try self.collectAppPatternsInTerm(e.lhs, out);
                try self.collectAppPatternsInTerm(e.rhs, out);
            },
            .not_ => |inner| try self.collectAppPatternsInFormula(inner, out),
            .and_ => |b| {
                try self.collectAppPatternsInFormula(b.lhs, out);
                try self.collectAppPatternsInFormula(b.rhs, out);
            },
            .or_ => |b| {
                try self.collectAppPatternsInFormula(b.lhs, out);
                try self.collectAppPatternsInFormula(b.rhs, out);
            },
            .implies => |b| {
                try self.collectAppPatternsInFormula(b.lhs, out);
                try self.collectAppPatternsInFormula(b.rhs, out);
            },
        }
    }

    fn collectAppPatternsInTerm(self: *const QuantEngine, tid: PatTermId, out: *std.ArrayList(PatTermId)) Allocator.Error!void {
        switch (self.pat_terms.items[tid]) {
            .bvar, .ground, .int_const => {},
            .app => |a| {
                if (self.patternVarMask(tid) != 0 and self.isPureEufPatternSubterm(tid)) {
                    try out.append(self.allocator, tid);
                }
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    try self.collectAppPatternsInTerm(arg, out);
                }
            },
            .array_select => |s| {
                if (self.patternVarMask(tid) != 0 and self.isPureEufPatternSubterm(tid)) {
                    try out.append(self.allocator, tid);
                }
                try self.collectAppPatternsInTerm(s.arr, out);
                try self.collectAppPatternsInTerm(s.idx, out);
            },
            .array_store => |st| {
                try self.collectAppPatternsInTerm(st.arr, out);
                try self.collectAppPatternsInTerm(st.idx, out);
                try self.collectAppPatternsInTerm(st.val, out);
            },
            .int_add => |p| {
                try self.collectAppPatternsInTerm(p.lhs, out);
                try self.collectAppPatternsInTerm(p.rhs, out);
            },
            .int_sub => |p| {
                try self.collectAppPatternsInTerm(p.lhs, out);
                try self.collectAppPatternsInTerm(p.rhs, out);
            },
            .int_mul_const => |m| try self.collectAppPatternsInTerm(m.inner, out),
        }
    }

    pub fn patternVarMask(self: *const QuantEngine, tid: PatTermId) u64 {
        return switch (self.pat_terms.items[tid]) {
            .bvar => |idx| if (idx < 64) (@as(u64, 1) << @intCast(idx)) else 0,
            .ground, .int_const => 0,
            .app => |a| blk: {
                var m: u64 = 0;
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    m |= self.patternVarMask(arg);
                }
                break :blk m;
            },
            .array_select => |s| self.patternVarMask(s.arr) | self.patternVarMask(s.idx),
            .array_store => |st| self.patternVarMask(st.arr) | self.patternVarMask(st.idx) | self.patternVarMask(st.val),
            .int_add => |p| self.patternVarMask(p.lhs) | self.patternVarMask(p.rhs),
            .int_sub => |p| self.patternVarMask(p.lhs) | self.patternVarMask(p.rhs),
            .int_mul_const => |m| self.patternVarMask(m.inner),
        };
    }

    fn patternSize(self: *const QuantEngine, tid: PatTermId) usize {
        return switch (self.pat_terms.items[tid]) {
            .bvar, .ground, .int_const => 1,
            .app => |a| blk: {
                var s: usize = 1;
                for (self.pat_args.items[a.args_offset..][0..a.args_len]) |arg| {
                    s += self.patternSize(arg);
                }
                break :blk s;
            },
            .array_select => |s| 1 + self.patternSize(s.arr) + self.patternSize(s.idx),
            .array_store => |st| 1 + self.patternSize(st.arr) + self.patternSize(st.idx) + self.patternSize(st.val),
            .int_add => |p| 1 + self.patternSize(p.lhs) + self.patternSize(p.rhs),
            .int_sub => |p| 1 + self.patternSize(p.lhs) + self.patternSize(p.rhs),
            .int_mul_const => |m| 1 + self.patternSize(m.inner),
        };
    }

    // =========================================================================
    // Shared-Prefix Compiled E-Matching Code Tree Construction & Execution
    // =========================================================================

    fn tryCompileSingleTriggerCodeTree(
        self: *QuantEngine,
        ax_idx: u32,
        num_vars: u32,
        trig: PatTermId,
    ) Allocator.Error!bool {
        if (!self.isPureEufPatternSubterm(trig)) return false;
        const top = self.patternTopSig(trig) orelse return false;
        const top_args: []const PatTermId = if (top.slice_opt) |sl| sl else &top.args;
        const sig: SigKey = .{ .func_id = top.func_id, .arity = @intCast(top_args.len) };

        var ops: std.ArrayList(CodeOp) = .empty;
        defer ops.deinit(self.allocator);

        var next_reg: u16 = 1; // `reg 0` = root candidate ground `TermId`
        var bvar_reg: [32]?u16 = .{null} ** 32;

        if (!try self.emitPatternSubtreeOps(0, top_args, &next_reg, &bvar_reg, &ops)) {
            return false;
        }
        for (0..num_vars) |v| {
            if (bvar_reg[v] == null) return false;
        }
        try ops.append(self.allocator, .{ .yield_match = .{
            .axiom_idx = ax_idx,
            .num_vars = @intCast(num_vars),
        } });

        // Merge `ops` into the shared-prefix `CodeRoot` trie for `sig`!
        const gop = try self.code_roots.getOrPut(self.allocator, sig);
        if (!gop.found_existing) {
            gop.value_ptr.* = .{ .sig = sig };
        }
        var cur_node_opt: ?u32 = null;
        for (ops.items) |op| {
            const children_ptr: *std.ArrayList(u32) = if (cur_node_opt) |nid|
                &self.code_nodes.items[nid].children
            else
                &self.code_roots.getPtr(sig).?.children;

            var found_child: ?u32 = null;
            for (children_ptr.items) |cid| {
                if (CodeOp.eql(self.code_nodes.items[cid].op, op)) {
                    found_child = cid;
                    break;
                }
            }
            if (found_child) |cid| {
                cur_node_opt = cid;
            } else {
                const new_id: u32 = @intCast(self.code_nodes.items.len);
                try self.code_nodes.append(self.allocator, .{ .op = op });
                // Re-fetch `children_ptr` after `code_nodes.append` in case `code_nodes` reallocated!
                const dst_children: *std.ArrayList(u32) = if (cur_node_opt) |nid|
                    &self.code_nodes.items[nid].children
                else
                    &self.code_roots.getPtr(sig).?.children;
                try dst_children.append(self.allocator, new_id);
                cur_node_opt = new_id;
            }
        }
        return true;
    }

    fn emitPatternSubtreeOps(
        self: *const QuantEngine,
        app_reg: u16,
        pat_args_slice: []const PatTermId,
        next_reg: *u16,
        bvar_reg: *[32]?u16,
        ops: *std.ArrayList(CodeOp),
    ) Allocator.Error!bool {
        // 1. Load all argument canonical reps first + emit eager ground/duplicate checks BEFORE nested branches!
        var arg_regs = try self.allocator.alloc(u16, pat_args_slice.len);
        defer self.allocator.free(arg_regs);

        for (pat_args_slice, 0..) |arg_pat, idx| {
            if (next_reg.* >= 250) return false;
            const r = next_reg.*;
            next_reg.* += 1;
            arg_regs[idx] = r;
            try ops.append(self.allocator, .{ .load_arg_rep = .{
                .app_reg = app_reg,
                .arg_idx = @intCast(idx),
                .dst_reg = r,
            } });

            switch (self.pat_terms.items[arg_pat]) {
                .ground => |gt| try ops.append(self.allocator, .{ .check_ground = .{ .reg = r, .ground_term = gt } }),
                .bvar => |bidx| {
                    if (bidx >= 32) return false;
                    if (bvar_reg[bidx]) |prev_r| {
                        try ops.append(self.allocator, .{ .compare_regs = .{ .reg_a = prev_r, .reg_b = r } });
                    } else {
                        bvar_reg[bidx] = r;
                        try ops.append(self.allocator, .{ .bind_bvar = .{ .bvar = @intCast(bidx), .reg = r } });
                    }
                },
                else => {},
            }
        }

        // 2. Recurse into nested `app` / `array_select` sub-patterns via `choose_app`:
        for (pat_args_slice, 0..) |arg_pat, idx| {
            if (self.patternTopSig(arg_pat)) |sub_top| {
                const sub_args: []const PatTermId = if (sub_top.slice_opt) |sl| sl else &sub_top.args;
                if (next_reg.* >= 250) return false;
                const child_app_reg = next_reg.*;
                next_reg.* += 1;
                try ops.append(self.allocator, .{ .choose_app = .{
                    .class_reg = arg_regs[idx],
                    .func_id = sub_top.func_id,
                    .arity = @intCast(sub_args.len),
                    .dst_app_reg = child_app_reg,
                } });
                if (!try self.emitPatternSubtreeOps(child_app_reg, sub_args, next_reg, bvar_reg, ops)) {
                    return false;
                }
            }
        }
        return true;
    }

    const EGraphIndex = struct {
        sig_apps: std.AutoHashMapUnmanaged(SigKey, std.ArrayList(TermId)) = .empty,
        class_sig_apps: std.AutoHashMapUnmanaged(ClassSigKey, std.ArrayList(TermId)) = .empty,
        arg_posting: std.AutoHashMapUnmanaged(ArgPostKey, std.ArrayList(TermId)) = .empty,
        dedup_congr: std.AutoHashMapUnmanaged(u64, void) = .empty,

        fn deinit(self: *EGraphIndex, allocator: Allocator) void {
            var it1 = self.sig_apps.valueIterator();
            while (it1.next()) |l| l.deinit(allocator);
            self.sig_apps.deinit(allocator);

            var it2 = self.class_sig_apps.valueIterator();
            while (it2.next()) |l| l.deinit(allocator);
            self.class_sig_apps.deinit(allocator);

            var it3 = self.arg_posting.valueIterator();
            while (it3.next()) |l| l.deinit(allocator);
            self.arg_posting.deinit(allocator);

            self.dedup_congr.deinit(allocator);
        }
    };

    fn buildEGraphIndex(self: *const QuantEngine, euf: *const euf_mod.EufSolver, need_postings: bool) Allocator.Error!EGraphIndex {
        var idx: EGraphIndex = .{};
        errdefer idx.deinit(self.allocator);

        for (euf.app_terms.items) |app| {
            const cn = euf.nodes.items[app];
            const sig: SigKey = .{ .func_id = cn.func_id, .arity = cn.args_len };
            // O(1) 64-bit Bloom fingerprint filter + exact registered-signature filter!
            if ((self.sig_bloom & sigBloomBit(sig)) == 0) continue;
            if (!self.registered_sigs.contains(sig)) continue;

            // Congruence-canonical argument tuple hash `(func_id, find(arg_0), ..., find(arg_{k-1}))`
            // so congruent duplicate terms in an equivalence class are visited AT MOST ONCE!
            const raw_args = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
            var ch = std.hash.Wyhash.init(0x517cc1b727220a95);
            ch.update(std.mem.asBytes(&cn.func_id));
            ch.update(std.mem.asBytes(&cn.args_len));
            for (raw_args) |ga| {
                const ar = euf.find(ga);
                ch.update(std.mem.asBytes(&ar));
            }
            const c_hash = ch.final();
            const dg = try idx.dedup_congr.getOrPut(self.allocator, c_hash);
            if (dg.found_existing) continue;

            const sg = try idx.sig_apps.getOrPut(self.allocator, sig);
            if (!sg.found_existing) sg.value_ptr.* = .empty;
            try sg.value_ptr.append(self.allocator, app);

            const rep = euf.find(app);
            const csk: ClassSigKey = .{ .rep = rep, .func_id = cn.func_id, .arity = cn.args_len };
            const cg = try idx.class_sig_apps.getOrPut(self.allocator, csk);
            if (!cg.found_existing) cg.value_ptr.* = .empty;
            try cg.value_ptr.append(self.allocator, app);

            if (need_postings and cn.args_len <= 16) {
                for (raw_args, 0..) |ga, apos| {
                    const apk: ArgPostKey = .{
                        .func_id = cn.func_id,
                        .arity = @intCast(cn.args_len),
                        .arg_pos = @intCast(apos),
                        .arg_rep = euf.find(ga),
                    };
                    const pg = try idx.arg_posting.getOrPut(self.allocator, apk);
                    if (!pg.found_existing) pg.value_ptr.* = .empty;
                    try pg.value_ptr.append(self.allocator, app);
                }
            }
        }
        return idx;
    }

    fn execCodeNode(
        self: *QuantEngine,
        node_id: u32,
        regs: *[256]TermId,
        bvars: *[32]TermId,
        sat_solver: *const sat.SatSolver,
        euf: *const euf_mod.EufSolver,
        index: *const EGraphIndex,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        self.stats.code_tree_ops_executed += 1;
        const node = self.code_nodes.items[node_id];

        switch (node.op) {
            .load_arg_rep => |op| {
                const app_term = regs[op.app_reg];
                const cn = euf.nodes.items[app_term];
                const raw_arg = euf.arg_pool.items[cn.args_offset + op.arg_idx];
                regs[op.dst_reg] = euf.find(raw_arg);
                for (node.children.items) |cid| {
                    try self.execCodeNode(cid, regs, bvars, sat_solver, euf, index, out_bindings);
                }
            },
            .check_ground => |op| {
                if (regs[op.reg] != euf.find(op.ground_term)) return;
                for (node.children.items) |cid| {
                    try self.execCodeNode(cid, regs, bvars, sat_solver, euf, index, out_bindings);
                }
            },
            .compare_regs => |op| {
                if (regs[op.reg_a] != regs[op.reg_b]) return;
                for (node.children.items) |cid| {
                    try self.execCodeNode(cid, regs, bvars, sat_solver, euf, index, out_bindings);
                }
            },
            .bind_bvar => |op| {
                bvars[op.bvar] = regs[op.reg];
                for (node.children.items) |cid| {
                    try self.execCodeNode(cid, regs, bvars, sat_solver, euf, index, out_bindings);
                }
            },
            .choose_app => |op| {
                const csk: ClassSigKey = .{
                    .rep = regs[op.class_reg],
                    .func_id = op.func_id,
                    .arity = op.arity,
                };
                const bucket = index.class_sig_apps.get(csk) orelse return;
                for (bucket.items) |cand_app| {
                    if (self.total_instances >= self.max_instances) return;
                    regs[op.dst_app_reg] = cand_app;
                    for (node.children.items) |cid| {
                        try self.execCodeNode(cid, regs, bvars, sat_solver, euf, index, out_bindings);
                    }
                }
            },
            .yield_match => |op| {
                const ax = self.axioms.items[op.axiom_idx];
                if (sat_solver.litVal(ax.guard_lit) == .true_) {
                    const subst = bvars[0..op.num_vars];
                    const h = hashBinding(op.axiom_idx, subst);
                    if (!self.seen_hashes.contains(h)) {
                        try self.seen_hashes.put(self.allocator, h, {});
                        const copy = try self.allocator.dupe(TermId, subst);
                        errdefer self.allocator.free(copy);
                        try out_bindings.append(self.allocator, .{ .axiom_idx = op.axiom_idx, .subst = copy });
                        self.total_instances += 1;
                    }
                }
                for (node.children.items) |cid| {
                    try self.execCodeNode(cid, regs, bvars, sat_solver, euf, index, out_bindings);
                }
            },
        }
    }

    // --- E-Matching Modulo EUF Congruence Classes ---

    /// Runs one E-matching round across all currently active axioms (`sat_solver.litVal(ax.guard_lit) == .true_`).
    /// Appends new canonical `MatchBinding`s to `out_bindings` (caller frees each `subst` slice).
    pub fn findNewMatches(
        self: *QuantEngine,
        sat_solver: *const sat.SatSolver,
        euf: *const euf_mod.EufSolver,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (!self.enable_code_tree) {
            return self.findNewMatchesLegacyLinear(sat_solver, euf, out_bindings);
        }

        // Check whether any active axiom requires multi-trigger inverted postings or fallback matching:
        var has_active_single = false;
        var has_active_multi = false;
        for (self.axioms.items) |ax| {
            if (sat_solver.litVal(ax.guard_lit) != .true_) continue;
            if (ax.triggers.len == 0 or ax.num_vars == 0) continue;
            if (ax.triggers.len == 1 and ax.num_vars <= 32 and self.isPureEufPatternSubterm(ax.triggers[0])) {
                has_active_single = true;
            } else {
                has_active_multi = true;
            }
        }
        if (!has_active_single and !has_active_multi) return;

        var index = try self.buildEGraphIndex(euf, has_active_multi);
        defer index.deinit(self.allocator);

        // 1. Execute shared-prefix Compiled Code Tree for all single-trigger axioms!
        if (has_active_single) {
            var regs: [256]TermId = .{euf_mod.invalid_term} ** 256;
            var bvars: [32]TermId = .{euf_mod.invalid_term} ** 32;
            var rit = self.code_roots.iterator();
            while (rit.next()) |entry| {
                if (self.total_instances >= self.max_instances) break;
                const bucket = index.sig_apps.get(entry.key_ptr.*) orelse continue;
                for (bucket.items) |root_app| {
                    if (self.total_instances >= self.max_instances) break;
                    self.stats.indexed_candidates_visited += 1;
                    regs[0] = root_app;
                    for (entry.value_ptr.children.items) |cid| {
                        try self.execCodeNode(cid, &regs, &bvars, sat_solver, euf, &index, out_bindings);
                    }
                }
            }
        }

        // 2. Execute Inverted-Argument Leapfrog Joins for multi-triggers (`triggers.len >= 2`)!
        if (has_active_multi) {
            for (self.axioms.items, 0..) |ax, ax_idx| {
                if (self.total_instances >= self.max_instances) break;
                if (sat_solver.litVal(ax.guard_lit) != .true_) continue;
                if (ax.triggers.len == 0 or ax.num_vars == 0) continue;
                if (ax.triggers.len == 1 and ax.num_vars <= 32 and self.isPureEufPatternSubterm(ax.triggers[0])) continue;

                const subst = try self.allocator.alloc(TermId, ax.num_vars);
                defer self.allocator.free(subst);
                @memset(subst, euf_mod.invalid_term);

                try self.matchIndexedTriggerList(
                    @intCast(ax_idx),
                    ax.triggers,
                    0,
                    subst,
                    euf,
                    &index,
                    out_bindings,
                );
            }
        }
    }

    fn matchIndexedTriggerList(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        index: *const EGraphIndex,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (trig_pos == triggers.len) {
            for (subst) |s| if (s == euf_mod.invalid_term) return;
            const h = hashBinding(ax_idx, subst);
            if (self.seen_hashes.contains(h)) return;
            try self.seen_hashes.put(self.allocator, h, {});
            const copy = try self.allocator.dupe(TermId, subst);
            errdefer self.allocator.free(copy);
            try out_bindings.append(self.allocator, .{ .axiom_idx = ax_idx, .subst = copy });
            self.total_instances += 1;
            return;
        }

        const trig = triggers[trig_pos];
        const top = self.patternTopSig(trig) orelse return;
        const pat_arg_slice: []const PatTermId = if (top.slice_opt) |sl| sl else &top.args;
        const arity: u32 = @intCast(pat_arg_slice.len);
        const sig: SigKey = .{ .func_id = top.func_id, .arity = arity };

        // Selectivity-ordered Inverted-Argument Lookup:
        // Pick the bound/ground argument position with the smallest posting list!
        var best_post: ?[]const TermId = null;
        if (arity <= 16) {
            for (pat_arg_slice, 0..) |arg_p, apos| {
                const target_rep_opt: ?TermId = switch (self.pat_terms.items[arg_p]) {
                    .ground => |gt| euf.find(gt),
                    .bvar => |bidx| if (subst[bidx] != euf_mod.invalid_term) subst[bidx] else null,
                    else => null,
                };
                if (target_rep_opt) |trep| {
                    const apk: ArgPostKey = .{
                        .func_id = top.func_id,
                        .arity = @intCast(arity),
                        .arg_pos = @intCast(apos),
                        .arg_rep = trep,
                    };
                    const plist = index.arg_posting.get(apk) orelse return; // O(1) empty-join prune!
                    if (best_post == null or plist.items.len < best_post.?.len) {
                        best_post = plist.items;
                    }
                }
            }
        }

        const cands: []const TermId = if (best_post) |bp| bp else blk_all: {
            const all_sig = index.sig_apps.get(sig) orelse return;
            break :blk_all all_sig.items;
        };

        self.stats.multi_trigger_joins += 1;
        for (cands) |cand| {
            if (self.total_instances >= self.max_instances) return;
            self.stats.indexed_candidates_visited += 1;
            const cn = euf.nodes.items[cand];
            const ground_args = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
            try self.matchIndexedArgList(ax_idx, triggers, trig_pos, pat_arg_slice, ground_args, 0, subst, euf, index, out_bindings);
        }
    }

    fn matchIndexedArgList(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        pat_args_slice: []const PatTermId,
        ground_args: []const TermId,
        arg_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        index: *const EGraphIndex,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (arg_pos == pat_args_slice.len) {
            return self.matchIndexedTriggerList(ax_idx, triggers, trig_pos + 1, subst, euf, index, out_bindings);
        }
        const pat_id = pat_args_slice[arg_pos];
        const rep = euf.find(ground_args[arg_pos]);
        switch (self.pat_terms.items[pat_id]) {
            .bvar => |bidx| {
                if (subst[bidx] == euf_mod.invalid_term) {
                    subst[bidx] = rep;
                    defer subst[bidx] = euf_mod.invalid_term;
                    try self.matchIndexedArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, index, out_bindings);
                } else if (subst[bidx] == rep) {
                    try self.matchIndexedArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, index, out_bindings);
                }
            },
            .ground => |gt| {
                if (euf.find(gt) == rep) {
                    try self.matchIndexedArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, index, out_bindings);
                }
            },
            else => {
                const sub_top = self.patternTopSig(pat_id) orelse return;
                const nested_pat: []const PatTermId = if (sub_top.slice_opt) |sl| sl else &sub_top.args;
                const csk: ClassSigKey = .{
                    .rep = rep,
                    .func_id = sub_top.func_id,
                    .arity = @intCast(nested_pat.len),
                };
                const bucket = index.class_sig_apps.get(csk) orelse return;
                for (bucket.items) |cand| {
                    if (self.total_instances >= self.max_instances) return;
                    const cn = euf.nodes.items[cand];
                    const nested_ground = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
                    try self.matchIndexedNestedArgs(
                        ax_idx,
                        triggers,
                        trig_pos,
                        nested_pat,
                        nested_ground,
                        0,
                        pat_args_slice,
                        ground_args,
                        arg_pos + 1,
                        subst,
                        euf,
                        index,
                        out_bindings,
                    );
                }
            },
        }
    }

    fn matchIndexedNestedArgs(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        inner_pat: []const PatTermId,
        inner_ground: []const TermId,
        inner_pos: usize,
        outer_pat: []const PatTermId,
        outer_ground: []const TermId,
        outer_next_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        index: *const EGraphIndex,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (inner_pos == inner_pat.len) {
            return self.matchIndexedArgList(ax_idx, triggers, trig_pos, outer_pat, outer_ground, outer_next_pos, subst, euf, index, out_bindings);
        }
        const pid = inner_pat[inner_pos];
        const rep = euf.find(inner_ground[inner_pos]);
        switch (self.pat_terms.items[pid]) {
            .bvar => |bidx| {
                if (subst[bidx] == euf_mod.invalid_term) {
                    subst[bidx] = rep;
                    defer subst[bidx] = euf_mod.invalid_term;
                    try self.matchIndexedNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, index, out_bindings);
                } else if (subst[bidx] == rep) {
                    try self.matchIndexedNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, index, out_bindings);
                }
            },
            .ground => |gt| {
                if (euf.find(gt) == rep) {
                    try self.matchIndexedNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, index, out_bindings);
                }
            },
            else => {
                const sub_top = self.patternTopSig(pid) orelse return;
                const sub_pat: []const PatTermId = if (sub_top.slice_opt) |sl| sl else &sub_top.args;
                const csk: ClassSigKey = .{
                    .rep = rep,
                    .func_id = sub_top.func_id,
                    .arity = @intCast(sub_pat.len),
                };
                const bucket = index.class_sig_apps.get(csk) orelse return;
                for (bucket.items) |cand| {
                    if (self.total_instances >= self.max_instances) return;
                    const cn = euf.nodes.items[cand];
                    const sub_ground = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
                    var saved_vars: [16]u32 = undefined;
                    var n_saved: usize = 0;
                    var ok = true;
                    for (sub_pat, sub_ground) |sp, sg| {
                        const srep = euf.find(sg);
                        switch (self.pat_terms.items[sp]) {
                            .bvar => |bidx| {
                                if (subst[bidx] == euf_mod.invalid_term) {
                                    if (n_saved < saved_vars.len) {
                                        subst[bidx] = srep;
                                        saved_vars[n_saved] = bidx;
                                        n_saved += 1;
                                    } else ok = false;
                                } else if (subst[bidx] != srep) ok = false;
                            },
                            .ground => |gt| if (euf.find(gt) != srep) {
                                ok = false;
                            },
                            else => ok = false,
                        }
                        if (!ok) break;
                    }
                    defer for (saved_vars[0..n_saved]) |bv_i| {
                        subst[bv_i] = euf_mod.invalid_term;
                    };
                    if (ok) {
                        try self.matchIndexedNestedArgs(ax_idx, triggers, trig_pos, inner_pat, inner_ground, inner_pos + 1, outer_pat, outer_ground, outer_next_pos, subst, euf, index, out_bindings);
                    }
                }
            },
        }
    }

    // --- Legacy Linear Scan (`enable_code_tree = false`, preserved for A/B benchmarking) ---

    fn findNewMatchesLegacyLinear(
        self: *QuantEngine,
        sat_solver: *const sat.SatSolver,
        euf: *const euf_mod.EufSolver,
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        var class_apps: std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)) = .empty;
        defer {
            var it = class_apps.valueIterator();
            while (it.next()) |list| list.deinit(self.allocator);
            class_apps.deinit(self.allocator);
        }
        for (euf.app_terms.items) |app| {
            const rep = euf.find(app);
            const gop = try class_apps.getOrPut(self.allocator, rep);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(self.allocator, app);
        }

        for (self.axioms.items, 0..) |ax, ax_idx| {
            if (self.total_instances >= self.max_instances) break;
            if (sat_solver.litVal(ax.guard_lit) != .true_) continue;
            if (ax.triggers.len == 0 or ax.num_vars == 0) continue;

            const subst = try self.allocator.alloc(TermId, ax.num_vars);
            defer self.allocator.free(subst);
            @memset(subst, euf_mod.invalid_term);

            try self.matchLegacyTriggerList(@intCast(ax_idx), ax.triggers, 0, subst, euf, &class_apps, out_bindings);
        }
    }

    fn matchLegacyTriggerList(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        class_apps: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)),
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (trig_pos == triggers.len) {
            for (subst) |s| if (s == euf_mod.invalid_term) return;
            const h = hashBinding(ax_idx, subst);
            if (self.seen_hashes.contains(h)) return;
            try self.seen_hashes.put(self.allocator, h, {});
            const copy = try self.allocator.dupe(TermId, subst);
            errdefer self.allocator.free(copy);
            try out_bindings.append(self.allocator, .{ .axiom_idx = ax_idx, .subst = copy });
            self.total_instances += 1;
            return;
        }
        const trig = triggers[trig_pos];
        const top = self.patternTopSig(trig) orelse return;
        const pat_arg_slice: []const PatTermId = if (top.slice_opt) |sl| sl else &top.args;
        for (euf.app_terms.items) |cand| {
            if (self.total_instances >= self.max_instances) return;
            self.stats.indexed_candidates_visited += 1;
            const cn = euf.nodes.items[cand];
            if (cn.func_id != top.func_id or cn.args_len != pat_arg_slice.len) continue;
            const rep = euf.find(cand);
            const apps_list = class_apps.get(rep) orelse continue;
            for (apps_list.items) |ca| {
                const cna = euf.nodes.items[ca];
                if (cna.func_id != top.func_id or cna.args_len != pat_arg_slice.len) continue;
                const gargs = euf.arg_pool.items[cna.args_offset..][0..cna.args_len];
                try self.matchLegacyArgList(ax_idx, triggers, trig_pos, pat_arg_slice, gargs, 0, subst, euf, class_apps, out_bindings);
            }
        }
    }

    fn matchLegacyArgList(
        self: *QuantEngine,
        ax_idx: u32,
        triggers: []const PatTermId,
        trig_pos: usize,
        pat_args_slice: []const PatTermId,
        ground_args: []const TermId,
        arg_pos: usize,
        subst: []TermId,
        euf: *const euf_mod.EufSolver,
        class_apps: *const std.AutoHashMapUnmanaged(TermId, std.ArrayList(TermId)),
        out_bindings: *std.ArrayList(MatchBinding),
    ) Allocator.Error!void {
        if (self.total_instances >= self.max_instances) return;
        if (arg_pos == pat_args_slice.len) {
            return self.matchLegacyTriggerList(ax_idx, triggers, trig_pos + 1, subst, euf, class_apps, out_bindings);
        }
        const pat_id = pat_args_slice[arg_pos];
        const rep = euf.find(ground_args[arg_pos]);
        switch (self.pat_terms.items[pat_id]) {
            .bvar => |bidx| {
                if (subst[bidx] == euf_mod.invalid_term) {
                    subst[bidx] = rep;
                    defer subst[bidx] = euf_mod.invalid_term;
                    try self.matchLegacyArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                } else if (subst[bidx] == rep) {
                    try self.matchLegacyArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                }
            },
            .ground => |gt| {
                if (euf.find(gt) == rep) {
                    try self.matchLegacyArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                }
            },
            else => {
                const sub_top = self.patternTopSig(pat_id) orelse return;
                const nested_pat: []const PatTermId = if (sub_top.slice_opt) |sl| sl else &sub_top.args;
                const apps_list = class_apps.get(rep) orelse return;
                for (apps_list.items) |cand| {
                    const cn = euf.nodes.items[cand];
                    if (cn.func_id != sub_top.func_id or cn.args_len != nested_pat.len) continue;
                    const ng = euf.arg_pool.items[cn.args_offset..][0..cn.args_len];
                    var saved_vars: [16]u32 = undefined;
                    var n_saved: usize = 0;
                    var ok = true;
                    for (nested_pat, ng) |sp, sg| {
                        const srep = euf.find(sg);
                        switch (self.pat_terms.items[sp]) {
                            .bvar => |bidx| {
                                if (subst[bidx] == euf_mod.invalid_term) {
                                    if (n_saved < saved_vars.len) {
                                        subst[bidx] = srep;
                                        saved_vars[n_saved] = bidx;
                                        n_saved += 1;
                                    } else ok = false;
                                } else if (subst[bidx] != srep) ok = false;
                            },
                            .ground => |gt| if (euf.find(gt) != srep) {
                                ok = false;
                            },
                            else => ok = false,
                        }
                        if (!ok) break;
                    }
                    defer for (saved_vars[0..n_saved]) |bv_i| {
                        subst[bv_i] = euf_mod.invalid_term;
                    };
                    if (ok) {
                        try self.matchLegacyArgList(ax_idx, triggers, trig_pos, pat_args_slice, ground_args, arg_pos + 1, subst, euf, class_apps, out_bindings);
                    }
                }
            },
        }
    }
};

pub fn hashBinding(axiom_idx: u32, subst: []const TermId) u64 {
    var h = std.hash.Wyhash.init(0x9e3779b97f4a7c15);
    h.update(std.mem.asBytes(&axiom_idx));
    for (subst) |t| h.update(std.mem.asBytes(&t));
    return h.final();
}
