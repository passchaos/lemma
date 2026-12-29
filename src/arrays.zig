const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");

pub const TermId = euf_mod.TermId;
pub const ArraySortId = u32;

pub const ArrayElemKind = enum(u8) {
    uf,
    int,
    bv,
    bv_prop,
};

pub const ArraySortSpec = struct {
    idx_kind: ArrayElemKind,
    idx_param: u32, // uf sort_id, 0 for int, bit-width for bv / bv_prop
    elem_kind: ArrayElemKind,
    elem_param: u32,

    pub fn eql(a: ArraySortSpec, b: ArraySortSpec) bool {
        return a.idx_kind == b.idx_kind and a.idx_param == b.idx_param and
            a.elem_kind == b.elem_kind and a.elem_param == b.elem_param;
    }
};

pub const ArraySortInfo = struct {
    spec: ArraySortSpec,
    select_func_id: u32,
    store_func_id: u32,
    const_arr_func_id: u32,
};

pub const StoreRecord = struct {
    term: TermId,
    base: TermId,
    idx: TermId,
    val: TermId,
    sort_id: ArraySortId,
};

pub const SelectRecord = struct {
    term: TermId,
    arr: TermId,
    idx: TermId,
    sort_id: ArraySortId,
};

pub const ConstArrayRecord = struct {
    term: TermId,
    default_val: TermId,
    sort_id: ArraySortId,
};

pub const MapArrayOp = union(enum) {
    uf_func: u32,
    int_add,
    int_sub,
    int_neg,
    bv_not,
    bv_neg,
    bv_and,
    bv_or,
    bv_xor,
    bv_add,
    bv_sub,
    bv_mul,
};

pub const MapRecord = struct {
    term: TermId,
    op: MapArrayOp,
    arity: u8,
    arg0: TermId,
    arg0_sort: ArraySortId,
    arg1: TermId = 0,
    arg1_sort: ArraySortId = 0,
    res_sort: ArraySortId,
};

/// Pending Read-Over-Write, Constant-Array, Pointwise-Map, or Extensionality lemma returned by
/// `ArraySolver` so `SmtSolver` can instantiate terms & clauses cleanly at SAT level 0.
pub const PendingArrayAction = union(enum) {
    row: struct {
        sort_id: ArraySortId,
        store_rec: StoreRecord,
        select_rec: SelectRecord,
    },
    const_read: struct {
        arr_term: TermId,
        select_arr: TermId,
        select_term: TermId,
        default_val: TermId,
    },
    map_read: struct {
        map_rec: MapRecord,
        select_rec: SelectRecord,
    },
    extensionality: struct {
        sort_id: ArraySortId,
        lhs: TermId,
        rhs: TermId,
    },
};

/// First-Class Lazy + Store-Forwarding CDCL(T) Theory of Arrays (`QF_AX` / `QF_AUFLIA` / `QF_ABV`).
///
/// Implements McCarthy Read-Over-Write (RoW1 / RoW2), SMT-LIB2 `((as const (Array ...)) val)`
/// constant-initialized memory arrays, SMT-LIB2 `((_ map f) a ...)` pointwise array combinators,
/// word-level store-chain lookup tables (`store_by_term`, `const_by_term`, `map_by_term`), and
/// Extensionality lazily on top of `EufSolver` congruence classes.
pub const ArraySolver = struct {
    allocator: Allocator,
    sorts: std.ArrayList(ArraySortInfo) = .empty,
    stores: std.ArrayList(StoreRecord) = .empty,
    selects: std.ArrayList(SelectRecord) = .empty,
    const_arrays: std.ArrayList(ConstArrayRecord) = .empty,
    map_arrays: std.ArrayList(MapRecord) = .empty,

    // Fast lookup of every registered array-sorted EUF term -> its ArraySortId.
    term_sort: std.AutoHashMapUnmanaged(TermId, ArraySortId) = .empty,
    // Direct store-chain, constant-array, and map-array lookup tables for O(1) forwarding!
    store_by_term: std.AutoHashMapUnmanaged(TermId, StoreRecord) = .empty,
    const_by_term: std.AutoHashMapUnmanaged(TermId, TermId) = .empty,
    map_by_term: std.AutoHashMapUnmanaged(TermId, MapRecord) = .empty,
    // Deduplication of already-recorded select terms & emitted lemmas.
    select_seen: std.AutoHashMapUnmanaged(TermId, void) = .empty,
    row_emitted: std.AutoHashMapUnmanaged(u64, void) = .empty,
    const_emitted: std.AutoHashMapUnmanaged(u64, void) = .empty,
    map_emitted: std.AutoHashMapUnmanaged(u64, void) = .empty,
    ext_emitted: std.AutoHashMapUnmanaged(u64, void) = .empty,

    // Statistics for diagnostics / benchmarks.
    row_lemmas_emitted: usize = 0,
    map_lemmas_emitted: usize = 0,
    ext_lemmas_emitted: usize = 0,

    pub fn init(allocator: Allocator) ArraySolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *ArraySolver) void {
        self.sorts.deinit(self.allocator);
        self.stores.deinit(self.allocator);
        self.selects.deinit(self.allocator);
        self.const_arrays.deinit(self.allocator);
        self.map_arrays.deinit(self.allocator);
        self.term_sort.deinit(self.allocator);
        self.store_by_term.deinit(self.allocator);
        self.const_by_term.deinit(self.allocator);
        self.map_by_term.deinit(self.allocator);
        self.select_seen.deinit(self.allocator);
        self.row_emitted.deinit(self.allocator);
        self.const_emitted.deinit(self.allocator);
        self.map_emitted.deinit(self.allocator);
        self.ext_emitted.deinit(self.allocator);
    }

    pub fn hasArrays(self: *const ArraySolver) bool {
        return self.sorts.items.len > 0;
    }

    /// Interns an `(Array Index Elem)` sort and returns its `ArraySortId` (allocating fresh
    /// EUF function IDs for `select`, `store`, and `const_arr` via `next_func_id` if newly created).
    pub fn internSort(self: *ArraySolver, spec: ArraySortSpec, next_func_id: *u32) Allocator.Error!ArraySortId {
        for (self.sorts.items, 0..) |info, idx| {
            if (info.spec.eql(spec)) return @intCast(idx);
        }
        const id: ArraySortId = @intCast(self.sorts.items.len);
        const sel_fid = next_func_id.*;
        next_func_id.* += 1;
        const sto_fid = next_func_id.*;
        next_func_id.* += 1;
        const cst_fid = next_func_id.*;
        next_func_id.* += 1;
        try self.sorts.append(self.allocator, .{
            .spec = spec,
            .select_func_id = sel_fid,
            .store_func_id = sto_fid,
            .const_arr_func_id = cst_fid,
        });
        return id;
    }

    pub fn sortInfo(self: *const ArraySolver, sort_id: ArraySortId) ArraySortInfo {
        return self.sorts.items[sort_id];
    }

    pub fn registerArrayTerm(self: *ArraySolver, term: TermId, sort_id: ArraySortId) Allocator.Error!void {
        try self.term_sort.put(self.allocator, term, sort_id);
    }

    pub fn recordStore(self: *ArraySolver, rec: StoreRecord) Allocator.Error!void {
        try self.term_sort.put(self.allocator, rec.term, rec.sort_id);
        try self.term_sort.put(self.allocator, rec.base, rec.sort_id);
        const gop = try self.store_by_term.getOrPut(self.allocator, rec.term);
        if (!gop.found_existing) {
            gop.value_ptr.* = rec;
            errdefer _ = self.store_by_term.remove(rec.term);
            try self.stores.append(self.allocator, rec);
        }
    }

    pub fn recordConstArray(self: *ArraySolver, rec: ConstArrayRecord) Allocator.Error!void {
        try self.term_sort.put(self.allocator, rec.term, rec.sort_id);
        const gop = try self.const_by_term.getOrPut(self.allocator, rec.term);
        if (!gop.found_existing) {
            gop.value_ptr.* = rec.default_val;
            errdefer _ = self.const_by_term.remove(rec.term);
            try self.const_arrays.append(self.allocator, rec);
        }
    }

    pub fn recordMapArray(self: *ArraySolver, rec: MapRecord) Allocator.Error!void {
        try self.term_sort.put(self.allocator, rec.term, rec.res_sort);
        try self.term_sort.put(self.allocator, rec.arg0, rec.arg0_sort);
        if (rec.arity >= 2) try self.term_sort.put(self.allocator, rec.arg1, rec.arg1_sort);
        const gop = try self.map_by_term.getOrPut(self.allocator, rec.term);
        if (!gop.found_existing) {
            gop.value_ptr.* = rec;
            errdefer _ = self.map_by_term.remove(rec.term);
            try self.map_arrays.append(self.allocator, rec);
        }
    }

    pub fn recordSelect(self: *ArraySolver, rec: SelectRecord) Allocator.Error!void {
        try self.term_sort.put(self.allocator, rec.arr, rec.sort_id);
        const gop = try self.select_seen.getOrPut(self.allocator, rec.term);
        if (!gop.found_existing) {
            errdefer _ = self.select_seen.remove(rec.term);
            try self.selects.append(self.allocator, rec);
        }
    }

    inline fn pairKey(a: TermId, b: TermId) u64 {
        return (@as(u64, a) << 32) | @as(u64, b);
    }

    inline fn unorderedPairKey(a: TermId, b: TermId) u64 {
        const lo = @min(a, b);
        const hi = @max(a, b);
        return (@as(u64, lo) << 32) | @as(u64, hi);
    }

    /// Scans active EUF congruence classes and disequalities to collect all missing
    /// Read-Over-Write (`select(store(a, i, v), j)`), Constant-Array (`select(const(v), j) == v`),
    /// Pointwise-Map (`select(map(f, a, b), j) == f(select(a, j), select(b, j))`), and Extensionality lemmas.
    pub fn collectPendingActions(
        self: *ArraySolver,
        euf: *euf_mod.EufSolver,
        out: *std.ArrayList(PendingArrayAction),
    ) Allocator.Error!void {
        for (self.selects.items) |sel| {
            const sel_arr_rep = euf.find(sel.arr);
            for (self.stores.items) |st| {
                if (sel.sort_id != st.sort_id) continue;
                if (euf.find(st.term) != sel_arr_rep) continue;

                const key = pairKey(st.term, sel.term);
                if (self.row_emitted.contains(key)) continue;
                try self.row_emitted.put(self.allocator, key, {});
                errdefer _ = self.row_emitted.remove(key);
                try out.append(self.allocator, .{ .row = .{
                    .sort_id = sel.sort_id,
                    .store_rec = st,
                    .select_rec = sel,
                } });
                self.row_lemmas_emitted += 1;
            }
            for (self.const_arrays.items) |ca| {
                if (sel.sort_id != ca.sort_id) continue;
                if (euf.find(ca.term) != sel_arr_rep) continue;

                const key = pairKey(ca.term, sel.term);
                if (self.const_emitted.contains(key)) continue;
                try self.const_emitted.put(self.allocator, key, {});
                errdefer _ = self.const_emitted.remove(key);
                try out.append(self.allocator, .{ .const_read = .{
                    .arr_term = ca.term,
                    .select_arr = sel.arr,
                    .select_term = sel.term,
                    .default_val = ca.default_val,
                } });
                self.row_lemmas_emitted += 1;
            }
            for (self.map_arrays.items) |mp| {
                if (sel.sort_id != mp.res_sort) continue;
                if (euf.find(mp.term) != sel_arr_rep) continue;

                const key = pairKey(mp.term, sel.term);
                if (self.map_emitted.contains(key)) continue;
                try self.map_emitted.put(self.allocator, key, {});
                errdefer _ = self.map_emitted.remove(key);
                try out.append(self.allocator, .{ .map_read = .{
                    .map_rec = mp,
                    .select_rec = sel,
                } });
                self.map_lemmas_emitted += 1;
            }
        }

        for (euf.diseqs.items) |dq| {
            const sa = self.term_sort.get(dq.lhs) orelse continue;
            const sb = self.term_sort.get(dq.rhs) orelse continue;
            if (sa != sb) continue;

            const key = unorderedPairKey(dq.lhs, dq.rhs);
            if (self.ext_emitted.contains(key)) continue;
            try self.ext_emitted.put(self.allocator, key, {});
            errdefer _ = self.ext_emitted.remove(key);
            try out.append(self.allocator, .{ .extensionality = .{
                .sort_id = sa,
                .lhs = dq.lhs,
                .rhs = dq.rhs,
            } });
            self.ext_lemmas_emitted += 1;
        }
    }
};
