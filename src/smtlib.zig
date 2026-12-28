const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const euf_mod = @import("euf.zig");
const lia_mod = @import("lia.zig");
const bv_mod = @import("bv.zig");
const smt_mod = @import("smt.zig");
const expr = @import("expr.zig");
const quant_mod = @import("quant.zig");
const arrays_mod = @import("arrays.zig");
const omt_mod = @import("omt.zig");
const dt_mod = @import("datatypes.zig");
const str_mod = @import("strings.zig");

pub const SmtLibError = smt_mod.Error || error{
    ParseError,
    UnknownSymbol,
    TypeMismatch,
    UnsupportedCommand,
    UnsupportedTerm,
    ArityMismatch,
    NonLinearInt,
};

pub const Sort = union(enum) {
    bool_,
    int,
    bv: u8,
    uninterpreted: u32,
    array: arrays_mod.ArraySortId,
    datatype: dt_mod.DatatypeId,
    string,
    reglan,

    pub fn eql(a: Sort, b: Sort) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .bool_, .int, .string, .reglan => true,
            .bv => |w| w == b.bv,
            .uninterpreted => |id| id == b.uninterpreted,
            .array => |id| id == b.array,
            .datatype => |id| id == b.datatype,
        };
    }
};

const LinearInt = struct {
    terms: std.ArrayList(lia_mod.Term) = .empty,
    constant: i128 = 0,
    euf_term: ?euf_mod.TermId = null, // non-null if directly represented as a single EUF term

    fn deinit(self: *LinearInt, allocator: Allocator) void {
        self.terms.deinit(allocator);
    }

    fn clone(self: *const LinearInt, allocator: Allocator) Allocator.Error!LinearInt {
        var copy: LinearInt = .{ .constant = self.constant, .euf_term = self.euf_term };
        errdefer copy.deinit(allocator);
        try copy.terms.appendSlice(allocator, self.terms.items);
        return copy;
    }

    fn addScaled(self: *LinearInt, allocator: Allocator, other: *const LinearInt, scale: i128) SmtLibError!void {
        const c_scaled = expr.checkedMul(other.constant, scale) orelse return error.Overflow;
        self.constant = expr.checkedAdd(self.constant, c_scaled) orelse return error.Overflow;
        for (other.terms.items) |t| {
            const sc = expr.checkedMul(t.coeff, scale) orelse return error.Overflow;
            if (sc == 0) continue;
            var found = false;
            for (self.terms.items) |*dst| {
                if (dst.var_id == t.var_id) {
                    dst.coeff = expr.checkedAdd(dst.coeff, sc) orelse return error.Overflow;
                    found = true;
                    break;
                }
            }
            if (!found) {
                try self.terms.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
            }
        }
        self.euf_term = null;
    }

    fn isConst(self: *const LinearInt) ?i128 {
        for (self.terms.items) |t| if (t.coeff != 0) return null;
        return self.constant;
    }
};

const EvalVal = union(enum) {
    bool_: sat.Lit,
    int: LinearInt,
    bv: bv_mod.BvVal,
    uf: struct { sort_id: u32, term: euf_mod.TermId },
    array: struct { sort_id: arrays_mod.ArraySortId, term: euf_mod.TermId },
    datatype: struct { sort_id: dt_mod.DatatypeId, term: euf_mod.TermId },
    string: euf_mod.TermId,
    reglan: str_mod.RegexId,

    fn deinit(self: *EvalVal, allocator: Allocator) void {
        if (self.* == .int) self.int.deinit(allocator);
    }

    fn clone(self: *const EvalVal, allocator: Allocator) Allocator.Error!EvalVal {
        return switch (self.*) {
            .bool_ => |l| .{ .bool_ = l },
            .int => |*li| .{ .int = try li.clone(allocator) },
            .bv => |b| .{ .bv = b },
            .uf => |u| .{ .uf = u },
            .array => |a| .{ .array = a },
            .datatype => |d| .{ .datatype = d },
            .string => |s| .{ .string = s },
            .reglan => |r| .{ .reglan = r },
        };
    }

    fn sortOf(self: *const EvalVal) Sort {
        return switch (self.*) {
            .bool_ => .bool_,
            .int => .int,
            .bv => |b| .{ .bv = b.width },
            .uf => |u| .{ .uninterpreted = u.sort_id },
            .array => |a| .{ .array = a.sort_id },
            .datatype => |d| .{ .datatype = d.sort_id },
            .string => .string,
            .reglan => .reglan,
        };
    }
};

const DtRole = union(enum) {
    none,
    ctor: struct { dt_id: dt_mod.DatatypeId, ctor_idx: u32 },
    selector: struct { dt_id: dt_mod.DatatypeId, ctor_idx: u32, field_idx: u32 },
    tester: struct { dt_id: dt_mod.DatatypeId, ctor_idx: u32 },
};

const FunDecl = struct {
    name: []u8,
    arg_sorts: []Sort,
    ret_sort: Sort,
    func_id: u32,
    dt_role: DtRole = .none,
    // For 0-arity constants:
    const_bool: ?sat.Lit = null,
    const_int_var: ?u32 = null,
    const_euf_term: ?euf_mod.TermId = null,
    const_bv: ?bv_mod.BvVal = null,
};

const SExpr = union(enum) {
    atom: []const u8,
    str_lit: []u8,
    list: []SExpr,

    fn deinit(self: *const SExpr, allocator: Allocator) void {
        switch (self.*) {
            .atom => {},
            .str_lit => |s| allocator.free(s),
            .list => |items| {
                for (items) |*item| item.deinit(allocator);
                allocator.free(items);
            },
        }
    }
};

const Parser = struct {
    src: []const u8,
    pos: usize = 0,

    fn skipWs(self: *Parser) void {
        while (self.pos < self.src.len) {
            const c = self.src[self.pos];
            if (c == ';') {
                while (self.pos < self.src.len and self.src[self.pos] != '\n') self.pos += 1;
            } else if (c == ' ' or c == '\t' or c == '\r' or c == '\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parseNext(self: *Parser, allocator: Allocator) (Allocator.Error || error{ParseError})!?SExpr {
        self.skipWs();
        if (self.pos >= self.src.len) return null;
        return try self.parseOne(allocator);
    }

    fn parseOne(self: *Parser, allocator: Allocator) (Allocator.Error || error{ParseError})!SExpr {
        self.skipWs();
        if (self.pos >= self.src.len) return error.ParseError;
        const c = self.src[self.pos];
        if (c == '(') {
            self.pos += 1;
            var items: std.ArrayList(SExpr) = .empty;
            errdefer {
                for (items.items) |*it| it.deinit(allocator);
                items.deinit(allocator);
            }
            while (true) {
                self.skipWs();
                if (self.pos >= self.src.len) return error.ParseError;
                if (self.src[self.pos] == ')') {
                    self.pos += 1;
                    break;
                }
                const elem = try self.parseOne(allocator);
                errdefer elem.deinit(allocator);
                try items.append(allocator, elem);
            }
            return .{ .list = try items.toOwnedSlice(allocator) };
        }
        if (c == ')') return error.ParseError;

        if (c == '|') {
            self.pos += 1;
            const start = self.pos;
            while (self.pos < self.src.len and self.src[self.pos] != '|') self.pos += 1;
            if (self.pos >= self.src.len) return error.ParseError;
            const tok = self.src[start..self.pos];
            self.pos += 1;
            return .{ .atom = tok };
        }

        if (c == '"') {
            self.pos += 1;
            var buf: std.ArrayList(u8) = .empty;
            errdefer buf.deinit(allocator);
            while (self.pos < self.src.len) {
                const ch = self.src[self.pos];
                if (ch == '"') {
                    self.pos += 1;
                    // SMT-LIB 2.6 `""` inside a string literal escapes a single `"`!
                    if (self.pos < self.src.len and self.src[self.pos] == '"') {
                        try buf.append(allocator, '"');
                        self.pos += 1;
                        continue;
                    }
                    return .{ .str_lit = try buf.toOwnedSlice(allocator) };
                }
                if (ch == '\\' and self.pos + 3 < self.src.len and self.src[self.pos + 1] == 'u') {
                    if (self.src[self.pos + 2] == '{') {
                        var end_brace = self.pos + 3;
                        while (end_brace < self.src.len and self.src[end_brace] != '}') end_brace += 1;
                        if (end_brace < self.src.len) {
                            const code = std.fmt.parseInt(u32, self.src[self.pos + 3 .. end_brace], 16) catch return error.ParseError;
                            try buf.append(allocator, @truncate(code));
                            self.pos = end_brace + 1;
                            continue;
                        }
                    }
                }
                try buf.append(allocator, ch);
                self.pos += 1;
            }
            return error.ParseError;
        }

        const start = self.pos;
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == '(' or ch == ')' or ch == ';' or ch == ' ' or ch == '\t' or ch == '\r' or ch == '\n') break;
            self.pos += 1;
        }
        return .{ .atom = self.src[start..self.pos] };
    }
};

/// Minimal Zero-Dependency SMT-LIB2 Parser & Runner supporting
/// `QF_UF`, `QF_LIA`, `QF_BV`, and `QF_UFLIA`.
pub const SmtLibRunner = struct {
    allocator: Allocator,
    smt: smt_mod.SmtSolver,
    sorts: std.StringHashMapUnmanaged(u32) = .empty,
    sort_names: std.ArrayList([]u8) = .empty,
    dt_sorts: std.StringHashMapUnmanaged(dt_mod.DatatypeId) = .empty,
    dt_names: std.ArrayList([]u8) = .empty,
    funs: std.StringHashMapUnmanaged(usize) = .empty,
    fun_list: std.ArrayList(FunDecl) = .empty,
    let_env: std.ArrayList(struct { name: []const u8, val: EvalVal }) = .empty,
    last_result: ?smt_mod.SolveResult = null,
    true_lit: sat.Lit = 0,
    bool_true_euf: euf_mod.TermId = 0,
    int_const_euf: std.AutoHashMapUnmanaged(i128, euf_mod.TermId) = .empty,
    // OMT / MaxSMT state (`minimize`, `maximize`, `assert-soft`, `get-objectives`)
    soft_clauses: std.ArrayList(omt_mod.SoftClause) = .empty,
    objectives: std.ArrayList(omt_mod.LinearObjective) = .empty,
    last_obj_outcomes: std.ArrayList(omt_mod.ObjectiveOutcome) = .empty,
    last_maxsmt_cost: ?u64 = null,

    pub fn init(allocator: Allocator) Allocator.Error!SmtLibRunner {
        return initInternal(allocator, false);
    }

    pub fn initWithProofLog(allocator: Allocator) Allocator.Error!SmtLibRunner {
        return initInternal(allocator, true);
    }

    fn initInternal(allocator: Allocator, log_proof: bool) Allocator.Error!SmtLibRunner {
        var r: SmtLibRunner = .{
            .allocator = allocator,
            .smt = if (log_proof) try smt_mod.SmtSolver.initWithProofLog(allocator) else try smt_mod.SmtSolver.init(allocator),
        };
        errdefer r.deinit();
        r.true_lit = try r.smt.newBoolVar();
        r.smt.assertLit(r.true_lit) catch return error.OutOfMemory;
        const true_sym = r.smt.newFuncSymbol();
        r.bool_true_euf = try r.smt.mkEufConst(true_sym);
        return r;
    }

    pub fn deinit(self: *SmtLibRunner) void {
        for (self.let_env.items) |*e| e.val.deinit(self.allocator);
        self.let_env.deinit(self.allocator);
        self.funs.deinit(self.allocator);
        for (self.fun_list.items) |f| {
            self.allocator.free(f.name);
            self.allocator.free(f.arg_sorts);
        }
        self.fun_list.deinit(self.allocator);
        self.dt_sorts.deinit(self.allocator);
        for (self.dt_names.items) |dn| self.allocator.free(dn);
        self.dt_names.deinit(self.allocator);
        self.sorts.deinit(self.allocator);
        for (self.sort_names.items) |sn| self.allocator.free(sn);
        self.sort_names.deinit(self.allocator);
        self.soft_clauses.deinit(self.allocator);
        for (self.objectives.items) |obj| self.allocator.free(obj.terms);
        self.objectives.deinit(self.allocator);
        self.last_obj_outcomes.deinit(self.allocator);
        self.int_const_euf.deinit(self.allocator);
        self.smt.deinit();
    }

    pub fn lastResult(self: *const SmtLibRunner) ?smt_mod.SolveResult {
        return self.last_result;
    }

    pub fn runToString(allocator: Allocator, script: []const u8) SmtLibError![]u8 {
        var runner = try SmtLibRunner.init(allocator);
        defer runner.deinit();
        return runner.execToString(script);
    }

    pub fn execToString(self: *SmtLibRunner, script: []const u8) SmtLibError![]u8 {
        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(self.allocator);
        var buf_writer = ListWriter{ .allocator = self.allocator, .list = &out };
        try self.run(script, &buf_writer);
        return out.toOwnedSlice(self.allocator);
    }

    const ListWriter = struct {
        allocator: Allocator,
        list: *std.ArrayList(u8),

        pub fn print(self: *ListWriter, comptime fmt: []const u8, args: anytype) Allocator.Error!void {
            var tmp: [256]u8 = undefined;
            const s = std.fmt.bufPrint(&tmp, fmt, args) catch {
                const dyn = try std.fmt.allocPrint(self.allocator, fmt, args);
                defer self.allocator.free(dyn);
                try self.list.appendSlice(self.allocator, dyn);
                return;
            };
            try self.list.appendSlice(self.allocator, s);
        }

        pub fn writeAll(self: *ListWriter, bytes: []const u8) Allocator.Error!void {
            try self.list.appendSlice(self.allocator, bytes);
        }
    };

    pub fn run(self: *SmtLibRunner, script: []const u8, writer: anytype) SmtLibError!void {
        var parser: Parser = .{ .src = script };
        while (try parser.parseNext(self.allocator)) |cmd_val| {
            var cmd = cmd_val;
            defer cmd.deinit(self.allocator);
            if (cmd != .list or cmd.list.len == 0 or cmd.list[0] != .atom) return error.ParseError;
            const op = cmd.list[0].atom;

            if (std.mem.eql(u8, op, "set-logic") or
                std.mem.eql(u8, op, "set-option") or
                std.mem.eql(u8, op, "set-info"))
            {
                continue;
            } else if (std.mem.eql(u8, op, "exit")) {
                break;
            } else if (std.mem.eql(u8, op, "declare-sort")) {
                if (cmd.list.len < 2 or cmd.list[1] != .atom) return error.ParseError;
                _ = try self.declareSort(cmd.list[1].atom);
            } else if (std.mem.eql(u8, op, "declare-datatype")) {
                try self.handleDeclareDatatype(cmd.list[1..]);
            } else if (std.mem.eql(u8, op, "declare-datatypes")) {
                try self.handleDeclareDatatypes(cmd.list[1..]);
            } else if (std.mem.eql(u8, op, "declare-const")) {
                if (cmd.list.len != 3 or cmd.list[1] != .atom) return error.ParseError;
                const s = try self.parseSort(cmd.list[2]);
                try self.declareFun(cmd.list[1].atom, &.{}, s);
            } else if (std.mem.eql(u8, op, "declare-fun")) {
                if (cmd.list.len != 4 or cmd.list[1] != .atom or cmd.list[2] != .list) return error.ParseError;
                const args_sexpr = cmd.list[2].list;
                const arg_sorts = try self.allocator.alloc(Sort, args_sexpr.len);
                defer self.allocator.free(arg_sorts);
                for (args_sexpr, 0..) |as, idx| arg_sorts[idx] = try self.parseSort(as);
                const ret_sort = try self.parseSort(cmd.list[3]);
                try self.declareFun(cmd.list[1].atom, arg_sorts, ret_sort);
            } else if (std.mem.eql(u8, op, "assert")) {
                if (cmd.list.len != 2) return error.ParseError;
                var v = try self.evalTerm(cmd.list[1]);
                defer v.deinit(self.allocator);
                if (v != .bool_) return error.TypeMismatch;
                try self.smt.assertLit(v.bool_);
            } else if (std.mem.eql(u8, op, "push")) {
                var n: usize = 1;
                if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                    n = std.fmt.parseInt(usize, cmd.list[1].atom, 10) catch return error.ParseError;
                }
                for (0..n) |_| try self.smt.push();
            } else if (std.mem.eql(u8, op, "pop")) {
                var n: usize = 1;
                if (cmd.list.len == 2 and cmd.list[1] == .atom) {
                    n = std.fmt.parseInt(usize, cmd.list[1].atom, 10) catch return error.ParseError;
                }
                for (0..n) |_| try self.smt.pop();
            } else if (std.mem.eql(u8, op, "assert-soft")) {
                if (cmd.list.len < 2) return error.ParseError;
                const lit = try self.evalBool(cmd.list[1]);
                var weight: u64 = 1;
                var k: usize = 2;
                while (k + 1 < cmd.list.len) : (k += 2) {
                    if (cmd.list[k] == .atom and std.mem.eql(u8, cmd.list[k].atom, ":weight") and cmd.list[k + 1] == .atom) {
                        weight = std.fmt.parseInt(u64, cmd.list[k + 1].atom, 10) catch return error.ParseError;
                    }
                }
                if (weight > 0) try self.soft_clauses.append(self.allocator, .{ .lit = lit, .weight = weight });
            } else if (std.mem.eql(u8, op, "minimize") or std.mem.eql(u8, op, "maximize")) {
                if (cmd.list.len != 2) return error.ParseError;
                var li = try self.evalInt(cmd.list[1]);
                defer li.deinit(self.allocator);
                const dir: omt_mod.ObjDirection = if (std.mem.eql(u8, op, "minimize")) .minimize else .maximize;
                const copy = try self.allocator.dupe(lia_mod.Term, li.terms.items);
                errdefer self.allocator.free(copy);
                try self.objectives.append(self.allocator, .{ .direction = dir, .terms = copy, .constant = li.constant });
            } else if (std.mem.eql(u8, op, "check-sat")) {
                const res = try self.runCheckSatOrOptimize();
                self.last_result = res;
                switch (res) {
                    .sat => try writer.writeAll("sat\n"),
                    .unsat => try writer.writeAll("unsat\n"),
                    .unknown => try writer.writeAll("unknown\n"),
                }
            } else if (std.mem.eql(u8, op, "get-objectives")) {
                try self.writeObjectives(writer);
            } else if (std.mem.eql(u8, op, "get-model")) {
                try self.writeModel(writer);
            } else {
                return error.UnsupportedCommand;
            }
        }
    }

    fn reserveDtName(self: *SmtLibRunner, name: []const u8) SmtLibError!dt_mod.DatatypeId {
        if (self.dt_sorts.get(name)) |existing| return existing;
        const dt_id = try self.smt.reserveDatatype();
        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);
        try self.dt_names.append(self.allocator, copy);
        errdefer _ = self.dt_names.pop();
        try self.dt_sorts.put(self.allocator, copy, dt_id);
        return dt_id;
    }

    /// Handles `(declare-datatype Name ((Cons1 (sel1 S1) ...) (Cons2) ...))`.
    fn handleDeclareDatatype(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        if (args.len != 2 or args[0] != .atom or args[1] != .list) return error.ParseError;
        const dt_id = try self.reserveDtName(args[0].atom);
        try self.populateDatatypeSExpr(dt_id, args[1].list);
    }

    /// Handles SMT-LIB 2.6 `(declare-datatypes ((Name1 0) (Name2 0)) ( ((Cons1...)) ((Cons2...)) ))`
    /// AND Z3 SMT-LIB 2.5 `(declare-datatypes () ((Name1 (Cons1 ...)) ...))`!
    fn handleDeclareDatatypes(self: *SmtLibRunner, args: []const SExpr) SmtLibError!void {
        if (args.len != 2 or args[0] != .list or args[1] != .list) return error.ParseError;

        // Z3 2.5 syntax: `(declare-datatypes () ((List (Nil) (Cons (head Int) (tail List)))))`
        if (args[0].list.len == 0 and args[1].list.len > 0 and args[1].list[0] == .list and
            args[1].list[0].list.len >= 2 and args[1].list[0].list[0] == .atom)
        {
            var ids = try self.allocator.alloc(dt_mod.DatatypeId, args[1].list.len);
            defer self.allocator.free(ids);
            for (args[1].list, 0..) |entry, idx| {
                if (entry != .list or entry.list.len < 2 or entry.list[0] != .atom) return error.ParseError;
                ids[idx] = try self.reserveDtName(entry.list[0].atom);
            }
            for (args[1].list, 0..) |entry, idx| {
                try self.populateDatatypeSExpr(ids[idx], entry.list[1..]);
            }
            return;
        }

        // Standard SMT-LIB 2.6 syntax: `((Name1 0) ...) ( ((Ctor1 ...)) ... )`
        if (args[0].list.len != args[1].list.len) return error.ParseError;
        var ids = try self.allocator.alloc(dt_mod.DatatypeId, args[0].list.len);
        defer self.allocator.free(ids);
        for (args[0].list, 0..) |sort_decl, idx| {
            const dname = switch (sort_decl) {
                .atom => |a| a,
                .list => |l| if (l.len >= 1 and l[0] == .atom) l[0].atom else return error.ParseError,
                .str_lit => return error.ParseError,
            };
            ids[idx] = try self.reserveDtName(dname);
        }
        for (args[1].list, 0..) |body_sexpr, idx| {
            if (body_sexpr != .list) return error.ParseError;
            try self.populateDatatypeSExpr(ids[idx], body_sexpr.list);
        }
    }

    fn populateDatatypeSExpr(self: *SmtLibRunner, dt_id: dt_mod.DatatypeId, ctor_list_in: []const SExpr) SmtLibError!void {
        // Unwrap optional `(par (...) ((C1 ...) ...))` wrapper if 0-param.
        var ctor_list = ctor_list_in;
        if (ctor_list.len == 3 and ctor_list[0] == .atom and std.mem.eql(u8, ctor_list[0].atom, "par") and ctor_list[2] == .list) {
            ctor_list = ctor_list[2].list;
        }
        if (ctor_list.len == 0) return error.ParseError;

        const ParsedSel = struct { name: []const u8, sort: Sort, spec: dt_mod.FieldSpec };
        const ParsedCtor = struct { name: []const u8, func_id: u32, sels: []ParsedSel, raw_specs: []dt_mod.FieldSpec };

        var parsed = try self.allocator.alloc(ParsedCtor, ctor_list.len);
        var p_built: usize = 0;
        defer {
            for (parsed[0..p_built]) |pc| {
                self.allocator.free(pc.sels);
                self.allocator.free(pc.raw_specs);
            }
            self.allocator.free(parsed);
        }

        var ctor_specs = try self.allocator.alloc(dt_mod.CtorSpec, ctor_list.len);
        defer self.allocator.free(ctor_specs);

        for (ctor_list, 0..) |c_sexpr, cidx| {
            const cname: []const u8, const sel_sexprs: []const SExpr = switch (c_sexpr) {
                .atom => |a| .{ a, &.{} },
                .list => |l| blk: {
                    if (l.len == 0 or l[0] != .atom) return error.ParseError;
                    break :blk .{ l[0].atom, l[1..] };
                },
                .str_lit => return error.ParseError,
            };
            const sels = try self.allocator.alloc(ParsedSel, sel_sexprs.len);
            errdefer self.allocator.free(sels);
            const raw_specs = try self.allocator.alloc(dt_mod.FieldSpec, sel_sexprs.len);
            errdefer self.allocator.free(raw_specs);

            for (sel_sexprs, 0..) |ss, sidx| {
                if (ss != .list or ss.list.len != 2 or ss.list[0] != .atom) return error.ParseError;
                const sname = ss.list[0].atom;
                const fsort = try self.parseSort(ss.list[1]);
                const sel_fid = self.smt.newFuncSymbol();
                const fspec = sortToDtFieldSpec(sel_fid, fsort);
                sels[sidx] = .{ .name = sname, .sort = fsort, .spec = fspec };
                raw_specs[sidx] = fspec;
            }

            const cfid = self.smt.newFuncSymbol();
            parsed[cidx] = .{ .name = cname, .func_id = cfid, .sels = sels, .raw_specs = raw_specs };
            ctor_specs[cidx] = .{ .func_id = cfid, .fields = raw_specs };
            p_built = cidx + 1;
        }

        try self.smt.finalizeDatatype(dt_id, ctor_specs);
        const dt_info = self.smt.datatypes.datatypeInfo(dt_id);

        // Register constructors, selectors, and `is-<Ctor>` testers in `self.funs`!
        for (parsed, 0..) |pc, cidx| {
            const c_u32: u32 = @intCast(cidx);
            const arg_sorts = try self.allocator.alloc(Sort, pc.sels.len);
            defer self.allocator.free(arg_sorts);
            for (pc.sels, 0..) |ps, i| arg_sorts[i] = ps.sort;

            try self.registerSpecialFun(
                pc.name,
                arg_sorts,
                .{ .datatype = dt_id },
                pc.func_id,
                .{ .ctor = .{ .dt_id = dt_id, .ctor_idx = c_u32 } },
                dt_info.ctors[cidx].nullary_term,
            );

            // Tester `is-<CtorName>`
            const tester_name = try std.fmt.allocPrint(self.allocator, "is-{s}", .{pc.name});
            defer self.allocator.free(tester_name);
            try self.registerSpecialFun(
                tester_name,
                &.{.{ .datatype = dt_id }},
                .bool_,
                self.smt.newFuncSymbol(),
                .{ .tester = .{ .dt_id = dt_id, .ctor_idx = c_u32 } },
                null,
            );

            // Selectors
            for (pc.sels, 0..) |ps, fidx| {
                try self.registerSpecialFun(
                    ps.name,
                    &.{.{ .datatype = dt_id }},
                    ps.sort,
                    ps.spec.selector_func_id,
                    .{ .selector = .{ .dt_id = dt_id, .ctor_idx = c_u32, .field_idx = @intCast(fidx) } },
                    null,
                );
            }
        }
    }

    fn registerSpecialFun(
        self: *SmtLibRunner,
        name: []const u8,
        arg_sorts: []const Sort,
        ret_sort: Sort,
        func_id: u32,
        role: DtRole,
        const_euf_term: ?euf_mod.TermId,
    ) Allocator.Error!void {
        if (self.funs.contains(name)) return;
        const name_copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(name_copy);
        const args_copy = try self.allocator.dupe(Sort, arg_sorts);
        errdefer self.allocator.free(args_copy);
        const idx = self.fun_list.items.len;
        try self.fun_list.append(self.allocator, .{
            .name = name_copy,
            .arg_sorts = args_copy,
            .ret_sort = ret_sort,
            .func_id = func_id,
            .dt_role = role,
            .const_euf_term = const_euf_term,
        });
        errdefer _ = self.fun_list.pop();
        try self.funs.put(self.allocator, name_copy, idx);
    }

    fn sortToDtFieldSpec(sel_fid: u32, s: Sort) dt_mod.FieldSpec {
        return switch (s) {
            .uninterpreted => |sid| .{ .selector_func_id = sel_fid, .kind = .uf, .param = sid },
            .int => .{ .selector_func_id = sel_fid, .kind = .int, .param = 0 },
            .bv => |w| .{ .selector_func_id = sel_fid, .kind = .bv, .param = w },
            .bool_ => .{ .selector_func_id = sel_fid, .kind = .bool_, .param = 0 },
            .array => |asid| .{ .selector_func_id = sel_fid, .kind = .array, .param = asid },
            .datatype => |dtid| .{ .selector_func_id = sel_fid, .kind = .datatype, .param = dtid },
            .string, .reglan => .{ .selector_func_id = sel_fid, .kind = .uf, .param = std.math.maxInt(u32) },
        };
    }

    fn valToDtFieldTerm(self: *SmtLibRunner, v: *const EvalVal) SmtLibError!euf_mod.TermId {
        return switch (v.*) {
            .uf => |u| u.term,
            .array => |a| a.term,
            .datatype => |d| d.term,
            .string => |st| st,
            .reglan => return error.UnsupportedTerm,
            .int => |*li| try self.intToEufTerm(li),
            .bv => |bv_val| blk: {
                const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                try self.smt.registerSharedBvTerm(et, bv_val);
                break :blk et;
            },
            .bool_ => |lit| blk: {
                const bc = try self.smt.ensureDtBoolConsts();
                const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                const eq_t = try self.smt.mkEufEq(et, bc.t);
                const eq_f = try self.smt.mkEufEq(et, bc.f);
                try self.smt.assertClause(&.{ sat.neg(lit), eq_t });
                try self.smt.assertClause(&.{ lit, eq_f });
                break :blk et;
            },
        };
    }

    fn dtFieldTermToVal(self: *SmtLibRunner, term: euf_mod.TermId, ret_sort: Sort) SmtLibError!EvalVal {
        return switch (ret_sort) {
            .uninterpreted => |sid| .{ .uf = .{ .sort_id = sid, .term = term } },
            .datatype => |dt_id| blk: {
                try self.smt.registerDatatypeTerm(term, dt_id);
                break :blk .{ .datatype = .{ .sort_id = dt_id, .term = term } };
            },
            .array => |asid| blk: {
                try self.smt.registerArrayTerm(term, asid);
                break :blk .{ .array = .{ .sort_id = asid, .term = term } };
            },
            .bool_ => blk: {
                if (self.smt.dt_bool_true_term) |bt| {
                    break :blk .{ .bool_ = try self.smt.mkEufEq(term, bt) };
                }
                break :blk .{ .bool_ = try self.smt.mkEufEq(term, self.bool_true_euf) };
            },
            .int => blk: {
                const lv = self.smt.euf_to_lia_var.get(term) orelse blk2: {
                    const fresh = try self.smt.newIntVar();
                    try self.smt.registerSharedIntTerm(term, fresh);
                    break :blk2 fresh;
                };
                var li: LinearInt = .{ .euf_term = term };
                errdefer li.deinit(self.allocator);
                try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                break :blk .{ .int = li };
            },
            .bv => |w| blk: {
                if (self.smt.getSharedBvVal(term)) |existing| break :blk .{ .bv = existing };
                const fresh = try self.smt.bv.bvFresh(w);
                try self.smt.registerSharedBvTerm(term, fresh);
                break :blk .{ .bv = fresh };
            },
            .string => blk: {
                _ = try self.smt.registerStringTerm(term);
                break :blk .{ .string = term };
            },
            .reglan => error.UnsupportedTerm,
        };
    }

    fn declareSort(self: *SmtLibRunner, name: []const u8) Allocator.Error!u32 {
        if (self.sorts.get(name)) |id| return id;
        const id: u32 = @intCast(self.sort_names.items.len);
        const copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(copy);
        try self.sort_names.append(self.allocator, copy);
        errdefer _ = self.sort_names.pop();
        try self.sorts.put(self.allocator, copy, id);
        return id;
    }

    fn parseSort(self: *SmtLibRunner, s: SExpr) SmtLibError!Sort {
        switch (s) {
            .str_lit => return error.ParseError,
            .atom => |a| {
                if (std.mem.eql(u8, a, "Bool")) return .bool_;
                if (std.mem.eql(u8, a, "Int")) return .int;
                if (std.mem.eql(u8, a, "String")) return .string;
                if (std.mem.eql(u8, a, "RegLan")) return .reglan;
                if (self.dt_sorts.get(a)) |dt_id| return .{ .datatype = dt_id };
                const sid = self.sorts.get(a) orelse try self.declareSort(a);
                return .{ .uninterpreted = sid };
            },
            .list => |items| {
                if (items.len == 3 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "_") and
                    items[1] == .atom and std.mem.eql(u8, items[1].atom, "BitVec") and items[2] == .atom)
                {
                    const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                    if (w == 0 or w > 64) return error.InvalidWidth;
                    return .{ .bv = w };
                }
                if (items.len == 3 and items[0] == .atom and std.mem.eql(u8, items[0].atom, "Array")) {
                    const idx_s = try self.parseSort(items[1]);
                    const elem_s = try self.parseSort(items[2]);
                    const spec = try sortPairToArraySpec(idx_s, elem_s);
                    const asid = try self.smt.internArraySort(spec);
                    return .{ .array = asid };
                }
                return error.ParseError;
            },
        }
    }

    fn declareFun(self: *SmtLibRunner, name: []const u8, arg_sorts: []const Sort, ret_sort: Sort) SmtLibError!void {
        if (self.funs.contains(name)) return;
        const name_copy = try self.allocator.dupe(u8, name);
        errdefer self.allocator.free(name_copy);
        const args_copy = try self.allocator.dupe(Sort, arg_sorts);
        errdefer self.allocator.free(args_copy);

        const fid = self.smt.newFuncSymbol();
        var decl: FunDecl = .{
            .name = name_copy,
            .arg_sorts = args_copy,
            .ret_sort = ret_sort,
            .func_id = fid,
        };

        if (arg_sorts.len == 0) {
            switch (ret_sort) {
                .bool_ => decl.const_bool = try self.smt.newBoolVar(),
                .int => {
                    const lv = try self.smt.newIntVar();
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.registerSharedIntTerm(et, lv);
                    decl.const_int_var = lv;
                    decl.const_euf_term = et;
                },
                .bv => |w| decl.const_bv = try self.smt.bv.bvVar(name_copy, w),
                .uninterpreted => decl.const_euf_term = try self.smt.mkEufConst(fid),
                .array => |asid| {
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.registerArrayTerm(et, asid);
                    decl.const_euf_term = et;
                },
                .datatype => |dt_id| {
                    const et = try self.smt.mkEufConst(fid);
                    try self.smt.registerDatatypeTerm(et, dt_id);
                    decl.const_euf_term = et;
                },
                .string => {
                    const et = try self.smt.mkEufConst(fid);
                    _ = try self.smt.registerStringTerm(et);
                    decl.const_euf_term = et;
                },
                .reglan => return error.UnsupportedCommand,
            }
        }

        const idx = self.fun_list.items.len;
        try self.fun_list.append(self.allocator, decl);
        errdefer _ = self.fun_list.pop();
        try self.funs.put(self.allocator, name_copy, idx);
    }

    fn intToEufTerm(self: *SmtLibRunner, li: *const LinearInt) SmtLibError!euf_mod.TermId {
        if (li.euf_term) |et| return et;
        if (li.isConst()) |c| {
            if (self.int_const_euf.get(c)) |et| return et;
            const sym = self.smt.newFuncSymbol();
            const et = try self.smt.mkEufConst(sym);
            const lv = try self.smt.newIntVar();
            try self.smt.registerSharedIntTerm(et, lv);
            // Fix proxy `lv == c` permanently.
            const eq_lit = try self.smt.mkLiaEq(&.{.{ .var_id = lv, .coeff = 1 }}, c);
            try self.smt.assertLit(eq_lit);
            try self.int_const_euf.put(self.allocator, c, et);
            return et;
        }
        // Purify general affine expression `E` into a fresh shared Int proxy variable `p == E`.
        const sym = self.smt.newFuncSymbol();
        const et = try self.smt.mkEufConst(sym);
        const lv = try self.smt.newIntVar();
        try self.smt.registerSharedIntTerm(et, lv);

        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
        for (li.terms.items) |t| {
            const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
            try eq_terms.append(self.allocator, .{ .var_id = t.var_id, .coeff = nc });
        }
        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, li.constant);
        try self.smt.assertLit(eq_lit);
        return et;
    }

    fn evalTerm(self: *SmtLibRunner, s: SExpr) SmtLibError!EvalVal {
        switch (s) {
            .str_lit => |bytes| return .{ .string = try self.smt.mkStrLiteral(bytes) },
            .atom => |a| {
                if (std.mem.eql(u8, a, "true")) return .{ .bool_ = self.true_lit };
                if (std.mem.eql(u8, a, "false")) return .{ .bool_ = sat.neg(self.true_lit) };
                if (std.mem.eql(u8, a, "re.none")) return .{ .reglan = self.smt.strings.re.reNone() };
                if (std.mem.eql(u8, a, "re.all")) return .{ .reglan = self.smt.strings.re.reAll() };
                if (std.mem.eql(u8, a, "re.allchar")) return .{ .reglan = self.smt.strings.re.reAllChar() };

                // Check let-bindings (innermost first).
                var idx: usize = self.let_env.items.len;
                while (idx > 0) {
                    idx -= 1;
                    if (std.mem.eql(u8, self.let_env.items[idx].name, a)) {
                        return try self.let_env.items[idx].val.clone(self.allocator);
                    }
                }

                // Hex `#x...` / Binary `#b...` bit-vector literals.
                if (a.len >= 3 and a[0] == '#' and (a[1] == 'x' or a[1] == 'b')) {
                    const is_hex = a[1] == 'x';
                    const digits = a[2..];
                    const width_u16: u16 = @intCast(if (is_hex) digits.len * 4 else digits.len);
                    if (width_u16 == 0 or width_u16 > 64) return error.InvalidWidth;
                    const val = std.fmt.parseInt(u64, digits, if (is_hex) 16 else 2) catch return error.ParseError;
                    return .{ .bv = try bv_mod.BvBuilder.bvConst(@intCast(width_u16), val) };
                }

                // Integer numeral.
                if (a.len > 0 and a[0] >= '0' and a[0] <= '9') {
                    const num = std.fmt.parseInt(i128, a, 10) catch return error.ParseError;
                    return .{ .int = .{ .constant = num } };
                }

                // Declared 0-arity constant.
                const fidx = self.funs.get(a) orelse return error.UnknownSymbol;
                const decl = self.fun_list.items[fidx];
                if (decl.arg_sorts.len != 0) return error.ArityMismatch;
                return switch (decl.ret_sort) {
                    .bool_ => .{ .bool_ = decl.const_bool.? },
                    .int => blk: {
                        var li: LinearInt = .{ .euf_term = decl.const_euf_term };
                        errdefer li.deinit(self.allocator);
                        try li.terms.append(self.allocator, .{ .var_id = decl.const_int_var.?, .coeff = 1 });
                        break :blk .{ .int = li };
                    },
                    .bv => .{ .bv = decl.const_bv.? },
                    .uninterpreted => |sid| .{ .uf = .{ .sort_id = sid, .term = decl.const_euf_term.? } },
                    .array => |asid| .{ .array = .{ .sort_id = asid, .term = decl.const_euf_term.? } },
                    .datatype => |dt_id| .{ .datatype = .{ .sort_id = dt_id, .term = decl.const_euf_term.? } },
                    .string => .{ .string = decl.const_euf_term.? },
                    .reglan => error.UnsupportedTerm,
                };
            },
            .list => |items| {
                if (items.len == 0) return error.ParseError;

                // Indexed operators `(_ bv<val> <w>)` or `((_ extract hi lo) x)`.
                if (items[0] == .atom and std.mem.eql(u8, items[0].atom, "_")) {
                    if (items.len == 3 and items[1] == .atom and items[2] == .atom and
                        std.mem.startsWith(u8, items[1].atom, "bv"))
                    {
                        const val = std.fmt.parseInt(u64, items[1].atom[2..], 10) catch return error.ParseError;
                        const w = std.fmt.parseInt(u8, items[2].atom, 10) catch return error.ParseError;
                        return .{ .bv = try bv_mod.BvBuilder.bvConst(w, val) };
                    }
                    return error.UnsupportedTerm;
                }

                if (items[0] == .list) {
                    return self.evalIndexedOp(items[0].list, items[1..]);
                }

                const op = items[0].atom;
                const args = items[1..];

                // `forall` and `exists` quantifiers (E-matching + Skolemization)
                if (std.mem.eql(u8, op, "forall")) {
                    return self.evalForall(args);
                }
                if (std.mem.eql(u8, op, "exists")) {
                    return self.evalExists(args);
                }
                // Annotated term `(! term :named ... :pattern ...)` at ground level
                if (std.mem.eql(u8, op, "!")) {
                    if (args.len < 1) return error.ParseError;
                    return self.evalTerm(args[0]);
                }

                // Built-in Theory of Arrays (`select` and `store`) when not shadowed by user `declare-fun`.
                if (std.mem.eql(u8, op, "select") and !self.funs.contains("select")) {
                    return self.evalArraySelect(args);
                }
                if (std.mem.eql(u8, op, "store") and !self.funs.contains("store")) {
                    return self.evalArrayStore(args);
                }

                // `let` bindings
                if (std.mem.eql(u8, op, "let")) {
                    if (args.len != 2 or args[0] != .list) return error.ParseError;
                    const mark = self.let_env.items.len;
                    defer {
                        while (self.let_env.items.len > mark) {
                            var popped = self.let_env.pop().?;
                            popped.val.deinit(self.allocator);
                        }
                    }
                    // Evaluate all RHS in outer env first (SMT-LIB2 parallel let!).
                    var evaled: std.ArrayList(struct { name: []const u8, val: EvalVal }) = .empty;
                    defer {
                        for (evaled.items) |*e| e.val.deinit(self.allocator);
                        evaled.deinit(self.allocator);
                    }
                    for (args[0].list) |binding| {
                        if (binding != .list or binding.list.len != 2 or binding.list[0] != .atom) return error.ParseError;
                        var bv = try self.evalTerm(binding.list[1]);
                        errdefer bv.deinit(self.allocator);
                        try evaled.append(self.allocator, .{ .name = binding.list[0].atom, .val = bv });
                    }
                    while (evaled.items.len > 0) {
                        const b = evaled.orderedRemove(0);
                        try self.let_env.append(self.allocator, .{ .name = b.name, .val = b.val });
                    }
                    return self.evalTerm(args[1]);
                }

                // Boolean connectives
                if (std.mem.eql(u8, op, "not")) {
                    if (args.len != 1) return error.ArityMismatch;
                    var a = try self.evalTerm(args[0]);
                    defer a.deinit(self.allocator);
                    if (a != .bool_) return error.TypeMismatch;
                    return .{ .bool_ = sat.neg(a.bool_) };
                }
                if (std.mem.eql(u8, op, "and")) {
                    if (args.len == 0) return .{ .bool_ = self.true_lit };
                    var acc = try self.evalBool(args[0]);
                    for (args[1..]) |arg| acc = try self.smt.mkAnd(acc, try self.evalBool(arg));
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "or")) {
                    if (args.len == 0) return .{ .bool_ = sat.neg(self.true_lit) };
                    var acc = try self.evalBool(args[0]);
                    for (args[1..]) |arg| acc = try self.smt.mkOr(acc, try self.evalBool(arg));
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "=>")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.evalBool(args[args.len - 1]);
                    var i: usize = args.len - 1;
                    while (i > 0) {
                        i -= 1;
                        acc = try self.smt.mkOr(sat.neg(try self.evalBool(args[i])), acc);
                    }
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "xor")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.evalBool(args[0]);
                    for (args[1..]) |arg| acc = try self.smt.mkXor(acc, try self.evalBool(arg));
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "ite")) {
                    if (args.len != 3) return error.ArityMismatch;
                    const cond = try self.evalBool(args[0]);
                    var t = try self.evalTerm(args[1]);
                    defer t.deinit(self.allocator);
                    var e = try self.evalTerm(args[2]);
                    defer e.deinit(self.allocator);
                    if (!t.sortOf().eql(e.sortOf())) return error.TypeMismatch;
                    return switch (t) {
                        .bool_ => .{ .bool_ = try self.smt.mkBoolIte(cond, t.bool_, e.bool_) },
                        .bv => blk: {
                            // Bridge SAT literal cond into AIG? Better: create fresh BV var `res` constrained by SAT!
                            const res = try self.smt.bv.bvFresh(t.bv.width);
                            const eq_t = try self.smt.blastBvPred(try self.smt.bv.bvEq(res, t.bv));
                            const eq_e = try self.smt.blastBvPred(try self.smt.bv.bvEq(res, e.bv));
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .bv = res };
                        },
                        .int => blk: {
                            const lv = try self.smt.newIntVar();
                            var dt = try t.int.clone(self.allocator);
                            defer dt.deinit(self.allocator);
                            try dt.terms.append(self.allocator, .{ .var_id = lv, .coeff = -1 });
                            const eq_t = try self.smt.mkLiaEq(dt.terms.items, expr.checkedSub(0, dt.constant) orelse return error.Overflow);
                            var de = try e.int.clone(self.allocator);
                            defer de.deinit(self.allocator);
                            try de.terms.append(self.allocator, .{ .var_id = lv, .coeff = -1 });
                            const eq_e = try self.smt.mkLiaEq(de.terms.items, expr.checkedSub(0, de.constant) orelse return error.Overflow);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            var li: LinearInt = .{};
                            errdefer li.deinit(self.allocator);
                            try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                            break :blk .{ .int = li };
                        },
                        .uf => |tu| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            const eq_t = try self.smt.mkEufEq(res_t, tu.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.uf.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .uf = .{ .sort_id = tu.sort_id, .term = res_t } };
                        },
                        .array => |ta| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            try self.smt.registerArrayTerm(res_t, ta.sort_id);
                            const eq_t = try self.smt.mkEufEq(res_t, ta.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.array.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .array = .{ .sort_id = ta.sort_id, .term = res_t } };
                        },
                        .datatype => |td| blk: {
                            const sym = self.smt.newFuncSymbol();
                            const res_t = try self.smt.mkEufConst(sym);
                            try self.smt.registerDatatypeTerm(res_t, td.sort_id);
                            const eq_t = try self.smt.mkEufEq(res_t, td.term);
                            const eq_e = try self.smt.mkEufEq(res_t, e.datatype.term);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .datatype = .{ .sort_id = td.sort_id, .term = res_t } };
                        },
                        .string => |ts| blk: {
                            const res_t = try self.smt.newStrVar();
                            const eq_t = try self.smt.mkEufEq(res_t, ts);
                            const eq_e = try self.smt.mkEufEq(res_t, e.string);
                            try self.smt.assertClause(&.{ sat.neg(cond), eq_t });
                            try self.smt.assertClause(&.{ cond, eq_e });
                            break :blk .{ .string = res_t };
                        },
                        .reglan => return error.UnsupportedTerm,
                    };
                }

                // Polymorphic `=` and `distinct`
                if (std.mem.eql(u8, op, "=")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var vals = try self.allocator.alloc(EvalVal, args.len);
                    var built: usize = 0;
                    defer {
                        for (vals[0..built]) |*v| v.deinit(self.allocator);
                        self.allocator.free(vals);
                    }
                    for (args, 0..) |a, idx| {
                        vals[idx] = try self.evalTerm(a);
                        built = idx + 1;
                    }
                    var acc = try self.evalEqPair(&vals[0], &vals[1]);
                    for (1..args.len - 1) |idx| {
                        acc = try self.smt.mkAnd(acc, try self.evalEqPair(&vals[idx], &vals[idx + 1]));
                    }
                    return .{ .bool_ = acc };
                }
                if (std.mem.eql(u8, op, "distinct")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var vals = try self.allocator.alloc(EvalVal, args.len);
                    var built: usize = 0;
                    defer {
                        for (vals[0..built]) |*v| v.deinit(self.allocator);
                        self.allocator.free(vals);
                    }
                    for (args, 0..) |a, idx| {
                        vals[idx] = try self.evalTerm(a);
                        built = idx + 1;
                    }
                    var acc: ?sat.Lit = null;
                    for (0..vals.len) |i| {
                        for (i + 1..vals.len) |j| {
                            const neq = sat.neg(try self.evalEqPair(&vals[i], &vals[j]));
                            acc = if (acc) |prev| try self.smt.mkAnd(prev, neq) else neq;
                        }
                    }
                    return .{ .bool_ = acc.? };
                }

                // LIA arithmetic & comparisons
                if (std.mem.eql(u8, op, "+")) {
                    if (args.len == 0) return error.ArityMismatch;
                    var acc = try self.evalInt(args[0]);
                    errdefer acc.deinit(self.allocator);
                    for (args[1..]) |arg| {
                        var next = try self.evalInt(arg);
                        defer next.deinit(self.allocator);
                        try acc.addScaled(self.allocator, &next, 1);
                    }
                    return .{ .int = acc };
                }
                if (std.mem.eql(u8, op, "-")) {
                    if (args.len == 0) return error.ArityMismatch;
                    if (args.len == 1) {
                        var a = try self.evalInt(args[0]);
                        defer a.deinit(self.allocator);
                        var zero: LinearInt = .{};
                        errdefer zero.deinit(self.allocator);
                        try zero.addScaled(self.allocator, &a, -1);
                        return .{ .int = zero };
                    }
                    var acc = try self.evalInt(args[0]);
                    errdefer acc.deinit(self.allocator);
                    for (args[1..]) |arg| {
                        var next = try self.evalInt(arg);
                        defer next.deinit(self.allocator);
                        try acc.addScaled(self.allocator, &next, -1);
                    }
                    return .{ .int = acc };
                }
                if (std.mem.eql(u8, op, "*")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.evalInt(args[0]);
                    errdefer acc.deinit(self.allocator);
                    for (args[1..]) |arg| {
                        var next = try self.evalInt(arg);
                        defer next.deinit(self.allocator);
                        if (acc.isConst()) |c| {
                            var res: LinearInt = .{};
                            errdefer res.deinit(self.allocator);
                            try res.addScaled(self.allocator, &next, c);
                            acc.deinit(self.allocator);
                            acc = res;
                        } else if (next.isConst()) |c| {
                            var res: LinearInt = .{};
                            errdefer res.deinit(self.allocator);
                            try res.addScaled(self.allocator, &acc, c);
                            acc.deinit(self.allocator);
                            acc = res;
                        } else {
                            return error.NonLinearInt;
                        }
                    }
                    return .{ .int = acc };
                }
                if (std.mem.eql(u8, op, "<=") or std.mem.eql(u8, op, "<") or
                    std.mem.eql(u8, op, ">=") or std.mem.eql(u8, op, ">"))
                {
                    if (args.len != 2) return error.ArityMismatch;
                    var a = try self.evalInt(args[0]);
                    defer a.deinit(self.allocator);
                    var b = try self.evalInt(args[1]);
                    defer b.deinit(self.allocator);
                    try a.addScaled(self.allocator, &b, -1); // diff = a - b
                    const rhs = expr.checkedSub(0, a.constant) orelse return error.Overflow;
                    const lit = if (std.mem.eql(u8, op, "<="))
                        try self.smt.mkLiaLe(a.terms.items, rhs)
                    else if (std.mem.eql(u8, op, "<"))
                        try self.smt.mkLiaLt(a.terms.items, rhs)
                    else if (std.mem.eql(u8, op, ">="))
                        try self.smt.mkLiaGe(a.terms.items, rhs)
                    else
                        try self.smt.mkLiaGt(a.terms.items, rhs);
                    return .{ .bool_ = lit };
                }

                // QF_S / QF_SLIA String & Regular Expression operators
                if (try self.tryEvalStrRegexOp(op, args)) |str_eval| return str_eval;

                // QF_BV operators
                if (try self.tryEvalBvOp(op, args)) |bv_eval| return bv_eval;

                // Uninterpreted function application
                if (self.funs.get(op)) |fidx| {
                    return self.evalUfApp(fidx, args);
                }

                return error.UnsupportedTerm;
            },
        }
    }

    fn evalExists(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2 or args[0] != .list) return error.ParseError;
        const mark = self.let_env.items.len;
        defer {
            while (self.let_env.items.len > mark) {
                var popped = self.let_env.pop().?;
                popped.val.deinit(self.allocator);
            }
        }
        // Skolemize each existentially quantified variable into a fresh constant of its sort.
        for (args[0].list) |binding| {
            if (binding != .list or binding.list.len != 2 or binding.list[0] != .atom) return error.ParseError;
            const bname = binding.list[0].atom;
            const bsort = try self.parseSort(binding.list[1]);
            var sk_val: EvalVal = switch (bsort) {
                .bool_ => .{ .bool_ = try self.smt.newBoolVar() },
                .int => blk: {
                    const lv = try self.smt.newIntVar();
                    const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.registerSharedIntTerm(et, lv);
                    var li: LinearInt = .{ .euf_term = et };
                    errdefer li.deinit(self.allocator);
                    try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                    break :blk .{ .int = li };
                },
                .bv => |w| .{ .bv = try self.smt.bv.bvFresh(w) },
                .uninterpreted => |sid| .{ .uf = .{ .sort_id = sid, .term = try self.smt.mkEufConst(self.smt.newFuncSymbol()) } },
                .array => |asid| blk: {
                    const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.registerArrayTerm(et, asid);
                    break :blk .{ .array = .{ .sort_id = asid, .term = et } };
                },
                .datatype => |dt_id| blk: {
                    const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                    try self.smt.registerDatatypeTerm(et, dt_id);
                    break :blk .{ .datatype = .{ .sort_id = dt_id, .term = et } };
                },
                .string => .{ .string = try self.smt.newStrVar() },
                .reglan => return error.UnsupportedTerm,
            };
            errdefer sk_val.deinit(self.allocator);
            try self.let_env.append(self.allocator, .{ .name = bname, .val = sk_val });
        }
        return self.evalTerm(args[1]);
    }

    fn evalForall(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2 or args[0] != .list) return error.ParseError;
        const binders = args[0].list;
        var bvar_names: std.ArrayList([]const u8) = .empty;
        defer bvar_names.deinit(self.allocator);
        for (binders) |b| {
            if (b != .list or b.list.len != 2 or b.list[0] != .atom) return error.ParseError;
            _ = try self.parseSort(b.list[1]);
            try bvar_names.append(self.allocator, b.list[0].atom);
        }

        // Extract optional `(! body :pattern ((trig1 ...)))` annotations.
        var body_sexpr = args[1];
        var explicit_trigs: std.ArrayList(quant_mod.PatTermId) = .empty;
        defer explicit_trigs.deinit(self.allocator);

        if (body_sexpr == .list and body_sexpr.list.len >= 2 and
            body_sexpr.list[0] == .atom and std.mem.eql(u8, body_sexpr.list[0].atom, "!"))
        {
            const ann = body_sexpr.list;
            body_sexpr = ann[1];
            var k: usize = 2;
            while (k + 1 < ann.len) : (k += 2) {
                if (ann[k] == .atom and std.mem.eql(u8, ann[k].atom, ":pattern") and ann[k + 1] == .list) {
                    for (ann[k + 1].list) |trig_sexpr| {
                        const pt = try self.buildPatTerm(trig_sexpr, bvar_names.items);
                        try explicit_trigs.append(self.allocator, pt);
                    }
                }
            }
        }

        const pat_body = try self.buildPatFormula(body_sexpr, bvar_names.items);
        const guard_lit = try self.smt.newBoolVar();
        try self.smt.quant.addAxiom(guard_lit, @intCast(bvar_names.items.len), explicit_trigs.items, pat_body);
        return .{ .bool_ = guard_lit };
    }

    fn buildPatTerm(self: *SmtLibRunner, s: SExpr, bvars: []const []const u8) SmtLibError!quant_mod.PatTermId {
        switch (s) {
            .str_lit => |bytes| return self.smt.quant.mkGround(try self.smt.mkStrLiteral(bytes)),
            .atom => |a| {
                for (bvars, 0..) |bn, idx| {
                    if (std.mem.eql(u8, bn, a)) return self.smt.quant.mkBVar(@intCast(idx));
                }
                // Ground constant / integer numeral / let-binding.
                var v = try self.evalTerm(s);
                defer v.deinit(self.allocator);
                const gt: euf_mod.TermId = switch (v) {
                    .uf => |u| u.term,
                    .datatype => |d| d.term,
                    .array => |ar| ar.term,
                    .string => |st| st,
                    .int => |*li| try self.intToEufTerm(li),
                    else => return error.UnsupportedTerm,
                };
                return self.smt.quant.mkGround(gt);
            },
            .list => |items| {
                if (items.len == 0 or items[0] != .atom) return error.ParseError;
                const fidx = self.funs.get(items[0].atom) orelse return error.UnknownSymbol;
                const decl = self.fun_list.items[fidx];
                if (items.len - 1 != decl.arg_sorts.len) return error.ArityMismatch;
                const pargs = try self.allocator.alloc(quant_mod.PatTermId, items.len - 1);
                defer self.allocator.free(pargs);
                for (items[1..], 0..) |arg, idx| {
                    pargs[idx] = try self.buildPatTerm(arg, bvars);
                }
                return self.smt.quant.mkPatApp(decl.func_id, pargs);
            },
        }
    }

    fn buildPatFormula(self: *SmtLibRunner, s: SExpr, bvars: []const []const u8) SmtLibError!quant_mod.PatFormulaId {
        switch (s) {
            .str_lit => return error.UnsupportedTerm,
            .atom => |a| {
                if (std.mem.eql(u8, a, "true")) return self.smt.quant.mkFConst(true);
                if (std.mem.eql(u8, a, "false")) return self.smt.quant.mkFConst(false);
                return error.UnsupportedTerm;
            },
            .list => |items| {
                if (items.len == 0 or items[0] != .atom) return error.ParseError;
                const op = items[0].atom;
                const args = items[1..];
                if (std.mem.eql(u8, op, "=")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFEq(try self.buildPatTerm(args[0], bvars), try self.buildPatTerm(args[1], bvars));
                }
                if (std.mem.eql(u8, op, "distinct")) {
                    if (args.len != 2) return error.ArityMismatch;
                    return self.smt.quant.mkFNeq(try self.buildPatTerm(args[0], bvars), try self.buildPatTerm(args[1], bvars));
                }
                if (std.mem.eql(u8, op, "not")) {
                    if (args.len != 1) return error.ArityMismatch;
                    return self.smt.quant.mkFNot(try self.buildPatFormula(args[0], bvars));
                }
                if (std.mem.eql(u8, op, "and")) {
                    if (args.len == 0) return self.smt.quant.mkFConst(true);
                    var acc = try self.buildPatFormula(args[0], bvars);
                    for (args[1..]) |a| acc = try self.smt.quant.mkFAnd(acc, try self.buildPatFormula(a, bvars));
                    return acc;
                }
                if (std.mem.eql(u8, op, "or")) {
                    if (args.len == 0) return self.smt.quant.mkFConst(false);
                    var acc = try self.buildPatFormula(args[0], bvars);
                    for (args[1..]) |a| acc = try self.smt.quant.mkFOr(acc, try self.buildPatFormula(a, bvars));
                    return acc;
                }
                if (std.mem.eql(u8, op, "=>")) {
                    if (args.len < 2) return error.ArityMismatch;
                    var acc = try self.buildPatFormula(args[args.len - 1], bvars);
                    var i: usize = args.len - 1;
                    while (i > 0) {
                        i -= 1;
                        acc = try self.smt.quant.mkFImplies(try self.buildPatFormula(args[i], bvars), acc);
                    }
                    return acc;
                }
                // Uninterpreted predicate `P(x)` modeled as `P(x) == bool_true_euf`.
                if (self.funs.get(op)) |fidx| {
                    if (self.fun_list.items[fidx].ret_sort == .bool_) {
                        const app_pt = try self.buildPatTerm(s, bvars);
                        const true_pt = try self.smt.quant.mkGround(self.bool_true_euf);
                        return self.smt.quant.mkFEq(app_pt, true_pt);
                    }
                }
                return error.UnsupportedTerm;
            },
        }
    }

    fn sortPairToArraySpec(idx_s: Sort, elem_s: Sort) SmtLibError!arrays_mod.ArraySortSpec {
        const ik: arrays_mod.ArrayElemKind, const ip: u32 = switch (idx_s) {
            .uninterpreted => |sid| .{ .uf, sid },
            .int => .{ .int, 0 },
            .bv => |w| .{ .bv, w },
            else => return error.UnsupportedTerm,
        };
        const ek: arrays_mod.ArrayElemKind, const ep: u32 = switch (elem_s) {
            .uninterpreted => |sid| .{ .uf, sid },
            .int => .{ .int, 0 },
            .bv => |w| .{ .bv, w },
            else => return error.UnsupportedTerm,
        };
        return .{ .idx_kind = ik, .idx_param = ip, .elem_kind = ek, .elem_param = ep };
    }

    fn valToArrayArgTerm(self: *SmtLibRunner, v: *const EvalVal, kind: arrays_mod.ArrayElemKind, param: u32) SmtLibError!euf_mod.TermId {
        return switch (kind) {
            .uf => if (v.* == .uf and v.uf.sort_id == param) v.uf.term else error.TypeMismatch,
            .int => if (v.* == .int) try self.intToEufTerm(&v.int) else error.TypeMismatch,
            .bv => blk: {
                if (v.* != .bv or v.bv.width != @as(u8, @intCast(param))) return error.TypeMismatch;
                const et = try self.smt.mkEufConst(self.smt.newFuncSymbol());
                try self.smt.registerSharedBvTerm(et, v.bv);
                break :blk et;
            },
        };
    }

    fn evalArraySelect(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 2) return error.ArityMismatch;
        var arr_v = try self.evalTerm(args[0]);
        defer arr_v.deinit(self.allocator);
        if (arr_v != .array) return error.TypeMismatch;
        const sort_id = arr_v.array.sort_id;
        const info = self.smt.arrays.sortInfo(sort_id);

        var idx_v = try self.evalTerm(args[1]);
        defer idx_v.deinit(self.allocator);
        const idx_term = try self.valToArrayArgTerm(&idx_v, info.spec.idx_kind, info.spec.idx_param);
        const sel_term = try self.smt.mkSelect(sort_id, arr_v.array.term, idx_term);

        return switch (info.spec.elem_kind) {
            .uf => .{ .uf = .{ .sort_id = info.spec.elem_param, .term = sel_term } },
            .int => blk: {
                const lv = self.smt.euf_to_lia_var.get(sel_term).?;
                var li: LinearInt = .{ .euf_term = sel_term };
                errdefer li.deinit(self.allocator);
                try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
                break :blk .{ .int = li };
            },
            .bv => .{ .bv = self.smt.getSharedBvVal(sel_term).? },
        };
    }

    fn evalArrayStore(self: *SmtLibRunner, args: []const SExpr) SmtLibError!EvalVal {
        if (args.len != 3) return error.ArityMismatch;
        var arr_v = try self.evalTerm(args[0]);
        defer arr_v.deinit(self.allocator);
        if (arr_v != .array) return error.TypeMismatch;
        const sort_id = arr_v.array.sort_id;
        const info = self.smt.arrays.sortInfo(sort_id);

        var idx_v = try self.evalTerm(args[1]);
        defer idx_v.deinit(self.allocator);
        const idx_term = try self.valToArrayArgTerm(&idx_v, info.spec.idx_kind, info.spec.idx_param);

        var val_v = try self.evalTerm(args[2]);
        defer val_v.deinit(self.allocator);
        const val_term = try self.valToArrayArgTerm(&val_v, info.spec.elem_kind, info.spec.elem_param);

        const st_term = try self.smt.mkStore(sort_id, arr_v.array.term, idx_term, val_term);
        return .{ .array = .{ .sort_id = sort_id, .term = st_term } };
    }

    fn evalIndexedOp(self: *SmtLibRunner, idx_list: []const SExpr, args: []const SExpr) SmtLibError!EvalVal {
        if (idx_list.len < 3 or idx_list[0] != .atom or !std.mem.eql(u8, idx_list[0].atom, "_") or idx_list[1] != .atom) {
            return error.UnsupportedTerm;
        }
        const op = idx_list[1].atom;
        if (std.mem.eql(u8, op, "extract")) {
            if (idx_list.len != 4 or args.len != 1 or idx_list[2] != .atom or idx_list[3] != .atom) return error.ParseError;
            const hi = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            const lo = std.fmt.parseInt(u8, idx_list[3].atom, 10) catch return error.ParseError;
            const x = try self.evalBv(args[0]);
            return .{ .bv = try bv_mod.BvBuilder.bvExtract(x, hi, lo) };
        }
        if (std.mem.eql(u8, op, "zero_extend")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const extra = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            return .{ .bv = try bv_mod.BvBuilder.bvZeroExt(try self.evalBv(args[0]), extra) };
        }
        if (std.mem.eql(u8, op, "sign_extend")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const extra = std.fmt.parseInt(u8, idx_list[2].atom, 10) catch return error.ParseError;
            return .{ .bv = try bv_mod.BvBuilder.bvSignExt(try self.evalBv(args[0]), extra) };
        }
        if (std.mem.eql(u8, op, "is")) {
            if (idx_list.len != 3 or args.len != 1 or idx_list[2] != .atom) return error.ParseError;
            const fidx = self.funs.get(idx_list[2].atom) orelse return error.UnknownSymbol;
            const decl = self.fun_list.items[fidx];
            if (decl.dt_role != .ctor) return error.TypeMismatch;
            var av = try self.evalTerm(args[0]);
            defer av.deinit(self.allocator);
            if (av != .datatype or av.datatype.sort_id != decl.dt_role.ctor.dt_id) return error.TypeMismatch;
            return .{ .bool_ = try self.smt.mkDtTester(decl.dt_role.ctor.dt_id, decl.dt_role.ctor.ctor_idx, av.datatype.term) };
        }
        return error.UnsupportedTerm;
    }

    fn evalString(self: *SmtLibRunner, s: SExpr) SmtLibError!euf_mod.TermId {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .string) return error.TypeMismatch;
        return v.string;
    }

    fn evalRegex(self: *SmtLibRunner, s: SExpr) SmtLibError!str_mod.RegexId {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .reglan) return error.TypeMismatch;
        return v.reglan;
    }

    fn intToLiaVar(self: *SmtLibRunner, s: SExpr) SmtLibError!u32 {
        var li = try self.evalInt(s);
        defer li.deinit(self.allocator);
        if (li.terms.items.len == 1 and li.terms.items[0].coeff == 1 and li.constant == 0) {
            return li.terms.items[0].var_id;
        }
        const saved_scopes = self.smt.sat.scope_lits.items.len;
        self.smt.sat.scope_lits.items.len = 0;
        defer self.smt.sat.scope_lits.items.len = saved_scopes;

        const pv = try self.smt.newIntVar();
        var eq_terms: std.ArrayList(lia_mod.Term) = .empty;
        defer eq_terms.deinit(self.allocator);
        try eq_terms.append(self.allocator, .{ .var_id = pv, .coeff = 1 });
        for (li.terms.items) |t| {
            const nc = expr.checkedSub(0, t.coeff) orelse return error.Overflow;
            try eq_terms.append(self.allocator, .{ .var_id = t.var_id, .coeff = nc });
        }
        const eq_lit = try self.smt.mkLiaEq(eq_terms.items, li.constant);
        try self.smt.assertLit(eq_lit);
        return pv;
    }

    fn liaVarToEvalInt(self: *SmtLibRunner, lv: u32) Allocator.Error!EvalVal {
        var li: LinearInt = .{};
        errdefer li.deinit(self.allocator);
        try li.terms.append(self.allocator, .{ .var_id = lv, .coeff = 1 });
        return .{ .int = li };
    }

    fn tryEvalStrRegexOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!?EvalVal {
        if (std.mem.eql(u8, op, "str.++")) {
            if (args.len == 0) return .{ .string = try self.smt.mkStrLiteral("") };
            const parts = try self.allocator.alloc(euf_mod.TermId, args.len);
            defer self.allocator.free(parts);
            for (args, 0..) |a, i| parts[i] = try self.evalString(a);
            return .{ .string = try self.smt.mkStrConcat(parts) };
        }
        if (std.mem.eql(u8, op, "str.len")) {
            if (args.len != 1) return error.ArityMismatch;
            const lv = try self.smt.mkStrLen(try self.evalString(args[0]));
            return try self.liaVarToEvalInt(lv);
        }
        if (std.mem.eql(u8, op, "str.substr")) {
            if (args.len != 3) return error.ArityMismatch;
            const src = try self.evalString(args[0]);
            const off_v = try self.intToLiaVar(args[1]);
            const req_v = try self.intToLiaVar(args[2]);
            return .{ .string = try self.smt.mkStrSubstr(src, off_v, req_v) };
        }
        if (std.mem.eql(u8, op, "str.indexof")) {
            if (args.len != 3) return error.ArityMismatch;
            const s = try self.evalString(args[0]);
            const sub = try self.evalString(args[1]);
            const off_v = try self.intToLiaVar(args[2]);
            const rv = try self.smt.mkStrIndexOf(s, sub, off_v);
            return try self.liaVarToEvalInt(rv);
        }
        if (std.mem.eql(u8, op, "str.contains")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrPred(.contains, try self.evalString(args[0]), try self.evalString(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.prefixof")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrPred(.prefixof, try self.evalString(args[0]), try self.evalString(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.suffixof")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrPred(.suffixof, try self.evalString(args[0]), try self.evalString(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.replace")) {
            if (args.len != 3) return error.ArityMismatch;
            return .{ .string = try self.smt.mkStrReplace(
                try self.evalString(args[0]),
                try self.evalString(args[1]),
                try self.evalString(args[2]),
            ) };
        }
        if (std.mem.eql(u8, op, "str.to_int") or std.mem.eql(u8, op, "str.to.int")) {
            if (args.len != 1) return error.ArityMismatch;
            const rv = try self.smt.mkStrToInt(try self.evalString(args[0]));
            return try self.liaVarToEvalInt(rv);
        }
        if (std.mem.eql(u8, op, "str.from_int") or std.mem.eql(u8, op, "str.from.int") or std.mem.eql(u8, op, "int.to.str")) {
            if (args.len != 1) return error.ArityMismatch;
            const nv = try self.intToLiaVar(args[0]);
            return .{ .string = try self.smt.mkStrFromInt(nv) };
        }
        if (std.mem.eql(u8, op, "str.in_re") or std.mem.eql(u8, op, "str.in.re")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.mkStrInRe(try self.evalString(args[0]), try self.evalRegex(args[1])) };
        }
        if (std.mem.eql(u8, op, "str.to_re") or std.mem.eql(u8, op, "str.to.re")) {
            if (args.len != 1) return error.ArityMismatch;
            if (args[0] != .str_lit) return error.UnsupportedTerm;
            return .{ .reglan = try self.smt.strings.re.reLiteral(args[0].str_lit) };
        }
        if (std.mem.eql(u8, op, "re.none")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = self.smt.strings.re.reNone() };
        }
        if (std.mem.eql(u8, op, "re.all")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = self.smt.strings.re.reAll() };
        }
        if (std.mem.eql(u8, op, "re.allchar")) {
            if (args.len != 0) return error.ArityMismatch;
            return .{ .reglan = self.smt.strings.re.reAllChar() };
        }
        if (std.mem.eql(u8, op, "re.++")) {
            if (args.len == 0) return .{ .reglan = self.smt.strings.re.reEps() };
            var acc = try self.evalRegex(args[0]);
            for (args[1..]) |a| acc = try self.smt.strings.re.reConcat(acc, try self.evalRegex(a));
            return .{ .reglan = acc };
        }
        if (std.mem.eql(u8, op, "re.union")) {
            if (args.len == 0) return .{ .reglan = self.smt.strings.re.reNone() };
            var acc = try self.evalRegex(args[0]);
            for (args[1..]) |a| acc = try self.smt.strings.re.reUnion(acc, try self.evalRegex(a));
            return .{ .reglan = acc };
        }
        if (std.mem.eql(u8, op, "re.inter")) {
            if (args.len == 0) return .{ .reglan = self.smt.strings.re.reAll() };
            var acc = try self.evalRegex(args[0]);
            for (args[1..]) |a| acc = try self.smt.strings.re.reInter(acc, try self.evalRegex(a));
            return .{ .reglan = acc };
        }
        if (std.mem.eql(u8, op, "re.comp")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reComp(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.*")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reStar(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.+")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.rePlus(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.opt")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .reglan = try self.smt.strings.re.reOpt(try self.evalRegex(args[0])) };
        }
        if (std.mem.eql(u8, op, "re.range")) {
            if (args.len != 2 or args[0] != .str_lit or args[1] != .str_lit) return error.ParseError;
            const lo_s = args[0].str_lit;
            const hi_s = args[1].str_lit;
            if (lo_s.len != 1 or hi_s.len != 1) return error.TypeMismatch;
            return .{ .reglan = try self.smt.strings.re.reRange(lo_s[0], hi_s[0]) };
        }
        return null;
    }

    fn tryEvalBvOp(self: *SmtLibRunner, op: []const u8, args: []const SExpr) SmtLibError!?EvalVal {
        if (std.mem.eql(u8, op, "bvnot")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .bv = self.smt.bv.bvNot(try self.evalBv(args[0])) };
        }
        if (std.mem.eql(u8, op, "bvneg")) {
            if (args.len != 1) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvNeg(try self.evalBv(args[0])) };
        }
        if (std.mem.eql(u8, op, "concat")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try bv_mod.BvBuilder.bvConcat(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvadd")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvAdd(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvsub")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvSub(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvmul")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvMul(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvudiv")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvUdiv(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvurem")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvUrem(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvand")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvAnd(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvor")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvOr(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvxor")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvXor(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvshl")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvShl(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvlshr")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvLshr(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvashr")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bv = try self.smt.bv.bvAshr(try self.evalBv(args[0]), try self.evalBv(args[1])) };
        }
        if (std.mem.eql(u8, op, "bvult")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUlt(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvule")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUle(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvugt")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUgt(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvuge")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvUge(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvslt")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSlt(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvsle")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSle(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvsgt")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSgt(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        if (std.mem.eql(u8, op, "bvsge")) {
            if (args.len != 2) return error.ArityMismatch;
            return .{ .bool_ = try self.smt.blastBvPred(try self.smt.bv.bvSge(try self.evalBv(args[0]), try self.evalBv(args[1]))) };
        }
        return null;
    }

    fn evalUfApp(self: *SmtLibRunner, fidx: usize, args: []const SExpr) SmtLibError!EvalVal {
        const decl = self.fun_list.items[fidx];
        if (args.len != decl.arg_sorts.len) return error.ArityMismatch;

        switch (decl.dt_role) {
            .tester => |t| {
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .datatype or av.datatype.sort_id != t.dt_id) return error.TypeMismatch;
                return .{ .bool_ = try self.smt.mkDtTester(t.dt_id, t.ctor_idx, av.datatype.term) };
            },
            .selector => |s| {
                var av = try self.evalTerm(args[0]);
                defer av.deinit(self.allocator);
                if (av != .datatype or av.datatype.sort_id != s.dt_id) return error.TypeMismatch;
                const sel_t = try self.smt.mkDtSelect(s.dt_id, s.ctor_idx, s.field_idx, av.datatype.term);
                return self.dtFieldTermToVal(sel_t, decl.ret_sort);
            },
            .ctor => |c| {
                const euf_args = try self.allocator.alloc(euf_mod.TermId, args.len);
                defer self.allocator.free(euf_args);
                for (args, decl.arg_sorts, 0..) |arg, expected_sort, idx| {
                    var v = try self.evalTerm(arg);
                    defer v.deinit(self.allocator);
                    if (!v.sortOf().eql(expected_sort)) return error.TypeMismatch;
                    euf_args[idx] = try self.valToDtFieldTerm(&v);
                }
                const ctor_t = try self.smt.mkDtConstruct(c.dt_id, c.ctor_idx, euf_args);
                return .{ .datatype = .{ .sort_id = c.dt_id, .term = ctor_t } };
            },
            .none => {},
        }

        const euf_args = try self.allocator.alloc(euf_mod.TermId, args.len);
        defer self.allocator.free(euf_args);

        for (args, decl.arg_sorts, 0..) |arg, expected_sort, idx| {
            var v = try self.evalTerm(arg);
            defer v.deinit(self.allocator);
            if (!v.sortOf().eql(expected_sort)) return error.TypeMismatch;
            euf_args[idx] = try self.valToDtFieldTerm(&v);
        }

        const app_term = try self.smt.mkEufApp(decl.func_id, euf_args);
        return self.dtFieldTermToVal(app_term, decl.ret_sort);
    }

    fn evalEqPair(self: *SmtLibRunner, a: *const EvalVal, b: *const EvalVal) SmtLibError!sat.Lit {
        if (!a.sortOf().eql(b.sortOf())) return error.TypeMismatch;
        return switch (a.*) {
            .bool_ => |la| try self.smt.mkIff(la, b.bool_),
            .uf => |ua| try self.smt.mkEufEq(ua.term, b.uf.term),
            .array => |aa| try self.smt.mkEufEq(aa.term, b.array.term),
            .datatype => |da| try self.smt.mkEufEq(da.term, b.datatype.term),
            .string => |sa| try self.smt.mkEufEq(sa, b.string),
            .reglan => error.UnsupportedTerm,
            .bv => |ba| try self.smt.blastBvPred(try self.smt.bv.bvEq(ba, b.bv)),
            .int => |*ia| blk: {
                var diff = try ia.clone(self.allocator);
                defer diff.deinit(self.allocator);
                try diff.addScaled(self.allocator, &b.int, -1);
                const rhs = expr.checkedSub(0, diff.constant) orelse return error.Overflow;
                const lia_eq = try self.smt.mkLiaEq(diff.terms.items, rhs);
                // If both sides are EUF-tracked shared Int terms, link EUF equality <=> LIA equality!
                if (ia.euf_term != null and b.int.euf_term != null) {
                    const euf_eq = try self.smt.mkEufEq(ia.euf_term.?, b.int.euf_term.?);
                    try self.smt.assertClause(&.{ sat.neg(euf_eq), lia_eq });
                    try self.smt.assertClause(&.{ sat.neg(lia_eq), euf_eq });
                }
                break :blk lia_eq;
            },
        };
    }

    fn evalBool(self: *SmtLibRunner, s: SExpr) SmtLibError!sat.Lit {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .bool_) return error.TypeMismatch;
        return v.bool_;
    }

    fn evalInt(self: *SmtLibRunner, s: SExpr) SmtLibError!LinearInt {
        var v = try self.evalTerm(s);
        if (v != .int) {
            v.deinit(self.allocator);
            return error.TypeMismatch;
        }
        return v.int;
    }

    fn evalBv(self: *SmtLibRunner, s: SExpr) SmtLibError!bv_mod.BvVal {
        var v = try self.evalTerm(s);
        defer v.deinit(self.allocator);
        if (v != .bv) return error.TypeMismatch;
        return v.bv;
    }

    fn runCheckSatOrOptimize(self: *SmtLibRunner) SmtLibError!smt_mod.SolveResult {
        self.last_obj_outcomes.clearRetainingCapacity();
        self.last_maxsmt_cost = null;

        if (self.soft_clauses.items.len == 0 and self.objectives.items.len == 0) {
            return self.smt.checkSat();
        }

        if (self.soft_clauses.items.len > 0) {
            var maxsmt = omt_mod.MaxSmtOptimizer.init(self.allocator, &self.smt);
            defer maxsmt.deinit();
            for (self.soft_clauses.items) |sc| try maxsmt.addSoft(sc.lit, sc.weight);
            var mres = try maxsmt.solve();
            defer mres.deinit(self.allocator);
            switch (mres) {
                .unsat => return .unsat,
                .unknown => return .unknown,
                .optimal => |opt| self.last_maxsmt_cost = opt.cost,
            }
            if (self.objectives.items.len == 0) return .sat;
        }

        var omt = omt_mod.OmtOptimizer.init(self.allocator, &self.smt);
        defer omt.deinit();
        for (self.objectives.items) |obj| {
            try omt.addObjective(obj.direction, obj.terms, obj.constant);
        }
        const outs = try omt.solveLexicographic();
        defer self.allocator.free(outs);
        try self.last_obj_outcomes.appendSlice(self.allocator, outs);
        if (outs.len == 0) return self.smt.checkSat();
        return switch (outs[0]) {
            .optimal, .unbounded => .sat,
            .unsat => .unsat,
            .unknown => .unknown,
        };
    }

    fn writeObjectives(self: *const SmtLibRunner, writer: anytype) Allocator.Error!void {
        try writer.writeAll("(objectives\n");
        if (self.last_maxsmt_cost) |cost| {
            try writer.print("  (soft-penalty {d})\n", .{cost});
        }
        for (self.last_obj_outcomes.items, 0..) |out, idx| {
            switch (out) {
                .optimal => |v| {
                    if (v < 0) {
                        try writer.print("  (obj!{d} (- {d}))\n", .{ idx, expr.absU128(v) });
                    } else {
                        try writer.print("  (obj!{d} {d})\n", .{ idx, v });
                    }
                },
                .unbounded => try writer.print("  (obj!{d} unbounded)\n", .{idx}),
                .unsat => try writer.print("  (obj!{d} unsat)\n", .{idx}),
                .unknown => try writer.print("  (obj!{d} unknown)\n", .{idx}),
            }
        }
        try writer.writeAll(")\n");
    }

    fn writeModel(self: *const SmtLibRunner, writer: anytype) Allocator.Error!void {
        try writer.writeAll("(model\n");
        for (self.fun_list.items) |decl| {
            if (decl.arg_sorts.len != 0) continue;
            switch (decl.ret_sort) {
                .bool_ => {
                    const val = self.smt.getBoolValue(decl.const_bool.?);
                    try writer.print("  (define-fun {s} () Bool {s})\n", .{ decl.name, if (val) "true" else "false" });
                },
                .int => {
                    const val = self.smt.getIntValue(decl.const_int_var.?);
                    if (val < 0) {
                        try writer.print("  (define-fun {s} () Int (- {d}))\n", .{ decl.name, expr.absU128(val) });
                    } else {
                        try writer.print("  (define-fun {s} () Int {d})\n", .{ decl.name, val });
                    }
                },
                .bv => |w| {
                    const val = self.smt.getBvValue(decl.const_bv.?);
                    try writer.print("  (define-fun {s} () (_ BitVec {d}) (_ bv{d} {d}))\n", .{ decl.name, w, val, w });
                },
                .array => |asid| {
                    const rep = self.smt.getEufRep(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () Array!{d} arr!val!{d})\n", .{ decl.name, asid, rep });
                },
                .datatype => |dt_id| {
                    if (decl.dt_role == .ctor) continue;
                    const rep = self.smt.getEufRep(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () {s} {s}!val!{d})\n", .{
                        decl.name,
                        self.dt_names.items[dt_id],
                        self.dt_names.items[dt_id],
                        rep,
                    });
                },
                .uninterpreted => |sid| {
                    const rep = self.smt.getEufRep(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () {s} {s}!val!{d})\n", .{
                        decl.name,
                        self.sort_names.items[sid],
                        self.sort_names.items[sid],
                        rep,
                    });
                },
                .string => {
                    const s_val = self.smt.getStringValue(decl.const_euf_term.?);
                    try writer.print("  (define-fun {s} () String \"", .{decl.name});
                    for (s_val) |ch| {
                        if (ch == '"') {
                            try writer.writeAll("\"\"");
                        } else {
                            try writer.print("{c}", .{ch});
                        }
                    }
                    try writer.writeAll("\")\n");
                },
                .reglan => {},
            }
        }
        try writer.writeAll(")\n");
    }
};
