//! Concrete, read-only SMT-LIB model interpretation. This module deliberately has
//! no lowering API: the runner is const and all scratch/values live in a caller
//! arena. An unsupported term fails closed rather than creating a SAT variable.
const std = @import("std");
const rat = @import("rational_simplex.zig");
const smt = @import("smt.zig");
const bp = @import("bv_prop.zig");
const fp = @import("fp.zig");
const mbqi = @import("mbqi.zig");
const strings = @import("strings.zig");
const RealInterval = @import("transcendental.zig").RealInterval;

pub fn Evaluator(comptime Runner: type, comptime SExpr: type, comptime Sort: type, comptime Error: type) type {
    return struct {
        const Self = @This();
        const eq = std.mem.eql;
        const SF = fp.SoftFloat;
        pub const Number = struct { value: rat.BigRat, real: bool = false };
        pub const Bits = struct { value: u128, width: u8 };
        pub const Float = struct { value: u64, fmt: fp.FpFormat };
        pub const Datatype = struct { sort_id: u32, rep: ?u32 = null, ctor: ?u32 = null, fields: []const Value = &.{} };
        pub const Array = struct {
            index_sort: Sort,
            elem_sort: Sort,
            kind: union(enum) {
                term: u32,
                constant: Value,
                store: struct { base: *const Array, index: Value, value: Value },
                map: struct { name: []const u8, args: []const Value },
            },
        };
        pub const Value = union(enum) {
            bool_: bool,
            number: Number,
            bv: Bits,
            fp: Float,
            rounding_mode: fp.RoundingMode,
            uf: struct { sort_id: u32, rep: u32 },
            datatype: Datatype,
            array: *const Array,
            string: []const u8,
            regex: strings.RegexId,
        };
        pub const Binding = struct { name: []const u8, value: Value };
        runner: *const Runner,
        allocator: std.mem.Allocator,
        reader: smt.SmtSolver.ModelReader,
        regex: ?strings.RegexArena = null,

        pub fn init(runner: *const Runner, allocator: std.mem.Allocator) Self {
            return .{ .runner = runner, .allocator = allocator, .reader = runner.smt.readModel(allocator) };
        }

        fn re(self: *Self) Error!*strings.RegexArena {
            if (self.regex == null) self.regex = try strings.RegexArena.init(self.allocator);
            return &self.regex.?;
        }

        fn integer(self: *Self, value: i128) Error!Value {
            return .{ .number = .{ .value = try rat.BigRat.fromInt(self.allocator, value) } };
        }
        fn natural(self: *Self, value: u128) Error!Value {
            return .{ .number = .{ .value = .{ .num = try rat.BigInt.fromI256(self.allocator, value), .den = .one } } };
        }
        fn getNumber(value: Value) Error!Number {
            if (value != .number) return error.TypeMismatch;
            return value.number;
        }
        fn getInt(value: Value) Error!rat.BigInt {
            const n = try getNumber(value);
            if (n.real or !n.value.isInt()) return error.TypeMismatch;
            return n.value.num;
        }
        fn getBool(value: Value) Error!bool {
            if (value != .bool_) return error.TypeMismatch;
            return value.bool_;
        }
        fn getBits(value: Value) Error!Bits {
            if (value != .bv) return error.TypeMismatch;
            return value.bv;
        }
        fn getString(value: Value) Error![]const u8 {
            if (value != .string) return error.TypeMismatch;
            return value.string;
        }
        fn smallInt(n: rat.BigInt) Error!i128 {
            return switch (n) {
                .small => |v| v,
                .big => |v| v.toInt(i128) catch return error.Overflow,
            };
        }
        fn toU128(n: rat.BigInt) Error!u128 {
            return switch (n) {
                .small => |v| std.math.cast(u128, v) orelse return error.Overflow,
                .big => |v| v.toInt(u128) catch return error.Overflow,
            };
        }
        fn arity(values: []const Value, n: usize) Error!void {
            if (values.len != n) return error.ArityMismatch;
        }
        fn index(s: SExpr) Error!u32 {
            if (s != .atom) return error.ParseError;
            return std.fmt.parseInt(u32, s.atom, 10) catch return error.ParseError;
        }
        fn astAtom(s: SExpr, name: []const u8) bool {
            return s == .atom and eq(u8, s.atom, name);
        }

        /// Let is simultaneous. Function bodies have their own parameter
        /// environment, so a caller's let cannot capture a definition's globals.
        pub fn eval(self: *Self, sx: SExpr, env: []const Binding, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            switch (sx) {
                .str_lit => |s| return .{ .string = s },
                .atom => |name| {
                    var i = env.len;
                    while (i > 0) {
                        i -= 1;
                        if (eq(u8, env[i].name, name)) return env[i].value;
                    }
                    if (eq(u8, name, "true")) return .{ .bool_ = true };
                    if (eq(u8, name, "false")) return .{ .bool_ = false };
                    if (fp.RoundingMode.fromSmtName(name)) |rm| return .{ .rounding_mode = rm };
                    if (eq(u8, name, "re.none")) return .{ .regex = (try self.re()).reNone() };
                    if (eq(u8, name, "re.all")) return .{ .regex = (try self.re()).reAll() };
                    if (eq(u8, name, "re.allchar")) return .{ .regex = (try self.re()).reAllChar() };
                    if (name.len >= 3 and name[0] == '#' and (name[1] == 'b' or name[1] == 'x')) {
                        const w = (name.len - 2) * @as(usize, if (name[1] == 'x') 4 else 1);
                        if (w == 0 or w > 128) return error.InvalidWidth;
                        const bits = std.fmt.parseInt(u128, name[2..], if (name[1] == 'x') 16 else 2) catch return error.ParseError;
                        return .{ .bv = .{ .value = bits, .width = @intCast(w) } };
                    }
                    if (name.len > 0 and name[0] >= '0' and name[0] <= '9') {
                        const n = rat.BigRat.parseDecimal(self.allocator, name) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.InvalidNumber => return error.ParseError,
                        };
                        return .{ .number = .{ .value = n, .real = std.mem.indexOfAny(u8, name, ".eE") != null } };
                    }
                    return self.named(name, &.{}, depth + 1);
                },
                .list => |items| {
                    if (items.len == 0) return error.ParseError;
                    if (astAtom(items[0], "let")) {
                        if (items.len != 3 or items[1] != .list) return error.ParseError;
                        const pairs = items[1].list;
                        const nested = try self.allocator.alloc(Binding, env.len + pairs.len);
                        @memcpy(nested[0..env.len], env);
                        for (pairs, 0..) |pair, i| {
                            if (pair != .list or pair.list.len != 2 or pair.list[0] != .atom) return error.ParseError;
                            for (nested[env.len .. env.len + i]) |old| {
                                if (eq(u8, old.name, pair.list[0].atom)) return error.DuplicateSymbol;
                            }
                            nested[env.len + i] = .{ .name = pair.list[0].atom, .value = try self.eval(pair.list[1], env, depth + 1) };
                        }
                        return self.eval(items[2], nested, depth + 1);
                    }
                    if (astAtom(items[0], "!")) {
                        if (items.len < 2) return error.ParseError;
                        return self.eval(items[1], env, depth + 1);
                    }
                    if (astAtom(items[0], "_")) return self.literal(items);
                    const values = try self.allocator.alloc(Value, items.len - 1);
                    for (items[1..], 0..) |arg, i| values[i] = try self.eval(arg, env, depth + 1);
                    if (items[0] == .list) return self.indexed(items[0].list, values, depth + 1);
                    if (items[0] != .atom) return error.ParseError;
                    return self.apply(items[0].atom, values, depth + 1);
                },
            }
        }

        fn literal(self: *Self, items: []const SExpr) Error!Value {
            if (items.len == 3 and items[1] == .atom and std.mem.startsWith(u8, items[1].atom, "bv")) {
                const w = try index(items[2]);
                if (w == 0 or w > 128) return error.InvalidWidth;
                const n = rat.BigInt.parseDecimal(self.allocator, items[1].atom[2..]) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.InvalidNumber => return error.ParseError,
                };
                return self.intToBv(n, @intCast(w));
            }
            if (items.len == 4 and items[1] == .atom) {
                const fmt = fp.FpFormat.fromEbSb(try index(items[2]), try index(items[3])) orelse return error.UnsupportedTerm;
                const info = fmt.info();
                const name = items[1].atom;
                const raw = if (eq(u8, name, "+zero")) info.pos_zero else if (eq(u8, name, "-zero")) info.neg_zero else if (eq(u8, name, "+oo")) info.pos_inf else if (eq(u8, name, "-oo")) info.neg_inf else if (eq(u8, name, "NaN")) info.canonical_qnan else return error.UnsupportedTerm;
                return .{ .fp = .{ .fmt = fmt, .value = raw } };
            }
            return error.UnsupportedTerm;
        }

        fn intToBv(self: *Self, n: rat.BigInt, width: u8) Error!Value {
            const modulus = try rat.BigInt.fromI256(self.allocator, @as(i256, 1) << @intCast(width));
            const qr = try rat.BigInt.divFloor(self.allocator, &n, &modulus);
            return .{ .bv = .{ .value = try toU128(qr.r), .width = width } };
        }

        fn borrowed(self: *Self, owned: anytype) Error!SExpr {
            return switch (owned) {
                .atom => |a| .{ .atom = a },
                .str_lit => |s| .{ .str_lit = s },
                .list => |items| blk: {
                    const out = try self.allocator.alloc(SExpr, items.len);
                    for (items, 0..) |item, i| out[i] = try self.borrowed(item);
                    break :blk .{ .list = out };
                },
            };
        }

        fn named(self: *Self, name: []const u8, values: []const Value, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            const r = self.runner;
            if (r.defined_funs.get(name)) |idx| {
                const def = r.defined_fun_list.items[idx];
                try arity(values, def.params.len);
                const params = try self.allocator.alloc(Binding, values.len);
                for (values, def.param_sorts, 0..) |v, s, i| {
                    params[i] = .{ .name = def.params[i], .value = try self.coerce(v, s) };
                }
                const value = try self.eval(try self.borrowed(def.body), params, depth + 1);
                return self.coerce(value, def.ret_sort);
            }
            const fidx = r.funs.get(name) orelse return error.UnknownSymbol;
            const decl = r.fun_list.items[fidx];
            try arity(values, decl.arg_sorts.len);
            const args = try self.allocator.alloc(Value, values.len);
            for (values, decl.arg_sorts, 0..) |v, sort, i| args[i] = try self.coerce(v, sort);
            if (decl.dt_role == .ctor) {
                return .{ .datatype = .{ .sort_id = decl.dt_role.ctor.dt_id, .ctor = decl.dt_role.ctor.ctor_idx, .fields = args, .rep = if (decl.const_euf_term) |t| self.reader.getEufRep(t) else null } };
            }
            if (decl.dt_role == .tester) {
                return .{ .bool_ = args[0].datatype.ctor == decl.dt_role.tester.ctor_idx };
            }
            if (decl.dt_role == .selector) {
                const d = args[0].datatype;
                const sel = decl.dt_role.selector;
                if (d.ctor == sel.ctor_idx and sel.field_idx < d.fields.len) return d.fields[sel.field_idx];
                // Unspecified selector on another constructor: use the
                // existing interpretation when present, otherwise a completion.
            }
            if (args.len == 0) return self.symbol(decl);
            if (r.smt.mbqi.getFuncInterp(decl.func_id)) |fi| {
                const query = try self.allocator.alloc(mbqi.MbqiVal, args.len);
                for (args, fi.arg_sorts, 0..) |v, s, i| query[i] = try self.toMbqi(v, s);
                const out = fi.else_val;
                for (fi.entries) |entry| {
                    var match = true;
                    for (entry.args, query) |a, b| if (!mbqi.MbqiVal.eql(a, b)) {
                        match = false;
                        break;
                    };
                    if (match) return self.fromMbqi(entry.res, decl.ret_sort);
                }
                if (fi.else_slope != 0 and args.len == 1) {
                    const slope = try rat.BigRat.fromInt(self.allocator, fi.else_slope);
                    const base = try rat.BigRat.fromInt(self.allocator, out.int);
                    const x = try getNumber(args[0]);
                    const product = try rat.BigRat.mul(self.allocator, &slope, &x.value);
                    return .{ .number = .{ .value = try rat.BigRat.add(self.allocator, &product, &base) } };
                }
                return self.fromMbqi(out, decl.ret_sort);
            }
            // Match semantic arguments, not syntax or newly interned terms.
            for (r.smt.euf.nodes.items, 0..) |node, term| {
                if (node.func_id != decl.func_id or node.args_len != args.len) continue;
                const old_args = r.smt.euf.arg_pool.items[node.args_offset..][0..node.args_len];
                var match = true;
                for (old_args, args, decl.arg_sorts) |old, value, sort| {
                    if (!try self.equal(try self.termValue(sort, old, depth + 1), value, depth + 1)) {
                        match = false;
                        break;
                    }
                }
                if (match) return self.termValue(decl.ret_sort, @intCast(term), depth + 1);
            }
            return self.defaultValue(decl.ret_sort, depth + 1);
        }

        fn symbol(self: *Self, decl: anytype) Error!Value {
            return switch (decl.ret_sort) {
                .bool_ => .{ .bool_ = self.reader.getBoolValue(decl.const_bool orelse return error.NoModelAvailable) },
                .int => self.intVariable(decl.const_int_var orelse return error.NoModelAvailable),
                .real => self.realVariable(decl.const_real_var orelse return error.NoModelAvailable),
                .bv => |w| .{ .bv = .{ .width = w, .value = if (decl.const_bv) |v| try self.reader.getBvValue(v) else if (decl.const_bv_wide) |v| try self.reader.getBvPropValue(v.node) else return error.NoModelAvailable } },
                .fp => |fmt| .{ .fp = .{ .fmt = fmt, .value = try self.fpNode(decl.const_fp_node orelse return error.NoModelAvailable, 0) } },
                .rounding_mode => .{ .rounding_mode = try self.rmValue(decl.const_rm_id orelse return error.NoModelAvailable) },
                .uninterpreted, .datatype, .array, .string => self.termValue(decl.ret_sort, decl.const_euf_term orelse return error.NoModelAvailable, 0),
                .reglan => return error.UnsupportedTerm,
            };
        }

        fn intVariable(self: *Self, variable: u32) Error!Value {
            if (self.runner.last_exact_int_model.get(variable)) |value| return .{ .number = .{ .value = .{ .num = value, .den = .one } } };
            return self.integer(self.reader.getIntValue(variable));
        }
        fn realVariable(self: *Self, variable: u32) Error!Value {
            if (self.runner.last_exact_real_model) |values| {
                if (variable < values.len) return .{ .number = .{ .value = values[variable], .real = true } };
            }
            const value = if (self.runner.last_nra_model) |values| (if (variable < values.len) values[variable] else 0.0) else 0.0;
            return .{ .number = .{ .real = true, .value = rat.BigRat.fromF64Exact(self.allocator, value) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.NonFinite => return error.UnsupportedTerm,
            } } };
        }

        fn termValue(self: *Self, sort: Sort, term: u32, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            const solver = &self.runner.smt;
            const rep = self.reader.getEufRep(term);
            switch (sort) {
                .uninterpreted => |sid| return .{ .uf = .{ .sort_id = sid, .rep = rep } },
                .string => return .{ .string = self.reader.getStringValue(term) },
                .bool_ => {
                    if (solver.dt_bool_true_term) |t| return .{ .bool_ = rep == self.reader.getEufRep(t) };
                    return .{ .bool_ = rep == self.reader.getEufRep(self.runner.bool_true_euf) };
                },
                .int => {
                    if (solver.euf_to_lia_var.get(term)) |variable| return self.intVariable(variable);
                    for (solver.shared_int_terms.items) |entry| {
                        if (self.reader.getEufRep(entry.euf_term) == rep) return self.intVariable(entry.lia_var);
                    }
                    if (solver.euf_to_int_const.get(term)) |n| return self.integer(n);
                    return self.integer(0);
                },
                .bv, .fp => {
                    const w: u8 = if (sort == .bv) sort.bv else sort.fp.info().width;
                    var raw: u128 = 0;
                    for (solver.shared_bv_terms.items) |entry| {
                        if (self.reader.getEufRep(entry.euf_term) == rep) {
                            raw = try self.reader.getBvValue(entry.bv_val);
                            break;
                        }
                    }
                    for (solver.shared_bv_prop_terms.items) |entry| {
                        if (self.reader.getEufRep(entry.euf_term) == rep) {
                            raw = try self.reader.getBvPropValue(entry.node);
                            break;
                        }
                    }
                    if (sort == .fp) return .{ .fp = .{ .fmt = sort.fp, .value = @truncate(raw) } };
                    return .{ .bv = .{ .width = w, .value = raw & bp.widthMask128(w) } };
                },
                .array => |sid| {
                    const spec = solver.arrays.sorts.items[sid].spec;
                    return self.makeArray(.{ .index_sort = elemSort(spec.idx_kind, spec.idx_param), .elem_sort = elemSort(spec.elem_kind, spec.elem_param), .kind = .{ .term = term } });
                },
                .datatype => |sid| {
                    for (solver.datatypes.ctor_apps.items) |entry| {
                        if (entry.dt_id != sid or self.reader.getEufRep(entry.term) != rep) continue;
                        const info = solver.datatypes.datatypes.items[sid].ctors[entry.ctor_idx];
                        const fields = try self.allocator.alloc(Value, entry.args.len);
                        for (fields, entry.args, info.fields) |*value, arg, field| {
                            value.* = try self.termValue(fieldSort(field), arg, depth + 1);
                        }
                        return .{ .datatype = .{ .sort_id = sid, .rep = rep, .ctor = entry.ctor_idx, .fields = fields } };
                    }
                    const info = solver.datatypes.datatypes.items[sid];
                    for (info.ctors, 0..) |ctor, i| {
                        if (ctor.nullary_term) |t| if (self.reader.getEufRep(t) == rep) return .{ .datatype = .{ .sort_id = sid, .rep = rep, .ctor = @intCast(i) } };
                    }
                    if (info.ctors.len == 1) return .{ .datatype = .{ .sort_id = sid, .rep = rep, .ctor = 0 } };
                    // Non-nullary testers are encoded as tag_D(term) = tag_C,
                    // even when no explicit constructor application exists.
                    for (solver.euf.nodes.items, 0..) |node, tag| {
                        if (node.func_id != info.tag_func_id or node.args_len != 1 or
                            self.reader.getEufRep(solver.euf.arg_pool.items[node.args_offset]) != rep) continue;
                        for (info.ctors, 0..) |ctor, i| {
                            if (self.reader.getEufRep(@intCast(tag)) == self.reader.getEufRep(ctor.tag_term))
                                return .{ .datatype = .{ .sort_id = sid, .rep = rep, .ctor = @intCast(i) } };
                        }
                    }
                    return .{ .datatype = .{ .sort_id = sid, .rep = rep } };
                },
                else => return self.defaultValue(sort, depth + 1),
            }
        }

        fn fieldSort(field: anytype) Sort {
            return switch (field.kind) {
                .uf => .{ .uninterpreted = field.param },
                .int => .int,
                .bv => .{ .bv = @intCast(field.param) },
                .bool_ => .bool_,
                .array => .{ .array = field.param },
                .datatype => .{ .datatype = field.param },
            };
        }
        fn elemSort(kind: anytype, param: u32) Sort {
            return switch (kind) {
                .uf => .{ .uninterpreted = param },
                .int => .int,
                .bv, .bv_prop => .{ .bv = @intCast(param) },
            };
        }
        fn defaultValue(self: *Self, sort: Sort, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            return switch (sort) {
                .bool_ => .{ .bool_ = false },
                .int => self.integer(0),
                .real => .{ .number = .{ .value = .zero, .real = true } },
                .bv => |w| .{ .bv = .{ .width = w, .value = 0 } },
                .fp => |fmt| .{ .fp = .{ .fmt = fmt, .value = fmt.info().pos_zero } },
                .rounding_mode => .{ .rounding_mode = .rne },
                .string => .{ .string = "" },
                .reglan => .{ .regex = (try self.re()).reNone() },
                .uninterpreted => |sid| blk: {
                    for (self.runner.fun_list.items) |decl| {
                        if (decl.ret_sort.eql(sort) and decl.const_euf_term != null) break :blk .{ .uf = .{ .sort_id = sid, .rep = self.reader.getEufRep(decl.const_euf_term.?) } };
                    }
                    break :blk .{ .uf = .{ .sort_id = sid, .rep = 0 } };
                },
                .array => |sid| blk: {
                    const spec = self.runner.smt.arrays.sorts.items[sid].spec;
                    const elem_sort = elemSort(spec.elem_kind, spec.elem_param);
                    break :blk try self.makeArray(.{ .index_sort = elemSort(spec.idx_kind, spec.idx_param), .elem_sort = elem_sort, .kind = .{ .constant = try self.defaultValue(elem_sort, depth + 1) } });
                },
                .datatype => |sid| blk: {
                    for (self.runner.smt.datatypes.datatypes.items[sid].ctors, 0..) |ctor, i| {
                        if (ctor.nullary_term) |t| break :blk .{ .datatype = .{ .sort_id = sid, .ctor = @intCast(i), .rep = self.reader.getEufRep(t) } };
                    }
                    return error.UnsupportedTerm;
                },
            };
        }

        fn coerce(self: *Self, value: Value, sort: Sort) Error!Value {
            if (sort == .real and value == .number) {
                var v = value;
                v.number.real = true;
                return v;
            }
            const matches = switch (sort) {
                .bool_ => value == .bool_,
                .int => value == .number and !value.number.real,
                .real => value == .number and value.number.real,
                .bv => |w| value == .bv and value.bv.width == w,
                .fp => |f| value == .fp and value.fp.fmt == f,
                .rounding_mode => value == .rounding_mode,
                .string => value == .string,
                .reglan => value == .regex,
                .uninterpreted => |sid| value == .uf and value.uf.sort_id == sid,
                .datatype => |sid| value == .datatype and value.datatype.sort_id == sid,
                .array => |sid| blk: {
                    if (value != .array) break :blk false;
                    const spec = self.runner.smt.arrays.sorts.items[sid].spec;
                    break :blk value.array.index_sort.eql(elemSort(spec.idx_kind, spec.idx_param)) and value.array.elem_sort.eql(elemSort(spec.elem_kind, spec.elem_param));
                },
            };
            if (!matches) return error.TypeMismatch;
            return value;
        }

        fn sameType(a: Value, b: Value) bool {
            if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
            return switch (a) {
                .bv => |x| x.width == b.bv.width,
                .fp => |x| x.fmt == b.fp.fmt,
                .uf => |x| x.sort_id == b.uf.sort_id,
                .datatype => |x| x.sort_id == b.datatype.sort_id,
                .array => |x| x.index_sort.eql(b.array.index_sort) and x.elem_sort.eql(b.array.elem_sort),
                else => true,
            };
        }
        pub fn equal(self: *Self, a: Value, b: Value, depth: usize) Error!bool {
            if (depth > 512) return error.UnsupportedTerm;
            if (!sameType(a, b)) return error.TypeMismatch;
            return switch (a) {
                .bool_ => |v| v == b.bool_,
                .number => |v| rat.BigRat.eql(&v.value, &b.number.value),
                .bv => |v| v.value == b.bv.value,
                .rounding_mode => |v| v == b.rounding_mode,
                .string => |v| eq(u8, v, b.string),
                .regex => |v| v == b.regex,
                .uf => |v| v.rep == b.uf.rep,
                .fp => |v| (SF.isNaN(v.fmt, v.value) and SF.isNaN(v.fmt, b.fp.value)) or v.value == b.fp.value,
                .datatype => |v| blk: {
                    if (v.rep != null and b.datatype.rep != null and v.rep == b.datatype.rep) break :blk true;
                    if (v.ctor == null or b.datatype.ctor == null) break :blk false;
                    if (v.ctor != b.datatype.ctor or v.fields.len != b.datatype.fields.len) break :blk false;
                    // A known discriminator alone does not materialize fields.
                    const expected = self.runner.smt.datatypes.datatypes.items[v.sort_id].ctors[v.ctor.?].fields.len;
                    if (v.fields.len != expected) break :blk false;
                    for (v.fields, b.datatype.fields) |x, y| if (!try self.equal(x, y, depth + 1)) break :blk false;
                    break :blk true;
                },
                .array => |v| self.arraysEqual(v, b.array, depth + 1),
            };
        }

        pub fn apply(self: *Self, op: []const u8, values: []const Value, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            if (eq(u8, op, "not")) {
                try arity(values, 1);
                return .{ .bool_ = !try getBool(values[0]) };
            }
            if (eq(u8, op, "and") or eq(u8, op, "or") or eq(u8, op, "xor") or eq(u8, op, "=>")) {
                if (eq(u8, op, "=>") and values.len < 2) return error.ArityMismatch;
                var result = eq(u8, op, "and");
                for (values, 0..) |value, i| {
                    const b = try getBool(value);
                    if (eq(u8, op, "and")) result = result and b else if (eq(u8, op, "xor")) result = result != b else if (eq(u8, op, "=>")) result = result or (if (i + 1 == values.len) b else !b) else result = result or b;
                }
                return .{ .bool_ = result };
            }
            if (eq(u8, op, "=") or eq(u8, op, "distinct")) {
                if (values.len < 2) return error.ArityMismatch;
                var result = true;
                for (values, 0..) |a, i| {
                    for (values[i + 1 ..]) |b| {
                        const same = try self.equal(a, b, depth + 1);
                        if (eq(u8, op, "=")) result = result and same else result = result and !same;
                    }
                }
                return .{ .bool_ = result };
            }
            if (eq(u8, op, "ite")) {
                try arity(values, 3);
                if (!sameType(values[1], values[2])) return error.TypeMismatch;
                var result = if (try getBool(values[0])) values[1] else values[2];
                if (result == .number) result.number.real = values[1].number.real or values[2].number.real;
                return result;
            }
            if (eq(u8, op, "+") or eq(u8, op, "-") or eq(u8, op, "*") or eq(u8, op, "/")) {
                if (values.len == 0 or (eq(u8, op, "/") and values.len < 2)) return error.ArityMismatch;
                var out = try getNumber(values[0]);
                if (eq(u8, op, "/")) out.real = true;
                if (values.len == 1 and eq(u8, op, "-")) out.value = try out.value.neg(self.allocator);
                for (values[1..]) |v| {
                    const n = try getNumber(v);
                    out.real = out.real or n.real;
                    out.value = if (eq(u8, op, "+")) try rat.BigRat.add(self.allocator, &out.value, &n.value) else if (eq(u8, op, "-")) try rat.BigRat.sub(self.allocator, &out.value, &n.value) else if (eq(u8, op, "*")) try rat.BigRat.mul(self.allocator, &out.value, &n.value) else if (n.value.isZero()) rat.BigRat.zero else try rat.BigRat.div(self.allocator, &out.value, &n.value);
                }
                return .{ .number = out };
            }
            if (eq(u8, op, "div") or eq(u8, op, "mod")) {
                try arity(values, 2);
                const n = try getInt(values[0]);
                const d = try getInt(values[1]);
                if (d.isZero()) return self.integer(0); // deterministic completion of unspecified division by zero
                const abs_d = try d.abs(self.allocator);
                const qr = try rat.BigInt.divFloor(self.allocator, &n, &abs_d);
                const result = if (eq(u8, op, "mod")) qr.r else if (d.isNeg()) try qr.q.neg(self.allocator) else qr.q;
                return .{ .number = .{ .value = .{ .num = result, .den = .one } } };
            }
            if (eq(u8, op, "abs") or eq(u8, op, "to_real") or eq(u8, op, "to_int") or eq(u8, op, "is_int")) {
                try arity(values, 1);
                var n = try getNumber(values[0]);
                if (eq(u8, op, "abs")) n.value = try n.value.abs(self.allocator) else if (eq(u8, op, "to_real")) {
                    _ = try getInt(values[0]);
                    n.real = true;
                } else if (eq(u8, op, "to_int")) {
                    n.value = .{ .num = try n.value.floor(self.allocator), .den = .one };
                    n.real = false;
                } else return .{ .bool_ = n.value.isInt() };
                return .{ .number = n };
            }
            if (eq(u8, op, "<=") or eq(u8, op, "<") or eq(u8, op, ">=") or eq(u8, op, ">")) {
                if (values.len < 2) return error.ArityMismatch;
                var result = true;
                for (values[0 .. values.len - 1], values[1..]) |a, b| {
                    const x = try getNumber(a);
                    const y = try getNumber(b);
                    const order = try rat.BigRat.order(self.allocator, &x.value, &y.value);
                    result = result and (if (eq(u8, op, "<=")) order != .gt else if (eq(u8, op, "<")) order == .lt else if (eq(u8, op, ">=")) order != .lt else order == .gt);
                }
                return .{ .bool_ = result };
            }
            if (eq(u8, op, "exp") or eq(u8, op, "log") or eq(u8, op, "ln") or eq(u8, op, "tanh") or eq(u8, op, "sigmoid") or eq(u8, op, "silu") or eq(u8, op, "rsqrt") or eq(u8, op, "sqrt") or eq(u8, op, "sin") or eq(u8, op, "cos")) {
                // Preserve the existing approximate transcendental display
                // convention, without extending the solver's NRA graph.
                try arity(values, 1);
                const n = try getNumber(values[0]);
                const x = RealInterval.exact(n.value.toF64Approx());
                const iv = if (eq(u8, op, "exp")) RealInterval.exp(x) else if (eq(u8, op, "log") or eq(u8, op, "ln")) RealInterval.log(x) else if (eq(u8, op, "tanh")) RealInterval.tanh(x) else if (eq(u8, op, "sigmoid")) RealInterval.sigmoid(x) else if (eq(u8, op, "silu")) RealInterval.silu(x) else if (eq(u8, op, "rsqrt")) RealInterval.rsqrt(x) else if (eq(u8, op, "sqrt")) RealInterval.sqrt(x) else if (eq(u8, op, "sin")) RealInterval.sin(x) else RealInterval.cos(x);
                if (iv.empty or !std.math.isFinite(iv.lo) or !std.math.isFinite(iv.hi)) return error.UnsupportedTerm;
                return .{ .number = .{ .real = true, .value = rat.BigRat.fromF64Exact(self.allocator, iv.midpoint()) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.NonFinite => return error.UnsupportedTerm,
                } } };
            }
            // Theory prefixes are not reserved namespaces: resolve declared
            // functions, macros and datatype symbols before prefix dispatch.
            if (self.runner.defined_funs.contains(op) or self.runner.funs.contains(op)) return self.named(op, values, depth + 1);
            if (eq(u8, op, "concat") or std.mem.startsWith(u8, op, "bv") or eq(u8, op, "ubv_to_int") or eq(u8, op, "sbv_to_int")) return self.bitVector(op, values);
            if (eq(u8, op, "select")) {
                try arity(values, 2);
                if (values[0] != .array) return error.TypeMismatch;
                return self.select(values[0].array, try self.coerce(values[1], values[0].array.index_sort), depth + 1);
            }
            if (eq(u8, op, "store")) {
                try arity(values, 3);
                if (values[0] != .array) return error.TypeMismatch;
                const a = values[0].array;
                return self.makeArray(.{ .index_sort = a.index_sort, .elem_sort = a.elem_sort, .kind = .{ .store = .{ .base = a, .index = try self.coerce(values[1], a.index_sort), .value = try self.coerce(values[2], a.elem_sort) } } });
            }
            if (std.mem.startsWith(u8, op, "str.") or std.mem.startsWith(u8, op, "re.")) return self.stringOp(op, values);
            if (eq(u8, op, "fp") or std.mem.startsWith(u8, op, "fp.")) return self.floatOp(op, values);
            return self.named(op, values, depth + 1);
        }

        fn bitVector(self: *Self, op: []const u8, values: []const Value) Error!Value {
            if (eq(u8, op, "bv2nat") or eq(u8, op, "bv2int") or eq(u8, op, "ubv_to_int") or eq(u8, op, "sbv_to_int")) {
                try arity(values, 1);
                const a = try getBits(values[0]);
                return if (eq(u8, op, "sbv_to_int")) self.integer(bp.sext128(a.value, a.width)) else self.natural(a.value);
            }
            if (eq(u8, op, "bvnot") or eq(u8, op, "bvneg") or eq(u8, op, "bvredand") or eq(u8, op, "bvredor") or eq(u8, op, "bvredxor")) {
                try arity(values, 1);
                const a = try getBits(values[0]);
                const mask = bp.widthMask128(a.width);
                const value: u128 = if (eq(u8, op, "bvnot")) ~a.value & mask else if (eq(u8, op, "bvneg")) (0 -% a.value) & mask else if (eq(u8, op, "bvredand")) @intFromBool(a.value == mask) else if (eq(u8, op, "bvredor")) @intFromBool(a.value != 0) else @intCast(@popCount(a.value) & 1);
                return .{ .bv = .{ .value = value, .width = if (std.mem.startsWith(u8, op, "bvred")) 1 else a.width } };
            }
            try arity(values, 2);
            const a = try getBits(values[0]);
            const b = try getBits(values[1]);
            if (eq(u8, op, "concat")) {
                const w = @as(u16, a.width) + b.width;
                if (w > 128) return error.InvalidWidth;
                return .{ .bv = .{ .value = (a.value << @intCast(b.width)) | b.value, .width = @intCast(w) } };
            }
            if (a.width != b.width) return error.WidthMismatch;
            const x = a.value;
            const y = b.value;
            const mask = bp.widthMask128(a.width);
            if (eq(u8, op, "bvult") or eq(u8, op, "bvule") or eq(u8, op, "bvugt") or eq(u8, op, "bvuge")) {
                return .{ .bool_ = if (eq(u8, op, "bvult")) x < y else if (eq(u8, op, "bvule")) x <= y else if (eq(u8, op, "bvugt")) x > y else x >= y };
            }
            if (eq(u8, op, "bvslt") or eq(u8, op, "bvsle") or eq(u8, op, "bvsgt") or eq(u8, op, "bvsge")) {
                const sx = bp.sext128(x, a.width);
                const sy = bp.sext128(y, a.width);
                return .{ .bool_ = if (eq(u8, op, "bvslt")) sx < sy else if (eq(u8, op, "bvsle")) sx <= sy else if (eq(u8, op, "bvsgt")) sx > sy else sx >= sy };
            }
            if (eq(u8, op, "bvcomp")) return .{ .bv = .{ .value = @intFromBool(x == y), .width = 1 } };
            const bits: u128 = if (eq(u8, op, "bvand")) x & y else if (eq(u8, op, "bvor")) x | y else if (eq(u8, op, "bvxor")) x ^ y else if (eq(u8, op, "bvnand")) ~(x & y) else if (eq(u8, op, "bvnor")) ~(x | y) else if (eq(u8, op, "bvxnor")) ~(x ^ y) else if (eq(u8, op, "bvadd")) x +% y else if (eq(u8, op, "bvsub")) x -% y else if (eq(u8, op, "bvmul")) x *% y else if (eq(u8, op, "bvudiv")) (if (y == 0) mask else x / y) else if (eq(u8, op, "bvurem")) (if (y == 0) x else x % y) else if (eq(u8, op, "bvsdiv")) bp.sdivConst128(a.width, x, y) else if (eq(u8, op, "bvsrem")) bp.sremConst128(a.width, x, y) else if (eq(u8, op, "bvsmod")) bp.smodConst128(a.width, x, y) else if (eq(u8, op, "bvshl")) (if (y >= a.width) 0 else x << @intCast(y)) else if (eq(u8, op, "bvlshr")) (if (y >= a.width) 0 else x >> @intCast(y)) else if (eq(u8, op, "bvashr")) blk: {
                const sx = bp.sext128(x, a.width);
                break :blk if (y >= a.width) (if (sx < 0) mask else 0) else @bitCast(sx >> @intCast(y));
            } else return error.UnsupportedTerm;
            return .{ .bv = .{ .value = bits & mask, .width = a.width } };
        }

        fn indexed(self: *Self, idx: []const SExpr, values: []const Value, depth: usize) Error!Value {
            if (idx.len == 3 and astAtom(idx[0], "as") and astAtom(idx[1], "const")) {
                try arity(values, 1);
                if (idx[2] != .list or idx[2].list.len != 3 or !astAtom(idx[2].list[0], "Array")) return error.TypeMismatch;
                const is = try self.scalarSort(idx[2].list[1]);
                const es = try self.scalarSort(idx[2].list[2]);
                return self.makeArray(.{ .index_sort = is, .elem_sort = es, .kind = .{ .constant = try self.coerce(values[0], es) } });
            }
            if (idx.len < 3 or !astAtom(idx[0], "_") or idx[1] != .atom) return error.UnsupportedTerm;
            const op = idx[1].atom;
            if (eq(u8, op, "is")) {
                try arity(values, 1);
                if (idx.len != 3 or idx[2] != .atom or values[0] != .datatype) return error.TypeMismatch;
                const fidx = self.runner.funs.get(idx[2].atom) orelse return error.UnknownSymbol;
                const role = self.runner.fun_list.items[fidx].dt_role;
                if (role != .ctor or role.ctor.dt_id != values[0].datatype.sort_id) return error.TypeMismatch;
                return .{ .bool_ = values[0].datatype.ctor == role.ctor.ctor_idx };
            }
            if (eq(u8, op, "map")) {
                if (idx.len != 3 or idx[2] != .atom or values.len == 0) return error.ArityMismatch;
                for (values) |v| if (v != .array) return error.TypeMismatch;
                const a = values[0].array;
                const defaults = try self.allocator.alloc(Value, values.len);
                for (values, 0..) |v, i| {
                    if (!v.array.index_sort.eql(a.index_sort)) return error.TypeMismatch;
                    defaults[i] = try self.defaultValue(v.array.elem_sort, depth + 1);
                }
                const result = try self.apply(idx[2].atom, defaults, depth + 1);
                return self.makeArray(.{ .index_sort = a.index_sort, .elem_sort = try self.valueSort(result), .kind = .{ .map = .{ .name = idx[2].atom, .args = values } } });
            }
            if (eq(u8, op, "divisible")) {
                if (idx.len != 3 or idx[2] != .atom) return error.ParseError;
                try arity(values, 1);
                const d = rat.BigInt.parseDecimal(self.allocator, idx[2].atom) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.InvalidNumber => return error.ParseError,
                };
                if (!d.isPos()) return error.ParseError;
                const n = try getInt(values[0]);
                const qr = try rat.BigInt.divFloor(self.allocator, &n, &d);
                return .{ .bool_ = qr.r.isZero() };
            }
            if (eq(u8, op, "to_fp") or eq(u8, op, "to_fp_unsigned") or eq(u8, op, "to_fp_sat") or eq(u8, op, "to_fp_unsigned_sat") or eq(u8, op, "to_fp_satfinite")) return self.indexedFp(op, idx, values);
            if (eq(u8, op, "int2bv") or eq(u8, op, "int_to_bv")) {
                if (idx.len != 3) return error.ParseError;
                try arity(values, 1);
                const w = try index(idx[2]);
                if (w == 0 or w > 128) return error.InvalidWidth;
                return self.intToBv(try getInt(values[0]), @intCast(w));
            }
            if (eq(u8, op, "re.^") or eq(u8, op, "re.loop")) {
                try arity(values, 1);
                if (values[0] != .regex) return error.TypeMismatch;
                const arena = try self.re();
                if (eq(u8, op, "re.^") and idx.len == 3) return .{ .regex = try arena.rePower(values[0].regex, try index(idx[2])) };
                if (eq(u8, op, "re.loop") and idx.len == 4) return .{ .regex = try arena.reLoop(values[0].regex, try index(idx[2]), try index(idx[3])) };
                return error.ArityMismatch;
            }
            try arity(values, 1);
            const a = try getBits(values[0]);
            if (eq(u8, op, "extract")) {
                if (idx.len != 4) return error.ParseError;
                const hi = try index(idx[2]);
                const lo = try index(idx[3]);
                if (hi < lo or hi >= a.width) return error.InvalidExtract;
                const w: u8 = @intCast(hi - lo + 1);
                return .{ .bv = .{ .value = (a.value >> @intCast(lo)) & bp.widthMask128(w), .width = w } };
            }
            if (idx.len != 3) return error.ParseError;
            const amount = try index(idx[2]);
            if (eq(u8, op, "zero_extend") or eq(u8, op, "sign_extend")) {
                if (amount > 128 - @as(u32, a.width)) return error.InvalidWidth;
                const w: u8 = @intCast(a.width + amount);
                const bits: u128 = if (eq(u8, op, "sign_extend")) @bitCast(bp.sext128(a.value, a.width)) else a.value;
                return .{ .bv = .{ .width = w, .value = bits & bp.widthMask128(w) } };
            }
            if (eq(u8, op, "repeat")) {
                if (amount == 0 or amount > 128 / @as(u32, a.width)) return error.InvalidWidth;
                var bits: u128 = 0;
                for (0..amount) |i| bits |= a.value << @intCast(i * a.width);
                return .{ .bv = .{ .width = @intCast(amount * a.width), .value = bits } };
            }
            if (eq(u8, op, "rotate_left") or eq(u8, op, "rotate_right")) {
                const n = amount % a.width;
                if (n == 0) return values[0];
                const left = if (eq(u8, op, "rotate_left")) n else a.width - n;
                const bits = (a.value << @intCast(left)) | (a.value >> @intCast(a.width - left));
                return .{ .bv = .{ .width = a.width, .value = bits & bp.widthMask128(a.width) } };
            }
            return error.UnsupportedTerm;
        }

        fn scalarSort(self: *Self, sx: SExpr) Error!Sort {
            if (sx == .atom) {
                if (eq(u8, sx.atom, "Bool")) return .bool_;
                if (eq(u8, sx.atom, "Int")) return .int;
                if (eq(u8, sx.atom, "Real")) return .real;
                if (eq(u8, sx.atom, "String")) return .string;
                if (self.runner.sorts.get(sx.atom)) |sid| return .{ .uninterpreted = sid };
                if (self.runner.dt_sorts.get(sx.atom)) |sid| return .{ .datatype = sid };
            }
            if (sx == .list and sx.list.len == 3 and astAtom(sx.list[0], "_") and astAtom(sx.list[1], "BitVec")) {
                const w = try index(sx.list[2]);
                if (w == 0 or w > 128) return error.InvalidWidth;
                return .{ .bv = @intCast(w) };
            }
            return error.UnsupportedTerm;
        }
        fn valueSort(_: *Self, value: Value) Error!Sort {
            return switch (value) {
                .bool_ => .bool_,
                .number => |v| if (v.real) .real else .int,
                .bv => |v| .{ .bv = v.width },
                .fp => |v| .{ .fp = v.fmt },
                .rounding_mode => .rounding_mode,
                .uf => |v| .{ .uninterpreted = v.sort_id },
                .datatype => |v| .{ .datatype = v.sort_id },
                .string => .string,
                .regex => .reglan,
                .array => error.UnsupportedTerm,
            };
        }

        fn makeArray(self: *Self, value: Array) Error!Value {
            const p = try self.allocator.create(Array);
            p.* = value;
            return .{ .array = p };
        }
        fn arrayDefault(self: *Self, a: *const Array, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            return switch (a.kind) {
                .constant => |v| v,
                .store => |s| self.arrayDefault(s.base, depth + 1),
                .map => |m| blk: {
                    const args = try self.allocator.alloc(Value, m.args.len);
                    for (m.args, 0..) |arg, i| args[i] = try self.arrayDefault(arg.array, depth + 1);
                    break :blk try self.apply(m.name, args, depth + 1);
                },
                .term => |term| blk: {
                    const rep = self.reader.getEufRep(term);
                    for (self.runner.smt.arrays.const_arrays.items) |c| {
                        if (self.reader.getEufRep(c.term) == rep) break :blk try self.termValue(a.elem_sort, c.default_val, depth + 1);
                    }
                    for (self.runner.smt.arrays.stores.items) |s| {
                        if (self.reader.getEufRep(s.term) == rep and self.reader.getEufRep(s.base) != rep) {
                            const base = try self.makeArray(.{ .index_sort = a.index_sort, .elem_sort = a.elem_sort, .kind = .{ .term = s.base } });
                            break :blk try self.arrayDefault(base.array, depth + 1);
                        }
                    }
                    break :blk try self.defaultValue(a.elem_sort, depth + 1);
                },
            };
        }
        fn select(self: *Self, a: *const Array, key: Value, depth: usize) Error!Value {
            if (depth > 512) return error.UnsupportedTerm;
            switch (a.kind) {
                .constant => |v| return v,
                .store => |s| return if (try self.equal(key, s.index, depth + 1)) s.value else self.select(s.base, key, depth + 1),
                .map => |m| {
                    const args = try self.allocator.alloc(Value, m.args.len);
                    for (m.args, 0..) |arg, i| args[i] = try self.select(arg.array, key, depth + 1);
                    return self.apply(m.name, args, depth + 1);
                },
                .term => |term| {
                    const arrays = &self.runner.smt.arrays;
                    const rep = self.reader.getEufRep(term);
                    for (arrays.selects.items) |sel| {
                        if (self.reader.getEufRep(sel.arr) != rep) continue;
                        if (try self.equal(key, try self.termValue(a.index_sort, sel.idx, depth + 1), depth + 1)) return self.termValue(a.elem_sort, sel.term, depth + 1);
                    }
                    for (arrays.stores.items) |s| {
                        if (self.reader.getEufRep(s.term) != rep) continue;
                        if (try self.equal(key, try self.termValue(a.index_sort, s.idx, depth + 1), depth + 1)) return self.termValue(a.elem_sort, s.val, depth + 1);
                        if (self.reader.getEufRep(s.base) != rep) {
                            const base = try self.makeArray(.{ .index_sort = a.index_sort, .elem_sort = a.elem_sort, .kind = .{ .term = s.base } });
                            return self.select(base.array, key, depth + 1);
                        }
                    }
                    return self.arrayDefault(a, depth + 1);
                },
            }
        }
        fn arrayKeys(self: *Self, a: *const Array, keys: *std.ArrayList(Value), depth: usize) Error!void {
            if (depth > 512) return error.UnsupportedTerm;
            switch (a.kind) {
                .constant => {},
                .store => |s| {
                    try keys.append(self.allocator, s.index);
                    try self.arrayKeys(s.base, keys, depth + 1);
                },
                .map => |m| for (m.args) |arg| {
                    try self.arrayKeys(arg.array, keys, depth + 1);
                },
                .term => {
                    // A finite observation set plus all store indices suffices
                    // for our zero/default completed array interpretation.
                    for (self.runner.smt.arrays.selects.items) |s| {
                        const spec = self.runner.smt.arrays.sorts.items[s.sort_id].spec;
                        if (a.index_sort.eql(elemSort(spec.idx_kind, spec.idx_param))) try keys.append(self.allocator, try self.termValue(a.index_sort, s.idx, depth + 1));
                    }
                    for (self.runner.smt.arrays.stores.items) |s| {
                        const spec = self.runner.smt.arrays.sorts.items[s.sort_id].spec;
                        if (a.index_sort.eql(elemSort(spec.idx_kind, spec.idx_param))) try keys.append(self.allocator, try self.termValue(a.index_sort, s.idx, depth + 1));
                    }
                },
            }
        }
        fn arraysEqual(self: *Self, a: *const Array, b: *const Array, depth: usize) Error!bool {
            if (a.kind == .term and b.kind == .term and self.reader.getEufRep(a.kind.term) == self.reader.getEufRep(b.kind.term)) return true;
            var keys: std.ArrayList(Value) = .empty;
            try self.arrayKeys(a, &keys, depth + 1);
            try self.arrayKeys(b, &keys, depth + 1);
            if (!try self.equal(try self.arrayDefault(a, depth + 1), try self.arrayDefault(b, depth + 1), depth + 1)) return false;
            for (keys.items) |key| if (!try self.equal(try self.select(a, key, depth + 1), try self.select(b, key, depth + 1), depth + 1)) return false;
            return true;
        }

        fn stringOp(self: *Self, op: []const u8, values: []const Value) Error!Value {
            if (eq(u8, op, "str.++")) {
                var out: std.ArrayList(u8) = .empty;
                for (values) |v| try out.appendSlice(self.allocator, try getString(v));
                return .{ .string = out.items };
            }
            if (eq(u8, op, "str.len")) {
                try arity(values, 1);
                return self.natural((try getString(values[0])).len);
            }
            if (eq(u8, op, "str.at") or eq(u8, op, "str.substr")) {
                try arity(values, if (eq(u8, op, "str.at")) 2 else 3);
                const s = try getString(values[0]);
                const start = smallInt(try getInt(values[1])) catch |err| switch (err) {
                    error.Overflow => return .{ .string = "" },
                    else => return err,
                };
                if (start < 0 or start >= s.len) return .{ .string = "" };
                const amount = if (values.len == 2) @as(i128, 1) else smallInt(try getInt(values[2])) catch |err| switch (err) {
                    error.Overflow => std.math.maxInt(i128),
                    else => return err,
                };
                if (amount <= 0) return .{ .string = "" };
                const lo: usize = @intCast(start);
                const len: usize = @intCast(@min(@as(u128, @intCast(amount)), s.len - lo));
                return .{ .string = s[lo .. lo + len] };
            }
            if (eq(u8, op, "str.contains") or eq(u8, op, "str.prefixof") or eq(u8, op, "str.suffixof") or eq(u8, op, "str.<") or eq(u8, op, "str.<=")) {
                try arity(values, 2);
                const a = try getString(values[0]);
                const b = try getString(values[1]);
                return .{ .bool_ = if (eq(u8, op, "str.contains")) std.mem.indexOf(u8, a, b) != null else if (eq(u8, op, "str.prefixof")) std.mem.startsWith(u8, b, a) else if (eq(u8, op, "str.suffixof")) std.mem.endsWith(u8, b, a) else if (eq(u8, op, "str.<")) std.mem.order(u8, a, b) == .lt else std.mem.order(u8, a, b) != .gt };
            }
            if (eq(u8, op, "str.indexof")) {
                try arity(values, 3);
                const s = try getString(values[0]);
                const sub = try getString(values[1]);
                const start = smallInt(try getInt(values[2])) catch return self.integer(-1);
                if (start < 0 or start > s.len) return self.integer(-1);
                const lo: usize = @intCast(start);
                return self.integer(if (std.mem.indexOf(u8, s[lo..], sub)) |i| @intCast(i + lo) else -1);
            }
            if (eq(u8, op, "str.replace") or eq(u8, op, "str.replace_all")) {
                try arity(values, 3);
                const s = try getString(values[0]);
                const sub = try getString(values[1]);
                const dst = try getString(values[2]);
                var out: std.ArrayList(u8) = .empty;
                var pos: usize = 0;
                if (sub.len == 0 and eq(u8, op, "str.replace_all")) return values[0];
                while (std.mem.indexOf(u8, s[pos..], sub)) |i| {
                    try out.appendSlice(self.allocator, s[pos .. pos + i]);
                    try out.appendSlice(self.allocator, dst);
                    pos += i + sub.len;
                    if (eq(u8, op, "str.replace") or sub.len == 0) break;
                }
                try out.appendSlice(self.allocator, s[pos..]);
                return .{ .string = out.items };
            }
            if (eq(u8, op, "str.to_int")) {
                try arity(values, 1);
                const s = try getString(values[0]);
                if (s.len == 0) return self.integer(-1);
                for (s) |c| if (c < '0' or c > '9') return self.integer(-1);
                const n = rat.BigInt.parseDecimal(self.allocator, s) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.InvalidNumber => return self.integer(-1),
                };
                return .{ .number = .{ .value = .{ .num = n, .den = .one } } };
            }
            if (eq(u8, op, "str.from_int")) {
                try arity(values, 1);
                const n = try getInt(values[0]);
                return .{ .string = if (n.isNeg()) "" else try n.toString(self.allocator) };
            }
            if (eq(u8, op, "str.to_re")) {
                try arity(values, 1);
                return .{ .regex = try (try self.re()).reLiteral(try getString(values[0])) };
            }
            if (eq(u8, op, "str.in_re")) {
                try arity(values, 2);
                if (values[1] != .regex) return error.TypeMismatch;
                return .{ .bool_ = try (try self.re()).matches(values[1].regex, try getString(values[0])) };
            }
            const arena = try self.re();
            if (eq(u8, op, "re.range")) {
                try arity(values, 2);
                const a = try getString(values[0]);
                const b = try getString(values[1]);
                if (a.len != 1 or b.len != 1) return .{ .regex = arena.reNone() };
                return .{ .regex = try arena.reRange(a[0], b[0]) };
            }
            for (values) |v| if (v != .regex) return error.TypeMismatch;
            if (eq(u8, op, "re.*") or eq(u8, op, "re.+") or eq(u8, op, "re.opt") or eq(u8, op, "re.comp")) {
                try arity(values, 1);
                const a = values[0].regex;
                return .{ .regex = if (eq(u8, op, "re.*")) try arena.reStar(a) else if (eq(u8, op, "re.+")) try arena.rePlus(a) else if (eq(u8, op, "re.opt")) try arena.reOpt(a) else try arena.reComp(a) };
            }
            if (values.len < 2) return error.ArityMismatch;
            var result = values[0].regex;
            for (values[1..]) |v| {
                result = if (eq(u8, op, "re.++")) try arena.reConcat(result, v.regex) else if (eq(u8, op, "re.union")) try arena.reUnion(result, v.regex) else if (eq(u8, op, "re.inter")) try arena.reInter(result, v.regex) else if (eq(u8, op, "re.diff")) try arena.reDiff(result, v.regex) else return error.UnsupportedTerm;
            }
            return .{ .regex = result };
        }

        pub fn rmValue(self: *Self, id: fp.FpRmId) Error!fp.RoundingMode {
            return switch (self.runner.fp_engine.rm_nodes.items[id]) {
                .concrete => |v| v,
                .symbolic_var => |v| blk: {
                    if (self.runner.last_fp_rm_vals) |values| if (v.var_idx < values.len) break :blk values[v.var_idx];
                    if (v.cached_bv) |b| {
                        const code = try self.reader.getBvValue(b);
                        if (code <= 4) break :blk @enumFromInt(@as(u8, @intCast(code)));
                    }
                    break :blk .rne;
                },
            };
        }

        pub fn fpNode(self: *Self, id: fp.FpNodeId, depth: usize) Error!u64 {
            if (depth > 512) return error.UnsupportedTerm;
            if (self.runner.last_fp_node_vals) |values| if (id < values.len) return values[id];
            const nd = self.runner.fp_engine.nodes.items[id];
            if (nd.cached_fp) |v| return self.reader.getBvValue(v.bits);
            return switch (nd.op) {
                .const_ => |v| v,
                .var_ => nd.fmt.info().pos_zero,
                .neg => |a| SF.neg(nd.fmt, try self.fpNode(a, depth + 1)),
                .abs => |a| SF.abs(nd.fmt, try self.fpNode(a, depth + 1)),
                .add => |p| SF.addRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1)),
                .sub => |p| SF.subRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1)),
                .mul => |p| SF.mulRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1)),
                .div => |p| SF.divRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1)),
                .fma => |p| SF.fmaRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1), try self.fpNode(p.c, depth + 1)),
                .sqrt => |p| SF.sqrtRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1)),
                .round_to_integral => |p| SF.roundToIntegralRm(try self.rmValue(p.rm), nd.fmt, try self.fpNode(p.a, depth + 1)),
                .min_num => |p| SF.minNum(nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1)),
                .max_num => |p| SF.maxNum(nd.fmt, try self.fpNode(p.a, depth + 1), try self.fpNode(p.b, depth + 1)),
                .cast => |p| SF.castRm(try self.rmValue(p.rm), self.runner.fp_engine.nodes.items[p.src].fmt, try self.fpNode(p.src, depth + 1), nd.fmt),
                .cast_satfinite => |p| SF.castRmPolicy(try self.rmValue(p.rm), self.runner.fp_engine.nodes.items[p.src].fmt, try self.fpNode(p.src, depth + 1), nd.fmt, .satfinite),
                .bv_bits => |b| try self.reader.getBvValue(b),
                .bv_conv => |p| blk: {
                    const bits = try self.reader.getBvValue(p.src_bv);
                    const mode = try self.rmValue(p.rm);
                    const policy: fp.OverflowPolicy = if (p.satfinite) .satfinite else .ieee_or_nan;
                    break :blk if (p.is_signed) SF.fromSignedIntRmPolicy(mode, nd.fmt, bp.sext128(bits, p.src_bv.width), policy) else SF.fromUnsignedIntRmPolicy(mode, nd.fmt, bits, policy);
                },
            };
        }

        fn floatOp(_: *Self, op: []const u8, values: []const Value) Error!Value {
            if (eq(u8, op, "fp")) {
                try arity(values, 3);
                const s = try getBits(values[0]);
                const e = try getBits(values[1]);
                const f = try getBits(values[2]);
                if (s.width != 1) return error.TypeMismatch;
                const fmt = fp.FpFormat.fromEbSb(e.width, @as(u32, f.width) + 1) orelse return error.UnsupportedTerm;
                return .{ .fp = .{ .fmt = fmt, .value = SF.packRaw(fmt, @intCast(s.value), @intCast(e.value), @intCast(f.value)) } };
            }
            if (values.len == 0) return error.ArityMismatch;
            const with_rm = values[0] == .rounding_mode;
            const start: usize = if (with_rm) 1 else 0;
            if (values.len <= start or values[start] != .fp) return error.TypeMismatch;
            const mode: fp.RoundingMode = if (with_rm) values[0].rounding_mode else .rne;
            const a = values[start].fp;
            for (values[start..]) |v| if (v != .fp or v.fp.fmt != a.fmt) return error.TypeMismatch;
            if (std.mem.startsWith(u8, op, "fp.is")) {
                try arity(values, 1);
                const nan = SF.isNaN(a.fmt, a.value);
                const inf = SF.isInf(a.fmt, a.value);
                const zero = SF.isZero(a.fmt, a.value);
                const sub = SF.isSubnormal(a.fmt, a.value);
                return .{ .bool_ = if (eq(u8, op, "fp.isNaN")) nan else if (eq(u8, op, "fp.isInfinite")) inf else if (eq(u8, op, "fp.isZero")) zero else if (eq(u8, op, "fp.isSubnormal")) sub else if (eq(u8, op, "fp.isNormal")) !nan and !inf and !zero and !sub else if (eq(u8, op, "fp.isNegative")) !nan and SF.signBit(a.fmt, a.value) == 1 else if (eq(u8, op, "fp.isPositive")) !nan and SF.signBit(a.fmt, a.value) == 0 else return error.UnsupportedTerm };
            }
            if (eq(u8, op, "fp.to_ieee_bv")) {
                try arity(values, 1);
                return .{ .bv = .{ .width = a.fmt.info().width, .value = a.value } };
            }
            if (eq(u8, op, "fp.neg") or eq(u8, op, "fp.abs")) {
                try arity(values, 1);
                return .{ .fp = .{ .fmt = a.fmt, .value = if (eq(u8, op, "fp.neg")) SF.neg(a.fmt, a.value) else SF.abs(a.fmt, a.value) } };
            }
            if (eq(u8, op, "fp.sqrt") or eq(u8, op, "fp.roundToIntegral")) {
                try arity(values, 2);
                if (!with_rm) return error.TypeMismatch;
                return .{ .fp = .{ .fmt = a.fmt, .value = if (eq(u8, op, "fp.sqrt")) SF.sqrtRm(mode, a.fmt, a.value) else SF.roundToIntegralRm(mode, a.fmt, a.value) } };
            }
            if (eq(u8, op, "fp.fma")) {
                try arity(values, 4);
                if (!with_rm) return error.TypeMismatch;
                return .{ .fp = .{ .fmt = a.fmt, .value = SF.fmaRm(mode, a.fmt, a.value, values[2].fp.value, values[3].fp.value) } };
            }
            if (!with_rm and (eq(u8, op, "fp.eq") or eq(u8, op, "fp.lt") or eq(u8, op, "fp.leq") or eq(u8, op, "fp.gt") or eq(u8, op, "fp.geq"))) {
                if (values.len < 2) return error.ArityMismatch;
                var result = true;
                for (values[0 .. values.len - 1], values[1..]) |left, right| {
                    const x = left.fp.value;
                    const y = right.fp.value;
                    result = result and (if (eq(u8, op, "fp.eq")) SF.ieeeEq(a.fmt, x, y) else if (eq(u8, op, "fp.lt")) SF.lt(a.fmt, x, y) else if (eq(u8, op, "fp.leq")) SF.le(a.fmt, x, y) else if (eq(u8, op, "fp.gt")) SF.lt(a.fmt, y, x) else SF.le(a.fmt, y, x));
                }
                return .{ .bool_ = result };
            }
            try arity(values, start + 2);
            const b = values[start + 1].fp;
            if (!with_rm) {
                if (eq(u8, op, "fp.min")) return .{ .fp = .{ .fmt = a.fmt, .value = SF.minNum(a.fmt, a.value, b.value) } };
                if (eq(u8, op, "fp.max")) return .{ .fp = .{ .fmt = a.fmt, .value = SF.maxNum(a.fmt, a.value, b.value) } };
                return error.UnsupportedTerm;
            }
            const raw = if (eq(u8, op, "fp.add")) SF.addRm(mode, a.fmt, a.value, b.value) else if (eq(u8, op, "fp.sub")) SF.subRm(mode, a.fmt, a.value, b.value) else if (eq(u8, op, "fp.mul")) SF.mulRm(mode, a.fmt, a.value, b.value) else if (eq(u8, op, "fp.div")) SF.divRm(mode, a.fmt, a.value, b.value) else return error.UnsupportedTerm;
            return .{ .fp = .{ .fmt = a.fmt, .value = raw } };
        }

        fn indexedFp(self: *Self, op: []const u8, idx: []const SExpr, values: []const Value) Error!Value {
            if (idx.len != 4) return error.ParseError;
            const fmt = fp.FpFormat.fromEbSb(try index(idx[2]), try index(idx[3])) orelse return error.UnsupportedTerm;
            if (values.len == 1 and eq(u8, op, "to_fp")) {
                const b = try getBits(values[0]);
                if (b.width != fmt.info().width) return error.WidthMismatch;
                return .{ .fp = .{ .fmt = fmt, .value = @intCast(b.value) } };
            }
            try arity(values, 2);
            if (values[0] != .rounding_mode) return error.TypeMismatch;
            const mode = values[0].rounding_mode;
            const policy: fp.OverflowPolicy = if (eq(u8, op, "to_fp_satfinite") or eq(u8, op, "to_fp_sat") or eq(u8, op, "to_fp_unsigned_sat")) .satfinite else .ieee_or_nan;
            const raw = switch (values[1]) {
                .fp => |f| SF.castRmPolicy(mode, f.fmt, f.value, fmt, policy),
                .bv => |b| if (eq(u8, op, "to_fp_unsigned") or eq(u8, op, "to_fp_unsigned_sat")) SF.fromUnsignedIntRmPolicy(mode, fmt, b.value, policy) else SF.fromSignedIntRmPolicy(mode, fmt, bp.sext128(b.value, b.width), policy),
                .number => |n| try Runner.roundBigRatToFp(self.allocator, mode, fmt, &n.value, policy == .satfinite),
                else => return error.TypeMismatch,
            };
            return .{ .fp = .{ .fmt = fmt, .value = raw } };
        }

        pub fn toMbqi(self: *Self, value: Value, sort: mbqi.MbqiSort) Error!mbqi.MbqiVal {
            return switch (sort) {
                .bool_ => .{ .bool_ = try getBool(value) },
                .int => .{ .int = try smallInt(try getInt(value)) },
                .bv => |w| blk: {
                    const b = try getBits(value);
                    if (w != b.width or w > 64) return error.TypeMismatch;
                    break :blk .{ .bv = .{ .width = w, .val = @intCast(b.value) } };
                },
                .uninterpreted => |sid| blk: {
                    if (value != .uf or value.uf.sort_id != sid) return error.TypeMismatch;
                    if (self.runner.smt.mbqi.getSortUniverse(sid)) |universe| {
                        for (universe, 0..) |rep, i| if (rep == value.uf.rep) break :blk .{ .uf_code = .{ .sort_id = sid, .code = @intCast(i) } };
                    }
                    break :blk .{ .uf_code = .{ .sort_id = sid, .code = 0 } };
                },
            };
        }
        fn fromMbqi(self: *Self, value: mbqi.MbqiVal, sort: Sort) Error!Value {
            return switch (value) {
                .bool_ => |b| .{ .bool_ = b },
                .int => |n| self.integer(n),
                .bv => |b| .{ .bv = .{ .width = b.width, .value = b.val } },
                .uf_code => |v| blk: {
                    var rep = v.code;
                    if (self.runner.smt.mbqi.getSortUniverse(v.sort_id)) |universe| if (v.code < universe.len) {
                        rep = universe[v.code];
                    };
                    break :blk .{ .uf = .{ .sort_id = sort.uninterpreted, .rep = rep } };
                },
            };
        }
    };
}
