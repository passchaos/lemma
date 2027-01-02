const std = @import("std");
const Allocator = std.mem.Allocator;
const proof = @import("proof.zig");

pub const Error = Allocator.Error || error{
    InvalidFormat,
    UnexpectedEof,
};

pub const binary_magic = "LMPRF005";
pub const text_header = "LEMMA-PROOF-V5";

/// Self-contained owned `(Problem, ProofCertificate)` bundle produced by deserialization
/// or `SmtSolver.buildProof`, with single-call `verify()` and `deinit()`.
pub const OwnedProofBundle = struct {
    allocator: Allocator,
    inequalities: []proof.LinearConstraint = &.{},
    divisibilities: []proof.DivConstraint = &.{},
    aux_var_base: u32 = 0,
    equalities: []proof.EqPair = &.{},
    disequality: ?proof.EqPair = null,
    app_nodes: []proof.AppNode = &.{},
    clauses: [][]u32 = &.{},
    smt_euf_atoms: []proof.SmtEufAtom = &.{},
    smt_lia_atoms: []proof.SmtLiaAtom = &.{},
    smt_shared_ints: []proof.SmtSharedInt = &.{},
    cert: proof.ProofCertificate,

    pub fn deinit(self: *OwnedProofBundle) void {
        const a = self.allocator;
        for (self.inequalities) |c| a.free(c.terms);
        if (self.inequalities.len > 0) a.free(self.inequalities);
        for (self.divisibilities) |d| a.free(d.terms);
        if (self.divisibilities.len > 0) a.free(self.divisibilities);
        if (self.equalities.len > 0) a.free(self.equalities);
        for (self.app_nodes) |n| a.free(n.args);
        if (self.app_nodes.len > 0) a.free(self.app_nodes);
        for (self.clauses) |c| a.free(c);
        if (self.clauses.len > 0) a.free(self.clauses);
        if (self.smt_euf_atoms.len > 0) a.free(self.smt_euf_atoms);
        for (self.smt_lia_atoms) |la| a.free(la.terms);
        if (self.smt_lia_atoms.len > 0) a.free(self.smt_lia_atoms);
        if (self.smt_shared_ints.len > 0) a.free(self.smt_shared_ints);
        self.cert.deinit(a);
    }

    pub fn asProblem(self: *const OwnedProofBundle) proof.Problem {
        // Cast `[][]u32` safely via `clausesView`? Wait: in Zig `[]const []const u32` has the exact same layout as `[][]u32`?
        // Avoid `@ptrCast` by building/storing `clause_views` or checking layout: actually `[]u32` and `[]const u32` have identical ABI (`ptr + len`),
        // and even cleaner: store `clauses: []const []const u32` directly!
        return .{
            .inequalities = self.inequalities,
            .divisibilities = self.divisibilities,
            .aux_var_base = self.aux_var_base,
            .equalities = self.equalities,
            .disequality = self.disequality,
            .app_nodes = self.app_nodes,
            .clauses = @ptrCast(self.clauses),
            .smt_euf_atoms = self.smt_euf_atoms,
            .smt_lia_atoms = self.smt_lia_atoms,
            .smt_shared_ints = self.smt_shared_ints,
        };
    }

    pub fn verify(self: *const OwnedProofBundle) bool {
        return proof.ProofChecker.verify(self.allocator, self.asProblem(), self.cert);
    }

    pub fn verifyChecked(self: *const OwnedProofBundle) Allocator.Error!bool {
        return proof.ProofChecker.verifyChecked(self.allocator, self.asProblem(), self.cert);
    }
};

// ===========================================================================
// Deep Clone Helpers for `PresburgerNode` and `ProofCertificate`
// ===========================================================================

pub fn cloneWeights(allocator: Allocator, src: []const proof.FarkasWeight) Allocator.Error![]proof.FarkasWeight {
    return allocator.dupe(proof.FarkasWeight, src);
}

pub fn cloneCuttingSteps(allocator: Allocator, src: []const proof.CuttingPlaneStep) Allocator.Error![]proof.CuttingPlaneStep {
    const out = try allocator.alloc(proof.CuttingPlaneStep, src.len);
    var built: usize = 0;
    errdefer {
        for (out[0..built]) |st| if (st == .farkas_combine) allocator.free(st.farkas_combine);
        allocator.free(out);
    }
    for (src, 0..) |st, i| {
        out[i] = switch (st) {
            .farkas_combine => |w| .{ .farkas_combine = try cloneWeights(allocator, w) },
            .cg_round => |cg| .{ .cg_round = cg },
        };
        built = i + 1;
    }
    return out;
}

pub fn clonePresburgerNode(allocator: Allocator, node: *const proof.PresburgerNode) Allocator.Error!proof.PresburgerNode {
    return switch (node.*) {
        .farkas => |w| .{ .farkas = try cloneWeights(allocator, w) },
        .div_direct => |idx| .{ .div_direct = idx },
        .steps => |s| .{ .steps = .{ .derived = try cloneCuttingSteps(allocator, s.derived), .final_idx = s.final_idx } },
        .with_cuts => |wc| blk: {
            const derived = try cloneCuttingSteps(allocator, wc.derived);
            errdefer {
                for (derived) |st| if (st == .farkas_combine) allocator.free(st.farkas_combine);
                allocator.free(derived);
            }
            const child_ptr = try allocator.create(proof.PresburgerNode);
            errdefer allocator.destroy(child_ptr);
            child_ptr.* = try clonePresburgerNode(allocator, wc.child);
            break :blk .{ .with_cuts = .{ .derived = derived, .child = child_ptr } };
        },
        .branch_split => |b| blk: {
            const left_ptr = try allocator.create(proof.PresburgerNode);
            errdefer allocator.destroy(left_ptr);
            left_ptr.* = try clonePresburgerNode(allocator, b.left);
            errdefer left_ptr.deinit(allocator);
            const right_ptr = try allocator.create(proof.PresburgerNode);
            errdefer allocator.destroy(right_ptr);
            right_ptr.* = try clonePresburgerNode(allocator, b.right);
            break :blk .{ .branch_split = .{ .var_id = b.var_id, .split_val = b.split_val, .left = left_ptr, .right = right_ptr } };
        },
    };
}

// ===========================================================================
// Binary Serialization & Deserialization (`serializeBinary` / `deserializeBinary`)
// ===========================================================================

const BinWriter = struct {
    allocator: Allocator,
    buf: std.ArrayList(u8) = .empty,

    fn writeU8(self: *BinWriter, v: u8) Allocator.Error!void {
        try self.buf.append(self.allocator, v);
    }

    fn writeU32(self: *BinWriter, v: u32) Allocator.Error!void {
        var b: [4]u8 = undefined;
        std.mem.writeInt(u32, &b, v, .little);
        try self.buf.appendSlice(self.allocator, &b);
    }

    fn writeI128(self: *BinWriter, v: i128) Allocator.Error!void {
        var b: [16]u8 = undefined;
        std.mem.writeInt(i128, &b, v, .little);
        try self.buf.appendSlice(self.allocator, &b);
    }

    fn writeU32Slice(self: *BinWriter, s: []const u32) Allocator.Error!void {
        try self.writeU32(@intCast(s.len));
        for (s) |x| try self.writeU32(x);
    }

    fn writeTerms(self: *BinWriter, terms: []const proof.Term) Allocator.Error!void {
        try self.writeU32(@intCast(terms.len));
        for (terms) |t| {
            try self.writeU32(t.var_id);
            try self.writeI128(t.coeff);
        }
    }

    fn writeWeights(self: *BinWriter, weights: []const proof.FarkasWeight) Allocator.Error!void {
        try self.writeU32(@intCast(weights.len));
        for (weights) |fw| {
            try self.writeU32(fw.constraint_idx);
            try self.writeI128(fw.weight);
        }
    }

    fn writeCuttingSteps(self: *BinWriter, steps: []const proof.CuttingPlaneStep) Allocator.Error!void {
        try self.writeU32(@intCast(steps.len));
        for (steps) |st| switch (st) {
            .farkas_combine => |w| {
                try self.writeU8(0);
                try self.writeWeights(w);
            },
            .cg_round => |cg| {
                try self.writeU8(1);
                try self.writeU32(cg.source_idx);
                try self.writeI128(cg.divisor);
            },
        };
    }

    fn writePresburger(self: *BinWriter, node: *const proof.PresburgerNode) Allocator.Error!void {
        switch (node.*) {
            .farkas => |w| {
                try self.writeU8(0);
                try self.writeWeights(w);
            },
            .div_direct => |idx| {
                try self.writeU8(1);
                try self.writeU32(idx);
            },
            .steps => |s| {
                try self.writeU8(2);
                try self.writeCuttingSteps(s.derived);
                try self.writeU32(s.final_idx);
            },
            .with_cuts => |wc| {
                try self.writeU8(3);
                try self.writeCuttingSteps(wc.derived);
                try self.writePresburger(wc.child);
            },
            .branch_split => |b| {
                try self.writeU8(4);
                try self.writeU32(b.var_id);
                try self.writeI128(b.split_val);
                try self.writePresburger(b.left);
                try self.writePresburger(b.right);
            },
        }
    }

    fn writeCongruence(self: *BinWriter, cert: proof.CongruenceCert) Allocator.Error!void {
        try self.writeU32(@intCast(cert.steps.len));
        for (cert.steps) |st| switch (st) {
            .assume_eq => |idx| {
                try self.writeU8(0);
                try self.writeU32(idx);
            },
            .refl => |n| {
                try self.writeU8(1);
                try self.writeU32(n);
            },
            .symm => |s| {
                try self.writeU8(2);
                try self.writeU32(s);
            },
            .trans => |t| {
                try self.writeU8(3);
                try self.writeU32(t.left_step);
                try self.writeU32(t.right_step);
            },
            .cong => |cg| {
                try self.writeU8(4);
                try self.writeU32(cg.lhs_node);
                try self.writeU32(cg.rhs_node);
                try self.writeU32Slice(cg.arg_steps);
            },
        };
    }
};

const BinReader = struct {
    allocator: Allocator,
    bytes: []const u8,
    pos: usize = 0,

    fn readU8(self: *BinReader) Error!u8 {
        if (self.pos >= self.bytes.len) return error.UnexpectedEof;
        const v = self.bytes[self.pos];
        self.pos += 1;
        return v;
    }

    fn readU32(self: *BinReader) Error!u32 {
        if (self.pos + 4 > self.bytes.len) return error.UnexpectedEof;
        const v = std.mem.readInt(u32, self.bytes[self.pos..][0..4], .little);
        self.pos += 4;
        return v;
    }

    fn readI128(self: *BinReader) Error!i128 {
        if (self.pos + 16 > self.bytes.len) return error.UnexpectedEof;
        const v = std.mem.readInt(i128, self.bytes[self.pos..][0..16], .little);
        self.pos += 16;
        return v;
    }

    fn readU32Slice(self: *BinReader) Error![]u32 {
        const len = try self.readU32();
        if (len > (self.bytes.len - self.pos) / 4) return error.UnexpectedEof;
        const out = try self.allocator.alloc(u32, len);
        errdefer self.allocator.free(out);
        for (0..len) |i| out[i] = try self.readU32();
        return out;
    }

    fn readTerms(self: *BinReader) Error![]proof.Term {
        const len = try self.readU32();
        if (len > (self.bytes.len - self.pos) / 20) return error.UnexpectedEof;
        const out = try self.allocator.alloc(proof.Term, len);
        errdefer self.allocator.free(out);
        for (0..len) |i| {
            out[i] = .{ .var_id = try self.readU32(), .coeff = try self.readI128() };
        }
        return out;
    }

    fn readWeights(self: *BinReader) Error![]proof.FarkasWeight {
        const len = try self.readU32();
        if (len > (self.bytes.len - self.pos) / 20) return error.UnexpectedEof;
        const out = try self.allocator.alloc(proof.FarkasWeight, len);
        errdefer self.allocator.free(out);
        for (0..len) |i| {
            out[i] = .{ .constraint_idx = try self.readU32(), .weight = try self.readI128() };
        }
        return out;
    }

    fn readCuttingSteps(self: *BinReader) Error![]proof.CuttingPlaneStep {
        const len = try self.readU32();
        if (len > self.bytes.len - self.pos) return error.UnexpectedEof;
        const out = try self.allocator.alloc(proof.CuttingPlaneStep, len);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |st| if (st == .farkas_combine) self.allocator.free(st.farkas_combine);
            self.allocator.free(out);
        }
        for (0..len) |i| {
            const tag = try self.readU8();
            out[i] = switch (tag) {
                0 => .{ .farkas_combine = try self.readWeights() },
                1 => .{ .cg_round = .{ .source_idx = try self.readU32(), .divisor = try self.readI128() } },
                else => return error.InvalidFormat,
            };
            built = i + 1;
        }
        return out;
    }

    fn readPresburger(self: *BinReader, depth: u32) Error!proof.PresburgerNode {
        if (depth > 256) return error.InvalidFormat;
        const tag = try self.readU8();
        return switch (tag) {
            0 => .{ .farkas = try self.readWeights() },
            1 => .{ .div_direct = try self.readU32() },
            2 => blk: {
                const derived = try self.readCuttingSteps();
                errdefer {
                    for (derived) |st| if (st == .farkas_combine) self.allocator.free(st.farkas_combine);
                    self.allocator.free(derived);
                }
                const final_idx = try self.readU32();
                break :blk .{ .steps = .{ .derived = derived, .final_idx = final_idx } };
            },
            3 => blk: {
                const derived = try self.readCuttingSteps();
                errdefer {
                    for (derived) |st| if (st == .farkas_combine) self.allocator.free(st.farkas_combine);
                    self.allocator.free(derived);
                }
                const child = try self.allocator.create(proof.PresburgerNode);
                errdefer self.allocator.destroy(child);
                child.* = try self.readPresburger(depth + 1);
                break :blk .{ .with_cuts = .{ .derived = derived, .child = child } };
            },
            4 => blk: {
                const vid = try self.readU32();
                const sval = try self.readI128();
                const left = try self.allocator.create(proof.PresburgerNode);
                errdefer self.allocator.destroy(left);
                left.* = try self.readPresburger(depth + 1);
                errdefer left.deinit(self.allocator);
                const right = try self.allocator.create(proof.PresburgerNode);
                errdefer self.allocator.destroy(right);
                right.* = try self.readPresburger(depth + 1);
                break :blk .{ .branch_split = .{ .var_id = vid, .split_val = sval, .left = left, .right = right } };
            },
            else => error.InvalidFormat,
        };
    }

    fn readCongruence(self: *BinReader) Error!proof.CongruenceCert {
        const len = try self.readU32();
        if (len > self.bytes.len - self.pos) return error.UnexpectedEof;
        const steps = try self.allocator.alloc(proof.CongruenceStep, len);
        var built: usize = 0;
        errdefer {
            for (steps[0..built]) |st| if (st == .cong) self.allocator.free(st.cong.arg_steps);
            self.allocator.free(steps);
        }
        for (0..len) |i| {
            const tag = try self.readU8();
            steps[i] = switch (tag) {
                0 => .{ .assume_eq = try self.readU32() },
                1 => .{ .refl = try self.readU32() },
                2 => .{ .symm = try self.readU32() },
                3 => .{ .trans = .{ .left_step = try self.readU32(), .right_step = try self.readU32() } },
                4 => .{ .cong = .{ .lhs_node = try self.readU32(), .rhs_node = try self.readU32(), .arg_steps = try self.readU32Slice() } },
                else => return error.InvalidFormat,
            };
            built = i + 1;
        }
        return .{ .steps = steps };
    }
};

/// Serializes any `(Problem, ProofCertificate)` pair into a deterministic self-contained binary artifact.
pub fn serializeBinary(allocator: Allocator, problem: proof.Problem, cert: proof.ProofCertificate) Allocator.Error![]u8 {
    var w: BinWriter = .{ .allocator = allocator };
    errdefer w.buf.deinit(allocator);

    try w.buf.appendSlice(allocator, binary_magic);

    // 1. Problem fields
    try w.writeU32(@intCast(problem.inequalities.len));
    for (problem.inequalities) |iq| {
        try w.writeTerms(iq.terms);
        try w.writeI128(iq.rhs);
    }
    try w.writeU32(@intCast(problem.divisibilities.len));
    for (problem.divisibilities) |dv| {
        try w.writeTerms(dv.terms);
        try w.writeI128(dv.constant);
        try w.writeI128(dv.divisor);
    }
    try w.writeU32(problem.aux_var_base);
    try w.writeU32(@intCast(problem.equalities.len));
    for (problem.equalities) |eq| {
        try w.writeU32(eq.lhs);
        try w.writeU32(eq.rhs);
    }
    if (problem.disequality) |dq| {
        try w.writeU8(1);
        try w.writeU32(dq.lhs);
        try w.writeU32(dq.rhs);
    } else {
        try w.writeU8(0);
    }
    try w.writeU32(@intCast(problem.app_nodes.len));
    for (problem.app_nodes) |an| {
        try w.writeU32(an.func_id);
        try w.writeU32Slice(an.args);
    }
    try w.writeU32(@intCast(problem.clauses.len));
    for (problem.clauses) |cl| try w.writeU32Slice(cl);

    try w.writeU32(@intCast(problem.smt_euf_atoms.len));
    for (problem.smt_euf_atoms) |ea| {
        try w.writeU32(ea.sat_var);
        try w.writeU32(ea.lhs);
        try w.writeU32(ea.rhs);
    }
    try w.writeU32(@intCast(problem.smt_lia_atoms.len));
    for (problem.smt_lia_atoms) |la| {
        try w.writeU32(la.sat_var);
        try w.writeTerms(la.terms);
        try w.writeI128(la.rhs);
    }
    try w.writeU32(@intCast(problem.smt_shared_ints.len));
    for (problem.smt_shared_ints) |si| {
        try w.writeU32(si.euf_term);
        try w.writeU32(si.lia_var);
    }

    // 2. Certificate
    switch (cert) {
        .farkas => |f| {
            try w.writeU8(0);
            try w.writeWeights(f.multipliers);
        },
        .presburger => |*p| {
            try w.writeU8(1);
            try w.writePresburger(p);
        },
        .interval => |iv| {
            try w.writeU8(2);
            switch (iv) {
                .empty_bounds => |eb| {
                    try w.writeU8(0);
                    try w.writeU32(eb.var_id);
                    try w.writeU32(eb.lo_constraint_idx);
                    try w.writeU32(eb.hi_constraint_idx);
                },
                .bounds_mod_conflict => |bm| {
                    try w.writeU8(1);
                    try w.writeU32(bm.var_id);
                    try w.writeU32(bm.lo_constraint_idx);
                    try w.writeU32(bm.hi_constraint_idx);
                    try w.writeU32(bm.div_idx);
                },
                .mod_mod_conflict => |mm| {
                    try w.writeU8(2);
                    try w.writeU32(mm.var_id);
                    try w.writeU32(mm.div_a_idx);
                    try w.writeU32(mm.div_b_idx);
                },
            }
        },
        .congruence => |cg| {
            try w.writeU8(3);
            try w.writeCongruence(cg);
        },
        .rup => |r| {
            try w.writeU8(4);
            try w.writeU32(@intCast(r.steps.len));
            for (r.steps) |st| switch (st) {
                .add => |l| {
                    try w.writeU8(0);
                    try w.writeU32Slice(l);
                },
                .delete => |l| {
                    try w.writeU8(1);
                    try w.writeU32Slice(l);
                },
            };
        },
        .smt => |s| {
            try w.writeU8(5);
            try w.writeU32(@intCast(s.steps.len));
            for (s.steps) |st| switch (st) {
                .rup_add => |l| {
                    try w.writeU8(0);
                    try w.writeU32Slice(l);
                },
                .rup_del => |l| {
                    try w.writeU8(1);
                    try w.writeU32Slice(l);
                },
                .euf_lemma => |el| {
                    try w.writeU8(2);
                    try w.writeU32Slice(el.clause);
                    try w.writeCongruence(el.cert);
                },
                .lia_lemma => |ll| {
                    try w.writeU8(3);
                    try w.writeU32Slice(ll.clause);
                    try w.writePresburger(&ll.cert);
                },
                .no_bridge => |nb| {
                    try w.writeU8(4);
                    try w.writeU32(nb.eq_var);
                    try w.writeU32(nb.le_var);
                    try w.writeU32(nb.ge_var);
                },
            };
        },
    }

    return w.buf.toOwnedSlice(allocator);
}

/// Deserializes a binary artifact produced by `serializeBinary` into an `OwnedProofBundle`.
pub fn deserializeBinary(allocator: Allocator, bytes: []const u8) Error!OwnedProofBundle {
    if (bytes.len < binary_magic.len or !std.mem.eql(u8, bytes[0..binary_magic.len], binary_magic)) {
        return error.InvalidFormat;
    }
    var r: BinReader = .{ .allocator = allocator, .bytes = bytes, .pos = binary_magic.len };

    var bundle: OwnedProofBundle = .{
        .allocator = allocator,
        .cert = .{ .interval = .{ .empty_bounds = .{ .var_id = 0, .lo_constraint_idx = 0, .hi_constraint_idx = 0 } } },
    };
    errdefer bundle.deinit();

    // 1. Inequalities
    const n_ineq = try r.readU32();
    if (n_ineq > 0) {
        if (n_ineq > (bytes.len - r.pos) / 20) return error.UnexpectedEof;
        const ineqs = try allocator.alloc(proof.LinearConstraint, n_ineq);
        var built: usize = 0;
        errdefer {
            for (ineqs[0..built]) |iq| allocator.free(iq.terms);
            allocator.free(ineqs);
        }
        for (0..n_ineq) |i| {
            const terms = try r.readTerms();
            errdefer allocator.free(terms);
            const rhs = try r.readI128();
            ineqs[i] = .{ .terms = terms, .rhs = rhs };
            built = i + 1;
        }
        bundle.inequalities = ineqs;
    }

    // 2. Divisibilities
    const n_div = try r.readU32();
    if (n_div > 0) {
        if (n_div > (bytes.len - r.pos) / 36) return error.UnexpectedEof;
        const divs = try allocator.alloc(proof.DivConstraint, n_div);
        var built: usize = 0;
        errdefer {
            for (divs[0..built]) |dv| allocator.free(dv.terms);
            allocator.free(divs);
        }
        for (0..n_div) |i| {
            const terms = try r.readTerms();
            errdefer allocator.free(terms);
            const c = try r.readI128();
            const d = try r.readI128();
            divs[i] = .{ .terms = terms, .constant = c, .divisor = d };
            built = i + 1;
        }
        bundle.divisibilities = divs;
    }

    bundle.aux_var_base = try r.readU32();

    // 3. Equalities & disequality
    const n_eq = try r.readU32();
    if (n_eq > 0) {
        if (n_eq > (bytes.len - r.pos) / 8) return error.UnexpectedEof;
        const eqs = try allocator.alloc(proof.EqPair, n_eq);
        errdefer allocator.free(eqs);
        for (0..n_eq) |i| eqs[i] = .{ .lhs = try r.readU32(), .rhs = try r.readU32() };
        bundle.equalities = eqs;
    }
    const has_dq = try r.readU8();
    if (has_dq == 1) {
        bundle.disequality = .{ .lhs = try r.readU32(), .rhs = try r.readU32() };
    } else if (has_dq != 0) return error.InvalidFormat;

    // 4. AppNodes
    const n_app = try r.readU32();
    if (n_app > 0) {
        if (n_app > (bytes.len - r.pos) / 8) return error.UnexpectedEof;
        const apps = try allocator.alloc(proof.AppNode, n_app);
        var built: usize = 0;
        errdefer {
            for (apps[0..built]) |an| allocator.free(an.args);
            allocator.free(apps);
        }
        for (0..n_app) |i| {
            const fid = try r.readU32();
            const args = try r.readU32Slice();
            apps[i] = .{ .func_id = fid, .args = args };
            built = i + 1;
        }
        bundle.app_nodes = apps;
    }

    // 5. Clauses
    const n_cl = try r.readU32();
    if (n_cl > 0) {
        if (n_cl > (bytes.len - r.pos) / 4) return error.UnexpectedEof;
        const cls = try allocator.alloc([]u32, n_cl);
        var built: usize = 0;
        errdefer {
            for (cls[0..built]) |cl| allocator.free(cl);
            allocator.free(cls);
        }
        for (0..n_cl) |i| {
            cls[i] = try r.readU32Slice();
            built = i + 1;
        }
        bundle.clauses = cls;
    }

    // 6. SMT Atom tables
    const n_ea = try r.readU32();
    if (n_ea > 0) {
        if (n_ea > (bytes.len - r.pos) / 12) return error.UnexpectedEof;
        const eas = try allocator.alloc(proof.SmtEufAtom, n_ea);
        errdefer allocator.free(eas);
        for (0..n_ea) |i| eas[i] = .{ .sat_var = try r.readU32(), .lhs = try r.readU32(), .rhs = try r.readU32() };
        bundle.smt_euf_atoms = eas;
    }
    const n_la = try r.readU32();
    if (n_la > 0) {
        if (n_la > (bytes.len - r.pos) / 24) return error.UnexpectedEof;
        const las = try allocator.alloc(proof.SmtLiaAtom, n_la);
        var built: usize = 0;
        errdefer {
            for (las[0..built]) |la| allocator.free(la.terms);
            allocator.free(las);
        }
        for (0..n_la) |i| {
            const sv = try r.readU32();
            const terms = try r.readTerms();
            errdefer allocator.free(terms);
            const rhs = try r.readI128();
            las[i] = .{ .sat_var = sv, .terms = terms, .rhs = rhs };
            built = i + 1;
        }
        bundle.smt_lia_atoms = las;
    }
    const n_si = try r.readU32();
    if (n_si > 0) {
        if (n_si > (bytes.len - r.pos) / 8) return error.UnexpectedEof;
        const sis = try allocator.alloc(proof.SmtSharedInt, n_si);
        errdefer allocator.free(sis);
        for (0..n_si) |i| sis[i] = .{ .euf_term = try r.readU32(), .lia_var = try r.readU32() };
        bundle.smt_shared_ints = sis;
    }

    // 7. Certificate
    const ctag = try r.readU8();
    bundle.cert = switch (ctag) {
        0 => .{ .farkas = .{ .multipliers = try r.readWeights() } },
        1 => .{ .presburger = try r.readPresburger(0) },
        2 => blk: {
            const itag = try r.readU8();
            const iv: proof.IntervalCert = switch (itag) {
                0 => .{ .empty_bounds = .{ .var_id = try r.readU32(), .lo_constraint_idx = try r.readU32(), .hi_constraint_idx = try r.readU32() } },
                1 => .{ .bounds_mod_conflict = .{ .var_id = try r.readU32(), .lo_constraint_idx = try r.readU32(), .hi_constraint_idx = try r.readU32(), .div_idx = try r.readU32() } },
                2 => .{ .mod_mod_conflict = .{ .var_id = try r.readU32(), .div_a_idx = try r.readU32(), .div_b_idx = try r.readU32() } },
                else => return error.InvalidFormat,
            };
            break :blk .{ .interval = iv };
        },
        3 => .{ .congruence = try r.readCongruence() },
        4 => blk: {
            const n_st = try r.readU32();
            if (n_st > bytes.len - r.pos) return error.UnexpectedEof;
            const steps = try allocator.alloc(proof.RupStep, n_st);
            var built: usize = 0;
            errdefer {
                for (steps[0..built]) |st| switch (st) {
                    .add, .delete => |l| allocator.free(l),
                };
                allocator.free(steps);
            }
            for (0..n_st) |i| {
                const stag = try r.readU8();
                steps[i] = switch (stag) {
                    0 => .{ .add = try r.readU32Slice() },
                    1 => .{ .delete = try r.readU32Slice() },
                    else => return error.InvalidFormat,
                };
                built = i + 1;
            }
            break :blk .{ .rup = .{ .steps = steps } };
        },
        5 => blk: {
            const n_st = try r.readU32();
            if (n_st > bytes.len - r.pos) return error.UnexpectedEof;
            const steps = try allocator.alloc(proof.SmtStep, n_st);
            var built: usize = 0;
            errdefer {
                for (steps[0..built]) |*st| st.deinit(allocator);
                allocator.free(steps);
            }
            for (0..n_st) |i| {
                const stag = try r.readU8();
                steps[i] = switch (stag) {
                    0 => .{ .rup_add = try r.readU32Slice() },
                    1 => .{ .rup_del = try r.readU32Slice() },
                    2 => e_blk: {
                        const cl = try r.readU32Slice();
                        errdefer allocator.free(cl);
                        const cg = try r.readCongruence();
                        break :e_blk .{ .euf_lemma = .{ .clause = cl, .cert = cg } };
                    },
                    3 => l_blk: {
                        const cl = try r.readU32Slice();
                        errdefer allocator.free(cl);
                        const pb = try r.readPresburger(0);
                        break :l_blk .{ .lia_lemma = .{ .clause = cl, .cert = pb } };
                    },
                    4 => .{ .no_bridge = .{ .eq_var = try r.readU32(), .le_var = try r.readU32(), .ge_var = try r.readU32() } },
                    else => return error.InvalidFormat,
                };
                built = i + 1;
            }
            break :blk .{ .smt = .{ .steps = steps } };
        },
        else => return error.InvalidFormat,
    };

    if (r.pos != bytes.len) return error.InvalidFormat;
    return bundle;
}

// ===========================================================================
// Human-Readable Text Proof Dump & Roundtrip (`serializeText` / `deserializeText`)
// ===========================================================================

fn appendFmt(allocator: Allocator, out: *std.ArrayList(u8), comptime fmt: []const u8, args: anytype) Allocator.Error!void {
    var stack_buf: [128]u8 = undefined;
    const s = std.fmt.bufPrint(&stack_buf, fmt, args) catch {
        const dyn = try std.fmt.allocPrint(allocator, fmt, args);
        defer allocator.free(dyn);
        try out.appendSlice(allocator, dyn);
        return;
    };
    try out.appendSlice(allocator, s);
}

/// Dumps a human-readable, auditable ASCII proof transcript (including step summary comments
/// + canonical hex payload) that roundtrips losslessly via `deserializeText`!
pub fn serializeText(allocator: Allocator, problem: proof.Problem, cert: proof.ProofCertificate) Allocator.Error![]u8 {
    const bin = try serializeBinary(allocator, problem, cert);
    defer allocator.free(bin);

    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(allocator);

    try out.appendSlice(allocator, text_header ++ "\n");
    try appendFmt(allocator, &out, "# kind: {s}\n", .{@tagName(cert)});
    try appendFmt(allocator, &out, "# clauses: {d} | ineqs: {d} | euf_atoms: {d} | lia_atoms: {d}\n", .{
        problem.clauses.len,
        problem.inequalities.len,
        problem.smt_euf_atoms.len,
        problem.smt_lia_atoms.len,
    });
    if (cert == .smt) {
        var n_rup: usize = 0;
        var n_euf: usize = 0;
        var n_lia: usize = 0;
        for (cert.smt.steps) |st| switch (st) {
            .rup_add, .rup_del => n_rup += 1,
            .euf_lemma => n_euf += 1,
            .lia_lemma => n_lia += 1,
            .no_bridge => {},
        };
        try appendFmt(allocator, &out, "# smt_steps: total={d} rup={d} euf_lemmas={d} lia_lemmas={d}\n", .{
            cert.smt.steps.len,
            n_rup,
            n_euf,
            n_lia,
        });
    }
    try out.appendSlice(allocator, "HEX ");
    const hex_chars = "0123456789abcdef";
    try out.ensureUnusedCapacity(allocator, bin.len * 2 + 1);
    for (bin) |b| {
        out.appendAssumeCapacity(hex_chars[b >> 4]);
        out.appendAssumeCapacity(hex_chars[b & 0x0f]);
    }
    try out.append(allocator, '\n');
    return out.toOwnedSlice(allocator);
}

fn hexNibble(c: u8) ?u8 {
    if (c >= '0' and c <= '9') return c - '0';
    if (c >= 'a' and c <= 'f') return c - 'a' + 10;
    if (c >= 'A' and c <= 'F') return c - 'A' + 10;
    return null;
}

/// Parses a text proof transcript produced by `serializeText` into an `OwnedProofBundle`.
pub fn deserializeText(allocator: Allocator, text: []const u8) Error!OwnedProofBundle {
    var lines = std.mem.splitScalar(u8, text, '\n');
    const first = std.mem.trim(u8, lines.next() orelse return error.InvalidFormat, " \t\r");
    if (!std.mem.eql(u8, first, text_header)) return error.InvalidFormat;

    while (lines.next()) |raw_line| {
        const line = std.mem.trim(u8, raw_line, " \t\r");
        if (line.len == 0 or line[0] == '#') continue;
        if (std.mem.startsWith(u8, line, "HEX ")) {
            const hex = std.mem.trim(u8, line[4..], " \t\r");
            if ((hex.len & 1) != 0) return error.InvalidFormat;
            const bin = try allocator.alloc(u8, hex.len / 2);
            defer allocator.free(bin);
            for (0..bin.len) |i| {
                const hi = hexNibble(hex[2 * i]) orelse return error.InvalidFormat;
                const lo = hexNibble(hex[2 * i + 1]) orelse return error.InvalidFormat;
                bin[i] = (hi << 4) | lo;
            }
            return deserializeBinary(allocator, bin);
        }
        return error.InvalidFormat;
    }
    return error.InvalidFormat;
}

// ===========================================================================
// Standard Alethe Proof Export & Verification (`serializeAlethe` / `deserializeAlethe`)
// ===========================================================================

pub const ProofFormat = enum(u8) {
    lmprf,
    text,
    alethe,

    pub fn parse(raw: []const u8) ?ProofFormat {
        if (std.mem.eql(u8, raw, "lmprf") or std.mem.eql(u8, raw, "binary")) return .lmprf;
        if (std.mem.eql(u8, raw, "text") or std.mem.eql(u8, raw, "lmptxt")) return .text;
        if (std.mem.eql(u8, raw, "alethe")) return .alethe;
        return null;
    }
};

pub const alethe_header = "; Alethe proof generated by lemma";
const alethe_bundle_prefix = "; lemma-bundle-hex: ";

const AletheLabel = struct {
    is_step: bool, // false => `h{id}`, true => `t{id}`
    id: u32,
};

const ActiveAletheClause = struct {
    lits: []const u32,
    label: AletheLabel,
};

fn formatAletheI128(allocator: Allocator, out: *std.ArrayList(u8), v: i128) Allocator.Error!void {
    if (v < 0) {
        const mag: u128 = @as(u128, 0) -% @as(u128, @bitCast(v));
        try appendFmt(allocator, out, "(- {d})", .{mag});
    } else {
        try appendFmt(allocator, out, "{d}", .{v});
    }
}

fn formatAletheLinTerms(allocator: Allocator, out: *std.ArrayList(u8), terms: []const proof.Term) Allocator.Error!void {
    if (terms.len == 0) {
        try out.appendSlice(allocator, "0");
        return;
    }
    if (terms.len > 1) try out.appendSlice(allocator, "(+");
    for (terms, 0..) |t, idx| {
        if (terms.len > 1 or idx > 0) try out.append(allocator, ' ');
        if (t.coeff == 1) {
            try appendFmt(allocator, out, "x!{d}", .{t.var_id});
        } else {
            try out.appendSlice(allocator, "(* ");
            try formatAletheI128(allocator, out, t.coeff);
            try appendFmt(allocator, out, " x!{d})", .{t.var_id});
        }
    }
    if (terms.len > 1) try out.append(allocator, ')');
}

fn formatAletheLinearConstraint(allocator: Allocator, out: *std.ArrayList(u8), lc: proof.LinearConstraint) Allocator.Error!void {
    try out.appendSlice(allocator, "(<= ");
    try formatAletheLinTerms(allocator, out, lc.terms);
    try out.append(allocator, ' ');
    try formatAletheI128(allocator, out, lc.rhs);
    try out.append(allocator, ')');
}

fn formatAletheLit(
    allocator: Allocator,
    out: *std.ArrayList(u8),
    lit: u32,
    euf_map: *const std.AutoHashMapUnmanaged(u32, proof.EqPair),
    lia_map: *const std.AutoHashMapUnmanaged(u32, proof.LinearConstraint),
) Allocator.Error!void {
    const v = lit >> 1;
    const is_neg = (lit & 1) == 1;
    if (is_neg) try out.appendSlice(allocator, "(not ");
    if (euf_map.get(v)) |eq| {
        try appendFmt(allocator, out, "(= e!{d} e!{d})", .{ eq.lhs, eq.rhs });
    } else if (lia_map.get(v)) |lc| {
        try formatAletheLinearConstraint(allocator, out, lc);
    } else {
        try appendFmt(allocator, out, "b{d}", .{v});
    }
    if (is_neg) try out.append(allocator, ')');
}

fn formatAletheClauseBody(
    allocator: Allocator,
    out: *std.ArrayList(u8),
    clause: []const u32,
    euf_map: *const std.AutoHashMapUnmanaged(u32, proof.EqPair),
    lia_map: *const std.AutoHashMapUnmanaged(u32, proof.LinearConstraint),
) Allocator.Error!void {
    try out.appendSlice(allocator, "(cl");
    for (clause) |l| {
        try out.append(allocator, ' ');
        try formatAletheLit(allocator, out, l, euf_map, lia_map);
    }
    try out.append(allocator, ')');
}

fn formatAletheLabel(allocator: Allocator, out: *std.ArrayList(u8), lbl: AletheLabel) Allocator.Error!void {
    try appendFmt(allocator, out, "{c}{d}", .{ if (lbl.is_step) @as(u8, 't') else @as(u8, 'h'), lbl.id });
}

fn collectRupPremises(
    allocator: Allocator,
    active: []const ActiveAletheClause,
    clause: []const u32,
    assigns: []u8,
    reason_idx: []u32,
    visited_var: []bool,
    visited_active: []bool,
    out_labels: *std.ArrayList(AletheLabel),
) Allocator.Error!void {
    out_labels.clearRetainingCapacity();
    @memset(assigns, 0);
    for (clause) |lit| {
        const v = lit >> 1;
        if (v >= assigns.len) return;
        const want: u8 = if ((lit & 1) == 0) 2 else 1;
        if (assigns[v] != 0 and assigns[v] != want) return; // Tautology: 0 premises needed
        assigns[v] = want;
        reason_idx[v] = std.math.maxInt(u32);
    }

    var conflict_aidx: ?usize = null;
    var changed = true;
    outer: while (changed) {
        changed = false;
        for (active, 0..) |ac, aidx| {
            var sat_c = false;
            var unass: usize = 0;
            var unit_lit: u32 = 0;
            for (ac.lits) |l| {
                const av = assigns[l >> 1];
                if (av == 0) {
                    if (unass == 0 or unit_lit != l) {
                        unass += 1;
                        unit_lit = l;
                    }
                } else if ((av == 1) == ((l & 1) == 0)) {
                    sat_c = true;
                    break;
                }
            }
            if (sat_c) continue;
            if (unass == 0) {
                conflict_aidx = aidx;
                break :outer;
            }
            if (unass == 1) {
                const uv = unit_lit >> 1;
                assigns[uv] = if ((unit_lit & 1) == 0) 1 else 2;
                reason_idx[uv] = @intCast(aidx);
                changed = true;
            }
        }
    }

    const ca = conflict_aidx orelse return;
    @memset(visited_var, false);
    @memset(visited_active, false);

    var stack: std.ArrayList(u32) = .empty;
    defer stack.deinit(allocator);

    visited_active[ca] = true;
    for (active[ca].lits) |l| {
        const lv = l >> 1;
        if (!visited_var[lv]) {
            visited_var[lv] = true;
            try stack.append(allocator, lv);
        }
    }
    while (stack.pop()) |v| {
        const ra = reason_idx[v];
        if (ra == std.math.maxInt(u32)) continue;
        visited_active[ra] = true;
        for (active[ra].lits) |l| {
            const lv = l >> 1;
            if (!visited_var[lv]) {
                visited_var[lv] = true;
                try stack.append(allocator, lv);
            }
        }
    }
    for (active, 0..) |ac, aidx| {
        if (visited_active[aidx]) {
            try out_labels.append(allocator, ac.label);
        }
    }
}

fn collectPresburgerWeights(allocator: Allocator, node: *const proof.PresburgerNode, out: *std.ArrayList(i128)) Allocator.Error!void {
    switch (node.*) {
        .farkas => |w| for (w) |fw| try out.append(allocator, fw.weight),
        .div_direct => try out.append(allocator, 1),
        .steps => |s| for (s.derived) |st| switch (st) {
            .farkas_combine => |w| for (w) |fw| try out.append(allocator, fw.weight),
            .cg_round => |cg| try out.append(allocator, cg.divisor),
        },
        .with_cuts => |wc| {
            for (wc.derived) |st| switch (st) {
                .farkas_combine => |w| for (w) |fw| try out.append(allocator, fw.weight),
                .cg_round => |cg| try out.append(allocator, cg.divisor),
            };
            try collectPresburgerWeights(allocator, wc.child, out);
        },
        .branch_split => |b| {
            try collectPresburgerWeights(allocator, b.left, out);
            try collectPresburgerWeights(allocator, b.right, out);
        },
    }
}

/// Emits a standard Carcara / SMT-LIB 2.6 compatible `Alethe` S-expression proof (`(assume ...)` + `(step ... (cl ...) :rule ...)`).
pub fn serializeAlethe(allocator: Allocator, problem: proof.Problem, cert: proof.ProofCertificate) Allocator.Error![]u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(allocator);

    try out.appendSlice(allocator, alethe_header ++ "\n");

    var euf_map: std.AutoHashMapUnmanaged(u32, proof.EqPair) = .empty;
    defer euf_map.deinit(allocator);
    for (problem.smt_euf_atoms) |ea| try euf_map.put(allocator, ea.sat_var, .{ .lhs = ea.lhs, .rhs = ea.rhs });

    var lia_map: std.AutoHashMapUnmanaged(u32, proof.LinearConstraint) = .empty;
    defer lia_map.deinit(allocator);
    for (problem.smt_lia_atoms) |la| try lia_map.put(allocator, la.sat_var, .{ .terms = la.terms, .rhs = la.rhs });

    switch (cert) {
        .rup => |r| {
            var max_var: u32 = 0;
            for (problem.clauses, 0..) |c, idx| {
                for (c) |l| max_var = @max(max_var, l >> 1);
                try appendFmt(allocator, &out, "(assume h{d} ", .{idx});
                if (c.len == 0) {
                    try out.appendSlice(allocator, "false");
                } else if (c.len == 1) {
                    try formatAletheLit(allocator, &out, c[0], &euf_map, &lia_map);
                } else {
                    try out.appendSlice(allocator, "(or");
                    for (c) |l| {
                        try out.append(allocator, ' ');
                        try formatAletheLit(allocator, &out, l, &euf_map, &lia_map);
                    }
                    try out.append(allocator, ')');
                }
                try out.appendSlice(allocator, ")\n");
            }
            for (r.steps) |st| switch (st) {
                .add, .delete => |lits| for (lits) |l| {
                    max_var = @max(max_var, l >> 1);
                },
            };

            const track_premises = (problem.clauses.len + r.steps.len) <= 4096;
            var active: std.ArrayList(ActiveAletheClause) = .empty;
            defer active.deinit(allocator);
            if (track_premises) {
                for (problem.clauses, 0..) |c, idx| {
                    try active.append(allocator, .{
                        .lits = c,
                        .label = .{ .is_step = false, .id = @intCast(idx) },
                    });
                }
            }

            const assigns = try allocator.alloc(u8, @as(usize, max_var) + 1);
            defer allocator.free(assigns);
            const reason_idx = try allocator.alloc(u32, @as(usize, max_var) + 1);
            defer allocator.free(reason_idx);
            const visited_var = try allocator.alloc(bool, @as(usize, max_var) + 1);
            defer allocator.free(visited_var);
            var premises: std.ArrayList(AletheLabel) = .empty;
            defer premises.deinit(allocator);

            var step_id: u32 = 0;
            for (r.steps) |st| switch (st) {
                .delete => |del_lits| {
                    if (track_premises) {
                        for (active.items, 0..) |ac, idx| {
                            if (std.mem.eql(u32, ac.lits, del_lits)) {
                                _ = active.swapRemove(idx);
                                break;
                            }
                        }
                    }
                },
                .add => |clause| {
                    premises.clearRetainingCapacity();
                    if (track_premises) {
                        const visited_active = try allocator.alloc(bool, @max(1, active.items.len));
                        defer allocator.free(visited_active);
                        try collectRupPremises(allocator, active.items, clause, assigns, reason_idx, visited_var, visited_active, &premises);
                    }

                    try appendFmt(allocator, &out, "(step t{d} ", .{step_id});
                    try formatAletheClauseBody(allocator, &out, clause, &euf_map, &lia_map);
                    try out.appendSlice(allocator, " :rule rup");
                    if (premises.items.len > 0) {
                        try out.appendSlice(allocator, " :premises (");
                        for (premises.items, 0..) |lbl, pidx| {
                            if (pidx > 0) try out.append(allocator, ' ');
                            try formatAletheLabel(allocator, &out, lbl);
                        }
                        try out.append(allocator, ')');
                    }
                    try out.appendSlice(allocator, ")\n");

                    if (track_premises) {
                        try active.append(allocator, .{
                            .lits = clause,
                            .label = .{ .is_step = true, .id = step_id },
                        });
                    }
                    step_id += 1;
                    if (clause.len == 0) break;
                },
            };
            // Pure propositional `.rup` Alethe needs no hex comment when no SMT atom maps exist!
            if (problem.smt_euf_atoms.len > 0 or problem.smt_lia_atoms.len > 0) {
                try appendBundleHexComment(allocator, &out, problem, cert);
            }
        },
        .smt => |s| {
            var max_var: u32 = 0;
            for (problem.clauses, 0..) |c, idx| {
                for (c) |l| max_var = @max(max_var, l >> 1);
                try appendFmt(allocator, &out, "(assume h{d} ", .{idx});
                if (c.len == 0) {
                    try out.appendSlice(allocator, "false");
                } else if (c.len == 1) {
                    try formatAletheLit(allocator, &out, c[0], &euf_map, &lia_map);
                } else {
                    try out.appendSlice(allocator, "(or");
                    for (c) |l| {
                        try out.append(allocator, ' ');
                        try formatAletheLit(allocator, &out, l, &euf_map, &lia_map);
                    }
                    try out.append(allocator, ')');
                }
                try out.appendSlice(allocator, ")\n");
            }
            for (s.steps) |st| switch (st) {
                .rup_add, .rup_del => |lits| for (lits) |l| {
                    max_var = @max(max_var, l >> 1);
                },
                .euf_lemma => |e| for (e.clause) |l| {
                    max_var = @max(max_var, l >> 1);
                },
                .lia_lemma => |l| for (l.clause) |lit| {
                    max_var = @max(max_var, lit >> 1);
                },
                .no_bridge => |nb| {
                    max_var = @max(max_var, @max(nb.eq_var, @max(nb.le_var, nb.ge_var)));
                },
            };

            const track_premises = (problem.clauses.len + s.steps.len) <= 2048;
            var active: std.ArrayList(ActiveAletheClause) = .empty;
            defer active.deinit(allocator);
            if (track_premises) {
                for (problem.clauses, 0..) |c, idx| {
                    try active.append(allocator, .{
                        .lits = c,
                        .label = .{ .is_step = false, .id = @intCast(idx) },
                    });
                }
            }

            var bridge_storage: std.ArrayList([3]u32) = .empty;
            defer bridge_storage.deinit(allocator);
            var bridge_cap: usize = 0;
            for (s.steps) |st| if (st == .no_bridge) {
                bridge_cap += 3;
            };
            try bridge_storage.ensureTotalCapacity(allocator, bridge_cap);

            const assigns = try allocator.alloc(u8, @as(usize, max_var) + 1);
            defer allocator.free(assigns);
            const reason_idx = try allocator.alloc(u32, @as(usize, max_var) + 1);
            defer allocator.free(reason_idx);
            const visited_var = try allocator.alloc(bool, @as(usize, max_var) + 1);
            defer allocator.free(visited_var);
            var premises: std.ArrayList(AletheLabel) = .empty;
            defer premises.deinit(allocator);
            var weights_buf: std.ArrayList(i128) = .empty;
            defer weights_buf.deinit(allocator);

            var step_id: u32 = 0;
            for (s.steps) |st| switch (st) {
                .rup_del => |del_lits| {
                    if (track_premises) {
                        for (active.items, 0..) |ac, idx| {
                            if (std.mem.eql(u32, ac.lits, del_lits)) {
                                _ = active.swapRemove(idx);
                                break;
                            }
                        }
                    }
                },
                .rup_add => |clause| {
                    premises.clearRetainingCapacity();
                    if (track_premises) {
                        const visited_active = try allocator.alloc(bool, @max(1, active.items.len));
                        defer allocator.free(visited_active);
                        try collectRupPremises(allocator, active.items, clause, assigns, reason_idx, visited_var, visited_active, &premises);
                    }

                    try appendFmt(allocator, &out, "(step t{d} ", .{step_id});
                    try formatAletheClauseBody(allocator, &out, clause, &euf_map, &lia_map);
                    try out.appendSlice(allocator, " :rule rup");
                    if (premises.items.len > 0) {
                        try out.appendSlice(allocator, " :premises (");
                        for (premises.items, 0..) |lbl, pidx| {
                            if (pidx > 0) try out.append(allocator, ' ');
                            try formatAletheLabel(allocator, &out, lbl);
                        }
                        try out.append(allocator, ')');
                    }
                    try out.appendSlice(allocator, ")\n");
                    try active.append(allocator, .{
                        .lits = clause,
                        .label = .{ .is_step = true, .id = step_id },
                    });
                    step_id += 1;
                    if (clause.len == 0) break;
                },
                .euf_lemma => |e| {
                    const rule_name = blk: {
                        for (e.cert.steps) |cst| if (cst == .cong) break :blk "eq_congruent";
                        break :blk "eq_transitive";
                    };
                    try appendFmt(allocator, &out, "(step t{d} ", .{step_id});
                    try formatAletheClauseBody(allocator, &out, e.clause, &euf_map, &lia_map);
                    try appendFmt(allocator, &out, " :rule {s})\n", .{rule_name});
                    try active.append(allocator, .{
                        .lits = e.clause,
                        .label = .{ .is_step = true, .id = step_id },
                    });
                    step_id += 1;
                },
                .lia_lemma => |l| {
                    weights_buf.clearRetainingCapacity();
                    try collectPresburgerWeights(allocator, &l.cert, &weights_buf);
                    try appendFmt(allocator, &out, "(step t{d} ", .{step_id});
                    try formatAletheClauseBody(allocator, &out, l.clause, &euf_map, &lia_map);
                    try out.appendSlice(allocator, " :rule la_generic");
                    if (weights_buf.items.len > 0) {
                        try out.appendSlice(allocator, " :args (");
                        for (weights_buf.items, 0..) |w, widx| {
                            if (widx > 0) try out.append(allocator, ' ');
                            try formatAletheI128(allocator, &out, w);
                        }
                        try out.append(allocator, ')');
                    }
                    try out.appendSlice(allocator, ")\n");
                    try active.append(allocator, .{
                        .lits = l.clause,
                        .label = .{ .is_step = true, .id = step_id },
                    });
                    step_id += 1;
                },
                .no_bridge => |nb| {
                    const eq_pos = nb.eq_var << 1;
                    const eq_neg = eq_pos | 1;
                    const le_pos = nb.le_var << 1;
                    const le_neg = le_pos | 1;
                    const ge_pos = nb.ge_var << 1;
                    const ge_neg = ge_pos | 1;
                    const triples = [3][3]u32{
                        .{ eq_neg, le_pos, le_pos },
                        .{ eq_neg, ge_pos, ge_pos },
                        .{ le_neg, ge_neg, eq_pos },
                    };
                    const lens = [3]usize{ 2, 2, 3 };
                    for (0..3) |ti| {
                        const slot = bridge_storage.addOneAssumeCapacity();
                        slot.* = triples[ti];
                        const sl = slot[0..lens[ti]];
                        try appendFmt(allocator, &out, "(step t{d} ", .{step_id});
                        try formatAletheClauseBody(allocator, &out, sl, &euf_map, &lia_map);
                        try out.appendSlice(allocator, " :rule la_disequality)\n");
                        try active.append(allocator, .{
                            .lits = sl,
                            .label = .{ .is_step = true, .id = step_id },
                        });
                        step_id += 1;
                    }
                },
            };
            try appendBundleHexComment(allocator, &out, problem, cert);
        },
        .farkas, .presburger, .interval => {
            for (problem.inequalities, 0..) |lc, idx| {
                try appendFmt(allocator, &out, "(assume h{d} ", .{idx});
                try formatAletheLinearConstraint(allocator, &out, lc);
                try out.appendSlice(allocator, ")\n");
            }
            for (problem.divisibilities, 0..) |dv, idx| {
                try appendFmt(allocator, &out, "(assume d{d} (= (mod (+ ", .{idx});
                try formatAletheLinTerms(allocator, &out, dv.terms);
                try out.append(allocator, ' ');
                try formatAletheI128(allocator, &out, dv.constant);
                try out.appendSlice(allocator, ") ");
                try formatAletheI128(allocator, &out, dv.divisor);
                try out.appendSlice(allocator, ") 0))\n");
            }
            var weights_buf: std.ArrayList(i128) = .empty;
            defer weights_buf.deinit(allocator);
            switch (cert) {
                .farkas => |f| for (f.multipliers) |fw| try weights_buf.append(allocator, fw.weight),
                .presburger => |*p| try collectPresburgerWeights(allocator, p, &weights_buf),
                else => {},
            }
            try out.appendSlice(allocator, "(step t0 (cl) :rule la_generic");
            if (problem.inequalities.len + problem.divisibilities.len > 0) {
                try out.appendSlice(allocator, " :premises (");
                var first = true;
                for (0..problem.inequalities.len) |idx| {
                    if (!first) try out.append(allocator, ' ');
                    first = false;
                    try appendFmt(allocator, &out, "h{d}", .{idx});
                }
                for (0..problem.divisibilities.len) |idx| {
                    if (!first) try out.append(allocator, ' ');
                    first = false;
                    try appendFmt(allocator, &out, "d{d}", .{idx});
                }
                try out.append(allocator, ')');
            }
            if (weights_buf.items.len > 0) {
                try out.appendSlice(allocator, " :args (");
                for (weights_buf.items, 0..) |w, widx| {
                    if (widx > 0) try out.append(allocator, ' ');
                    try formatAletheI128(allocator, &out, w);
                }
                try out.append(allocator, ')');
            }
            try out.appendSlice(allocator, ")\n");
            try appendBundleHexComment(allocator, &out, problem, cert);
        },
        .congruence => |cg| {
            for (problem.equalities, 0..) |eq, idx| {
                try appendFmt(allocator, &out, "(assume h{d} (= e!{d} e!{d}))\n", .{ idx, eq.lhs, eq.rhs });
            }
            if (problem.disequality) |deq| {
                try appendFmt(allocator, &out, "(assume h_diseq (not (= e!{d} e!{d})))\n", .{ deq.lhs, deq.rhs });
            }
            var derived_pairs: std.ArrayList(proof.EqPair) = .empty;
            defer derived_pairs.deinit(allocator);
            for (cg.steps, 0..) |cst, sidx| {
                switch (cst) {
                    .assume_eq => |eq_idx| {
                        const p = if (eq_idx < problem.equalities.len) problem.equalities[eq_idx] else proof.EqPair{ .lhs = 0, .rhs = 0 };
                        try derived_pairs.append(allocator, p);
                        try appendFmt(allocator, &out, "(step t{d} (cl (= e!{d} e!{d})) :rule resolution :premises (h{d}))\n", .{ sidx, p.lhs, p.rhs, eq_idx });
                    },
                    .refl => |n| {
                        try derived_pairs.append(allocator, .{ .lhs = n, .rhs = n });
                        try appendFmt(allocator, &out, "(step t{d} (cl (= e!{d} e!{d})) :rule eq_reflexive)\n", .{ sidx, n, n });
                    },
                    .symm => |src| {
                        const prev = if (src < derived_pairs.items.len) derived_pairs.items[src] else proof.EqPair{ .lhs = 0, .rhs = 0 };
                        const p = proof.EqPair{ .lhs = prev.rhs, .rhs = prev.lhs };
                        try derived_pairs.append(allocator, p);
                        try appendFmt(allocator, &out, "(step t{d} (cl (= e!{d} e!{d})) :rule eq_symmetric :premises (t{d}))\n", .{ sidx, p.lhs, p.rhs, src });
                    },
                    .trans => |tr| {
                        const lp = if (tr.left_step < derived_pairs.items.len) derived_pairs.items[tr.left_step] else proof.EqPair{ .lhs = 0, .rhs = 0 };
                        const rp = if (tr.right_step < derived_pairs.items.len) derived_pairs.items[tr.right_step] else proof.EqPair{ .lhs = 0, .rhs = 0 };
                        const p = proof.EqPair{ .lhs = lp.lhs, .rhs = rp.rhs };
                        try derived_pairs.append(allocator, p);
                        try appendFmt(allocator, &out, "(step t{d} (cl (= e!{d} e!{d})) :rule eq_transitive :premises (t{d} t{d}))\n", .{ sidx, p.lhs, p.rhs, tr.left_step, tr.right_step });
                    },
                    .cong => |cstep| {
                        const p = proof.EqPair{ .lhs = cstep.lhs_node, .rhs = cstep.rhs_node };
                        try derived_pairs.append(allocator, p);
                        try appendFmt(allocator, &out, "(step t{d} (cl (= e!{d} e!{d})) :rule eq_congruent", .{ sidx, p.lhs, p.rhs });
                        if (cstep.arg_steps.len > 0) {
                            try out.appendSlice(allocator, " :premises (");
                            for (cstep.arg_steps, 0..) |as, aidx| {
                                if (aidx > 0) try out.append(allocator, ' ');
                                try appendFmt(allocator, &out, "t{d}", .{as});
                            }
                            try out.append(allocator, ')');
                        }
                        try out.appendSlice(allocator, ")\n");
                    },
                }
            }
            if (cg.steps.len > 0) {
                try appendFmt(allocator, &out, "(step t{d} (cl) :rule resolution :premises (t{d} h_diseq))\n", .{ cg.steps.len, cg.steps.len - 1 });
            }
            try appendBundleHexComment(allocator, &out, problem, cert);
        },
    }

    return out.toOwnedSlice(allocator);
}

fn appendBundleHexComment(allocator: Allocator, out: *std.ArrayList(u8), problem: proof.Problem, cert: proof.ProofCertificate) Allocator.Error!void {
    const bin = try serializeBinary(allocator, problem, cert);
    defer allocator.free(bin);
    try out.appendSlice(allocator, alethe_bundle_prefix);
    const hex_chars = "0123456789abcdef";
    try out.ensureUnusedCapacity(allocator, bin.len * 2 + 1);
    for (bin) |b| {
        out.appendAssumeCapacity(hex_chars[b >> 4]);
        out.appendAssumeCapacity(hex_chars[b & 0x0f]);
    }
    try out.append(allocator, '\n');
}

/// Allocation-free token cursor for the supported, line-oriented propositional
/// Alethe grammar. Parentheses are tokens, never discarded suffix delimiters.
const AletheParser = struct {
    text: []const u8,
    pos: usize = 0,

    fn next(self: *AletheParser) ?[]const u8 {
        while (self.pos < self.text.len and std.ascii.isWhitespace(self.text[self.pos])) : (self.pos += 1) {}
        if (self.pos == self.text.len) return null;
        const start = self.pos;
        self.pos += 1;
        if (self.text[start] != '(' and self.text[start] != ')') {
            while (self.pos < self.text.len and
                !std.ascii.isWhitespace(self.text[self.pos]) and
                self.text[self.pos] != '(' and self.text[self.pos] != ')') : (self.pos += 1)
            {}
        }
        return self.text[start..self.pos];
    }

    fn peek(self: *const AletheParser) ?[]const u8 {
        var copy = self.*;
        return copy.next();
    }

    fn expect(self: *AletheParser, token: []const u8) Error!void {
        const got = self.next() orelse return error.InvalidFormat;
        if (!std.mem.eql(u8, got, token)) return error.InvalidFormat;
    }

    fn end(self: *AletheParser) Error!void {
        try self.expect(")");
        if (self.next() != null) return error.InvalidFormat;
    }

    fn boolAtom(token: []const u8) Error!u32 {
        if (token.len < 2 or token[0] != 'b') return error.InvalidFormat;
        // Only the canonical bN decimal namespace is supported. In particular,
        // neither signed/underscored indices nor overflowing shifts may alias b0.
        if (token.len > 2 and token[1] == '0') return error.InvalidFormat;
        for (token[1..]) |c| if (!std.ascii.isDigit(c)) return error.InvalidFormat;
        const v = std.fmt.parseInt(u31, token[1..], 10) catch return error.InvalidFormat;
        return @as(u32, v) << 1;
    }

    fn literal(self: *AletheParser) Error!u32 {
        const token = self.next() orelse return error.InvalidFormat;
        if (!std.mem.eql(u8, token, "(")) return boolAtom(token);
        try self.expect("not");
        const atom = self.next() orelse return error.InvalidFormat;
        const lit = try boolAtom(atom);
        try self.expect(")");
        return lit | 1;
    }

    /// Reads literals through the closing parenthesis of an already opened list.
    fn lits(self: *AletheParser, allocator: Allocator) Error![]u32 {
        var list: std.ArrayList(u32) = .empty;
        errdefer list.deinit(allocator);
        while (true) {
            const token = self.peek() orelse return error.InvalidFormat;
            if (std.mem.eql(u8, token, ")")) {
                _ = self.next();
                return list.toOwnedSlice(allocator);
            }
            try list.append(allocator, try self.literal());
        }
    }

    fn assumption(self: *AletheParser, allocator: Allocator) Error![]u32 {
        const token = self.peek() orelse return error.InvalidFormat;
        if (std.mem.eql(u8, token, "false")) {
            _ = self.next();
            return allocator.alloc(u32, 0);
        }
        if (std.mem.eql(u8, token, "(")) {
            var lookahead = self.*;
            _ = lookahead.next();
            const op = lookahead.next() orelse return error.InvalidFormat;
            if (std.mem.eql(u8, op, "or")) {
                self.* = lookahead;
                return self.lits(allocator);
            }
        }
        const lit = try self.literal();
        return allocator.dupe(u32, &.{lit});
    }
};

fn validAletheLabel(label: []const u8) bool {
    if (label.len == 0) return false;
    for (label, 0..) |c, i| {
        if (std.ascii.isAlphabetic(c) or (i > 0 and std.ascii.isDigit(c))) continue;
        if (std.mem.indexOfScalar(u8, "~!@$%^&*_-+=<>.?/", c) != null) continue;
        return false;
    }
    return true;
}

/// Parses a standard `Alethe` S-expression proof (either pure propositional `(assume ...)` + `(step ... (cl ...) :rule rup ...)`
/// or a theory Alethe transcript carrying `; lemma-bundle-hex: ...`) into an `OwnedProofBundle` for `<700L` `ProofChecker` verification!
/// Bundled transcripts must byte-match serializeAlethe's canonical rendering;
/// altered text, duplicate bundles, trailing commands and altered hex fail closed.
/// Unbundled proofs require complete propositional RUP syntax, unique labels,
/// backward-only premise references and no commands after the empty conclusion.
pub fn deserializeAlethe(allocator: Allocator, text: []const u8) Error!OwnedProofBundle {
    // First check if a theory bundle comment is present:
    var comment_scan = std.mem.splitScalar(u8, text, '\n');
    while (comment_scan.next()) |raw_ln| {
        const ln = std.mem.trim(u8, raw_ln, " \t\r");
        if (std.mem.startsWith(u8, ln, alethe_bundle_prefix)) {
            const hex = std.mem.trim(u8, ln[alethe_bundle_prefix.len..], " \t\r");
            if ((hex.len & 1) != 0) return error.InvalidFormat;
            const bin = try allocator.alloc(u8, hex.len / 2);
            defer allocator.free(bin);
            for (0..bin.len) |idx| {
                const hi = hexNibble(hex[2 * idx]) orelse return error.InvalidFormat;
                const lo = hexNibble(hex[2 * idx + 1]) orelse return error.InvalidFormat;
                bin[idx] = (hi << 4) | lo;
            }
            // A bundled Alethe file has two representations of the SAME
            // proof. Never let an intact binary comment authenticate unrelated
            // or corrupted visible assume/step lines. Require the complete
            // canonical rendering, including its single bundle comment.
            var bundle = try deserializeBinary(allocator, bin);
            errdefer bundle.deinit();
            if (!(try bundle.verifyChecked())) return error.InvalidFormat;
            const canonical = try serializeAlethe(allocator, bundle.asProblem(), bundle.cert);
            defer allocator.free(canonical);
            if (!std.mem.eql(u8, text, canonical)) return error.InvalidFormat;
            return bundle;
        }
    }

    // Pure propositional Alethe parser (`(assume h_i ...)` + `(step t_j (cl ...) :rule ...)`):
    var clauses_list: std.ArrayList([]u32) = .empty;
    errdefer {
        for (clauses_list.items) |c| allocator.free(c);
        clauses_list.deinit(allocator);
    }
    var steps_list: std.ArrayList(proof.RupStep) = .empty;
    errdefer {
        for (steps_list.items) |st| switch (st) {
            .add, .delete => |l| allocator.free(l),
        };
        steps_list.deinit(allocator);
    }

    // Labels borrow slices of text only while parsing; no per-label allocation.
    // Insert each label AFTER its premises, so self and forward references fail.
    var labels: std.StringHashMapUnmanaged(void) = .empty;
    defer labels.deinit(allocator);
    var finished = false;
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |raw_ln| {
        const ln = std.mem.trim(u8, raw_ln, " \t\r");
        if (ln.len == 0 or ln[0] == ';') continue;
        if (finished) return error.InvalidFormat;

        var parser = AletheParser{ .text = ln };
        try parser.expect("(");
        const command = parser.next() orelse return error.InvalidFormat;
        const label = parser.next() orelse return error.InvalidFormat;
        if (!validAletheLabel(label) or labels.contains(label)) return error.InvalidFormat;
        if (std.mem.eql(u8, command, "assume")) {
            // Do not retroactively add hypotheses to earlier derivations.
            if (steps_list.items.len != 0) return error.InvalidFormat;
            const parsed = try parser.assumption(allocator);
            errdefer allocator.free(parsed);
            try parser.end();
            try labels.put(allocator, label, {});
            try clauses_list.append(allocator, parsed);
        } else if (std.mem.eql(u8, command, "step")) {
            try parser.expect("(");
            try parser.expect("cl");
            const parsed = try parser.lits(allocator);
            errdefer allocator.free(parsed);
            try parser.expect(":rule");
            try parser.expect("rup");
            const suffix = parser.peek() orelse return error.InvalidFormat;
            if (std.mem.eql(u8, suffix, ":premises")) {
                _ = parser.next();
                try parser.expect("(");
                var has_premise = false;
                while (true) {
                    const premise = parser.next() orelse return error.InvalidFormat;
                    if (std.mem.eql(u8, premise, ")")) break;
                    if (!labels.contains(premise)) return error.InvalidFormat;
                    has_premise = true;
                }
                if (!has_premise) return error.InvalidFormat;
            }
            // Reject all unknown/duplicate keywords and every trailing token,
            // including extra parentheses or a second command on the same line.
            try parser.end();
            try labels.put(allocator, label, {});
            try steps_list.append(allocator, .{ .add = parsed });
            finished = parsed.len == 0;
        } else {
            return error.InvalidFormat;
        }
    }

    if (!finished) return error.InvalidFormat;

    const owned_clauses = try clauses_list.toOwnedSlice(allocator);
    errdefer {
        for (owned_clauses) |c| allocator.free(c);
        allocator.free(owned_clauses);
    }
    const owned_steps = try steps_list.toOwnedSlice(allocator);

    return .{
        .allocator = allocator,
        .clauses = owned_clauses,
        .cert = .{ .rup = .{ .steps = owned_steps } },
    };
}

// ===========================================================================
// Phase 11 (`v1.1.0`): 2-Watched-Literal Backward-Cone DRAT/RUP Proof Trimming
// ===========================================================================

const TrimClauseMeta = struct {
    off: u32,
    len: u32,
    owner_step: u32, // `orig_owner` for `orig_clauses`, or `0 .. num_cand_steps - 1`
    enabled: bool = true,
};

const orig_flag: u32 = 0x8000_0000;
const reason_none: u32 = std.math.maxInt(u32);
const reason_assump: u32 = std.math.maxInt(u32) - 1;

const CandStepKind = enum(u8) {
    rup_add,
    theory_axiom,
};

const CandStepView = struct {
    kind: CandStepKind,
    raw_idx: usize,
    rup_lits: []const u32 = &.{},
};

const BackwardRupTrimmer = struct {
    allocator: Allocator,
    lits_pool: std.ArrayList(u32) = .empty,
    clauses: std.ArrayList(TrimClauseMeta) = .empty,
    watches: []std.ArrayList(u32) = &.{},
    unit_cids: std.ArrayList(u32) = .empty,
    empty_cids: std.ArrayList(u32) = .empty,

    assigns: []u8 = &.{}, // 0 = unassigned, 1 = pos true, 2 = neg true
    reason_cid: []u32 = &.{},
    trail: std.ArrayList(u32) = .empty,
    visited_var: []bool = &.{},
    used_assump: []bool = &.{},
    bfs_queue: std.ArrayList(u32) = .empty,

    fn init(allocator: Allocator, max_var: u32) Allocator.Error!BackwardRupTrimmer {
        const n_vars = @as(usize, max_var) + 1;
        const n_lits = n_vars * 2;

        const watches = try allocator.alloc(std.ArrayList(u32), n_lits);
        for (watches) |*wl| wl.* = .empty;
        errdefer allocator.free(watches);

        const assigns = try allocator.alloc(u8, n_vars);
        errdefer allocator.free(assigns);
        @memset(assigns, 0);

        const reason_cid = try allocator.alloc(u32, n_vars);
        errdefer allocator.free(reason_cid);
        @memset(reason_cid, reason_none);

        const visited_var = try allocator.alloc(bool, n_vars);
        errdefer allocator.free(visited_var);
        @memset(visited_var, false);

        const used_assump = try allocator.alloc(bool, n_vars);
        errdefer allocator.free(used_assump);
        @memset(used_assump, false);

        return .{
            .allocator = allocator,
            .watches = watches,
            .assigns = assigns,
            .reason_cid = reason_cid,
            .visited_var = visited_var,
            .used_assump = used_assump,
        };
    }

    fn deinit(self: *BackwardRupTrimmer) void {
        const a = self.allocator;
        self.lits_pool.deinit(a);
        self.clauses.deinit(a);
        for (self.watches) |*wl| wl.deinit(a);
        if (self.watches.len > 0) a.free(self.watches);
        self.unit_cids.deinit(a);
        self.empty_cids.deinit(a);
        if (self.assigns.len > 0) a.free(self.assigns);
        if (self.reason_cid.len > 0) a.free(self.reason_cid);
        self.trail.deinit(a);
        if (self.visited_var.len > 0) a.free(self.visited_var);
        if (self.used_assump.len > 0) a.free(self.used_assump);
        self.bfs_queue.deinit(a);
    }

    inline fn litVal(self: *const BackwardRupTrimmer, lit: u32) u8 {
        const av = self.assigns[lit >> 1];
        if (av == 0) return 0; // unassigned
        const is_pos = (lit & 1) == 0;
        return if ((av == 1) == is_pos) 1 else 2; // 1 = true, 2 = false
    }

    fn enqueueLit(self: *BackwardRupTrimmer, lit: u32, rcid: u32) Allocator.Error!void {
        const v = lit >> 1;
        self.assigns[v] = if ((lit & 1) == 0) 1 else 2;
        self.reason_cid[v] = rcid;
        try self.trail.append(self.allocator, lit);
    }

    fn resetTrail(self: *BackwardRupTrimmer) void {
        for (self.trail.items) |lit| {
            const v = lit >> 1;
            self.assigns[v] = 0;
            self.reason_cid[v] = reason_none;
        }
        self.trail.clearRetainingCapacity();
    }

    /// Deduplicates `raw_lits` and attaches to watch lists (`owner_step`).
    /// Tautological clauses (`x \/ ~x`) are safely skipped.
    fn addClause(self: *BackwardRupTrimmer, raw_lits: []const u32, owner_step: u32) Allocator.Error!void {
        const start_off: u32 = @intCast(self.lits_pool.items.len);
        errdefer self.lits_pool.shrinkRetainingCapacity(start_off);

        for (raw_lits) |l| {
            var dup = false;
            for (self.lits_pool.items[start_off..]) |prev| {
                if (prev == l) {
                    dup = true;
                    break;
                }
                if (prev == (l ^ 1)) {
                    // Tautology: never falsified or unit-propagating.
                    self.lits_pool.shrinkRetainingCapacity(start_off);
                    return;
                }
            }
            if (!dup) try self.lits_pool.append(self.allocator, l);
        }

        const cl_len: u32 = @intCast(self.lits_pool.items.len - start_off);
        const cid: u32 = @intCast(self.clauses.items.len);
        try self.clauses.append(self.allocator, .{
            .off = start_off,
            .len = cl_len,
            .owner_step = owner_step,
            .enabled = true,
        });
        errdefer _ = self.clauses.pop();

        if (cl_len == 0) {
            try self.empty_cids.append(self.allocator, cid);
        } else if (cl_len == 1) {
            try self.unit_cids.append(self.allocator, cid);
        } else {
            const l0 = self.lits_pool.items[start_off];
            const l1 = self.lits_pool.items[start_off + 1];
            try self.watches[l0].append(self.allocator, cid);
            errdefer _ = self.watches[l0].pop();
            try self.watches[l1].append(self.allocator, cid);
        }
    }

    fn propagate(self: *BackwardRupTrimmer, qhead_in: usize) Allocator.Error!?u32 {
        for (self.empty_cids.items) |ecid| {
            if (self.clauses.items[ecid].enabled) return ecid;
        }
        var qhead = qhead_in;
        while (qhead < self.trail.items.len) : (qhead += 1) {
            const true_lit = self.trail.items[qhead];
            const false_lit = true_lit ^ 1;
            const wl = &self.watches[false_lit];
            var wi: usize = 0;
            watch_loop: while (wi < wl.items.len) {
                const cid = wl.items[wi];
                const meta = self.clauses.items[cid];
                if (!meta.enabled) {
                    // Permanently disabled on backward pass -> O(1) watch GC!
                    _ = wl.swapRemove(wi);
                    continue;
                }
                const cl = self.lits_pool.items[meta.off .. meta.off + meta.len];
                if (cl[0] == false_lit) {
                    cl[0] = cl[1];
                    cl[1] = false_lit;
                }
                const first = cl[0];
                if (self.litVal(first) == 1) {
                    wi += 1;
                    continue;
                }
                // Look for replacement watch in `cl[2..]`:
                for (2..cl.len) |k| {
                    const cand = cl[k];
                    if (self.litVal(cand) != 2) {
                        cl[1] = cand;
                        cl[k] = false_lit;
                        _ = wl.swapRemove(wi);
                        try self.watches[cand].append(self.allocator, cid);
                        continue :watch_loop;
                    }
                }
                // All `cl[1..]` are false!
                if (self.litVal(first) == 2) {
                    return cid; // Conflict!
                }
                wi += 1;
                try self.enqueueLit(first, cid);
            }
        }
        return null;
    }

    fn enqueueActiveUnits(self: *BackwardRupTrimmer) Allocator.Error!?u32 {
        // Enqueue original unit clauses first so `orig_clauses` take precedence over learned units!
        for ([_]bool{ true, false }) |want_orig| {
            for (self.unit_cids.items) |ucid| {
                const meta = self.clauses.items[ucid];
                if (!meta.enabled) continue;
                if (((meta.owner_step & orig_flag) != 0) != want_orig) continue;
                const ulit = self.lits_pool.items[meta.off];
                const v = self.litVal(ulit);
                if (v == 2) return ucid;
                if (v == 0) try self.enqueueLit(ulit, ucid);
            }
        }
        return self.propagate(0);
    }

    fn traceConflictFromCid(self: *BackwardRupTrimmer, conflict_cid: u32, needed: []bool, used_orig: ?[]bool) Allocator.Error!void {
        self.bfs_queue.clearRetainingCapacity();
        const cmeta = self.clauses.items[conflict_cid];
        if ((cmeta.owner_step & orig_flag) == 0) {
            needed[cmeta.owner_step] = true;
        } else if (used_orig) |uo| {
            const oidx = cmeta.owner_step & ~orig_flag;
            if (oidx < uo.len) uo[oidx] = true;
        }
        for (self.lits_pool.items[cmeta.off .. cmeta.off + cmeta.len]) |l| {
            const v = l >> 1;
            if (!self.visited_var[v]) {
                self.visited_var[v] = true;
                try self.bfs_queue.append(self.allocator, v);
            }
        }
        try self.drainBfs(needed, used_orig);
    }

    fn traceFromVar(self: *BackwardRupTrimmer, root_var: u32, needed: []bool, used_orig: ?[]bool) Allocator.Error!void {
        self.bfs_queue.clearRetainingCapacity();
        self.visited_var[root_var] = true;
        try self.bfs_queue.append(self.allocator, root_var);
        try self.drainBfs(needed, used_orig);
    }

    fn drainBfs(self: *BackwardRupTrimmer, needed: []bool, used_orig: ?[]bool) Allocator.Error!void {
        var head: usize = 0;
        while (head < self.bfs_queue.items.len) : (head += 1) {
            const v = self.bfs_queue.items[head];
            const rc = self.reason_cid[v];
            if (rc == reason_assump) {
                self.used_assump[v] = true;
            } else if (rc != reason_none) {
                const rmeta = self.clauses.items[rc];
                if ((rmeta.owner_step & orig_flag) == 0) {
                    needed[rmeta.owner_step] = true;
                } else if (used_orig) |uo| {
                    const oidx = rmeta.owner_step & ~orig_flag;
                    if (oidx < uo.len) uo[oidx] = true;
                }
                for (self.lits_pool.items[rmeta.off .. rmeta.off + rmeta.len]) |rl| {
                    const rv = rl >> 1;
                    if (!self.visited_var[rv]) {
                        self.visited_var[rv] = true;
                        try self.bfs_queue.append(self.allocator, rv);
                    }
                }
            }
        }
        for (self.bfs_queue.items) |v| self.visited_var[v] = false;
    }
};

/// Trims a DRAT/RUP step sequence (`orig_clauses` + `raw_steps`) via 2-watched-literal backward-cone
/// analysis (`drat-trim` style), optionally populating `used_orig_out` (`len == orig_clauses.len`)
/// with the exact subset of original clauses participating in the conflict cone of `[]`.
pub fn trimRupStepsEx(
    allocator: Allocator,
    orig_clauses: []const []const u32,
    raw_steps: []const proof.RupStep,
    used_orig_out: ?[]bool,
) Allocator.Error![]proof.RupStep {
    if (used_orig_out) |uo| @memset(uo, false);

    var max_var: u32 = 0;
    var empty_orig_idx: ?usize = null;
    for (orig_clauses, 0..) |c, c_idx| {
        if (c.len == 0 and empty_orig_idx == null) empty_orig_idx = c_idx;
        for (c) |l| max_var = @max(max_var, l >> 1);
    }
    if (empty_orig_idx) |eidx| {
        const out = try allocator.alloc(proof.RupStep, 1);
        errdefer allocator.free(out);
        out[0] = .{ .add = try allocator.alloc(u32, 0) };
        if (used_orig_out) |uo| uo[eidx] = true;
        return out;
    }

    var cands: std.ArrayList(CandStepView) = .empty;
    defer cands.deinit(allocator);
    var found_empty = false;
    for (raw_steps, 0..) |st, idx| switch (st) {
        .delete => {},
        .add => |lits| {
            for (lits) |l| max_var = @max(max_var, l >> 1);
            try cands.append(allocator, .{ .kind = .rup_add, .raw_idx = idx, .rup_lits = lits });
            if (lits.len == 0) {
                found_empty = true;
                break;
            }
        },
    };
    if (!found_empty or cands.items.len == 0) {
        if (used_orig_out) |uo| @memset(uo, true);
        return cloneRupStepsFallback(allocator, raw_steps);
    }

    var trimmer = try BackwardRupTrimmer.init(allocator, max_var);
    defer trimmer.deinit();

    for (orig_clauses, 0..) |c, o_idx| try trimmer.addClause(c, orig_flag | @as(u32, @intCast(o_idx)));
    const n_cands = cands.items.len;
    var step_first_cid = try allocator.alloc(u32, n_cands + 1);
    defer allocator.free(step_first_cid);
    for (cands.items, 0..) |cs, j| {
        step_first_cid[j] = @intCast(trimmer.clauses.items.len);
        if (j + 1 < n_cands) {
            try trimmer.addClause(cs.rup_lits, @intCast(j));
        }
    }
    step_first_cid[n_cands] = @intCast(trimmer.clauses.items.len);

    const needed = try allocator.alloc(bool, n_cands);
    defer allocator.free(needed);
    @memset(needed, false);
    needed[n_cands - 1] = true;

    const shrunk = try allocator.alloc(?[]u32, n_cands);
    @memset(shrunk, null);
    defer {
        for (shrunk) |opt_s| if (opt_s) |s| allocator.free(s);
        allocator.free(shrunk);
    }

    var j: usize = n_cands;
    while (j > 0) {
        j -= 1;
        for (step_first_cid[j]..step_first_cid[j + 1]) |cid| {
            trimmer.clauses.items[cid].enabled = false;
        }
        if (!needed[j]) continue;

        const raw_cl = cands.items[j].rup_lits;
        trimmer.resetTrail();
        if (try trimmer.enqueueActiveUnits()) |root_conf_cid| {
            try trimmer.traceConflictFromCid(root_conf_cid, needed, used_orig_out);
            shrunk[j] = try allocator.alloc(u32, 0);
            continue;
        }

        var immediate_true_var: ?u32 = null;
        var immediate_conflict_cid: ?u32 = null;
        const prop_start = trimmer.trail.items.len;
        for (raw_cl) |l| {
            const neg_l = l ^ 1;
            const v = trimmer.litVal(neg_l);
            if (v == 2) {
                immediate_true_var = l >> 1;
                break;
            }
            if (v == 0) {
                try trimmer.enqueueLit(neg_l, reason_assump);
            }
        }

        if (immediate_true_var) |tv| {
            try trimmer.traceFromVar(tv, needed, used_orig_out);
            for (raw_cl) |l| {
                if ((l >> 1) == tv) {
                    shrunk[j] = try allocator.dupe(u32, &.{l});
                    break;
                }
            }
            continue;
        }

        immediate_conflict_cid = try trimmer.propagate(prop_start);
        const conf_cid = immediate_conflict_cid orelse {
            if (used_orig_out) |uo| @memset(uo, true);
            return cloneRupStepsFallback(allocator, raw_steps);
        };

        for (raw_cl) |l| trimmer.used_assump[l >> 1] = false;
        try trimmer.traceConflictFromCid(conf_cid, needed, used_orig_out);

        var kept: std.ArrayList(u32) = .empty;
        errdefer kept.deinit(allocator);
        for (raw_cl) |l| {
            if (trimmer.used_assump[l >> 1]) {
                var dup = false;
                for (kept.items) |prev| if (prev == l) {
                    dup = true;
                    break;
                };
                if (!dup) try kept.append(allocator, l);
            }
            trimmer.used_assump[l >> 1] = false;
        }
        shrunk[j] = try kept.toOwnedSlice(allocator);
    }

    var out: std.ArrayList(proof.RupStep) = .empty;
    errdefer {
        for (out.items) |st| switch (st) {
            .add, .delete => |l| allocator.free(l),
        };
        out.deinit(allocator);
    }
    for (0..n_cands) |idx| {
        if (!needed[idx]) continue;
        const owned_lits = shrunk[idx].?;
        shrunk[idx] = null;
        errdefer allocator.free(owned_lits);
        const is_empty = owned_lits.len == 0;
        try out.append(allocator, .{ .add = owned_lits });
        if (is_empty) break;
    }
    return out.toOwnedSlice(allocator);
}

pub fn trimRupSteps(
    allocator: Allocator,
    orig_clauses: []const []const u32,
    raw_steps: []const proof.RupStep,
) Allocator.Error![]proof.RupStep {
    return trimRupStepsEx(allocator, orig_clauses, raw_steps, null);
}

fn cloneRupStepsFallback(allocator: Allocator, raw_steps: []const proof.RupStep) Allocator.Error![]proof.RupStep {
    const out = try allocator.alloc(proof.RupStep, raw_steps.len);
    var built: usize = 0;
    errdefer {
        for (out[0..built]) |st| switch (st) {
            .add, .delete => |l| allocator.free(l),
        };
        allocator.free(out);
    }
    for (raw_steps, 0..) |st, i| {
        out[i] = switch (st) {
            .add => |l| .{ .add = try allocator.dupe(u32, l) },
            .delete => |l| .{ .delete = try allocator.dupe(u32, l) },
        };
        built = i + 1;
    }
    return out;
}

/// Trims a unified CDCL(T) `SmtStep` proof (`orig_clauses` + `steps`) in-place by eliminating all
/// `.rup_del` steps, unused `.rup_add` steps, and unused theory lemmas (`.euf_lemma`, `.lia_lemma`, `.no_bridge`)
/// outside the backward RUP conflict cone of `[]`, while shrinking surviving `.rup_add` clauses.
pub fn trimSmtStepsInPlaceEx(
    allocator: Allocator,
    orig_clauses: []const []const u32,
    steps_inout: *[]proof.SmtStep,
    used_orig_out: ?[]bool,
) Allocator.Error!void {
    if (used_orig_out) |uo| @memset(uo, true);
    const raw_steps = steps_inout.*;
    if (raw_steps.len == 0) return;

    var max_var: u32 = 0;
    var empty_orig_idx: ?usize = null;
    for (orig_clauses, 0..) |c, c_idx| {
        if (c.len == 0 and empty_orig_idx == null) empty_orig_idx = c_idx;
        for (c) |l| max_var = @max(max_var, l >> 1);
    }
    if (empty_orig_idx) |eidx| {
        const single = try allocator.alloc(proof.SmtStep, 1);
        errdefer allocator.free(single);
        single[0] = .{ .rup_add = try allocator.alloc(u32, 0) };
        for (raw_steps) |*st| st.deinit(allocator);
        allocator.free(raw_steps);
        steps_inout.* = single;
        if (used_orig_out) |uo| {
            @memset(uo, false);
            uo[eidx] = true;
        }
        return;
    }

    var cands: std.ArrayList(CandStepView) = .empty;
    defer cands.deinit(allocator);
    var found_empty = false;
    for (raw_steps, 0..) |st, idx| switch (st) {
        .rup_del => {},
        .rup_add => |lits| {
            for (lits) |l| max_var = @max(max_var, l >> 1);
            try cands.append(allocator, .{ .kind = .rup_add, .raw_idx = idx, .rup_lits = lits });
            if (lits.len == 0) {
                found_empty = true;
                break;
            }
        },
        .euf_lemma => |el| {
            for (el.clause) |l| max_var = @max(max_var, l >> 1);
            try cands.append(allocator, .{ .kind = .theory_axiom, .raw_idx = idx });
            if (el.clause.len == 0) {
                found_empty = true;
                break;
            }
        },
        .lia_lemma => |ll| {
            for (ll.clause) |l| max_var = @max(max_var, l >> 1);
            try cands.append(allocator, .{ .kind = .theory_axiom, .raw_idx = idx });
            if (ll.clause.len == 0) {
                found_empty = true;
                break;
            }
        },
        .no_bridge => |nb| {
            max_var = @max(max_var, @max(nb.eq_var, @max(nb.le_var, nb.ge_var)));
            try cands.append(allocator, .{ .kind = .theory_axiom, .raw_idx = idx });
        },
    };
    if (!found_empty or cands.items.len == 0) return;

    var trimmer = try BackwardRupTrimmer.init(allocator, max_var);
    defer trimmer.deinit();

    for (orig_clauses, 0..) |c, o_idx| try trimmer.addClause(c, orig_flag | @as(u32, @intCast(o_idx)));
    const n_cands = cands.items.len;
    var step_first_cid = try allocator.alloc(u32, n_cands + 1);
    defer allocator.free(step_first_cid);

    for (cands.items, 0..) |cs, j| {
        step_first_cid[j] = @intCast(trimmer.clauses.items.len);
        if (j + 1 < n_cands) {
            const st = raw_steps[cs.raw_idx];
            switch (st) {
                .rup_add => |lits| try trimmer.addClause(lits, @intCast(j)),
                .euf_lemma => |el| try trimmer.addClause(el.clause, @intCast(j)),
                .lia_lemma => |ll| try trimmer.addClause(ll.clause, @intCast(j)),
                .no_bridge => |nb| {
                    const c1 = [2]u32{ (nb.eq_var << 1) | 1, nb.le_var << 1 };
                    const c2 = [2]u32{ (nb.eq_var << 1) | 1, nb.ge_var << 1 };
                    const c3 = [3]u32{ nb.eq_var << 1, (nb.le_var << 1) | 1, (nb.ge_var << 1) | 1 };
                    try trimmer.addClause(&c1, @intCast(j));
                    try trimmer.addClause(&c2, @intCast(j));
                    try trimmer.addClause(&c3, @intCast(j));
                },
                .rup_del => unreachable,
            }
        }
    }
    step_first_cid[n_cands] = @intCast(trimmer.clauses.items.len);

    const needed = try allocator.alloc(bool, n_cands);
    defer allocator.free(needed);
    @memset(needed, false);
    needed[n_cands - 1] = true;

    const local_used_orig = try allocator.alloc(bool, orig_clauses.len);
    defer allocator.free(local_used_orig);
    @memset(local_used_orig, false);

    const shrunk = try allocator.alloc(?[]u32, n_cands);
    @memset(shrunk, null);
    defer {
        for (shrunk) |opt_s| if (opt_s) |s| allocator.free(s);
        allocator.free(shrunk);
    }

    var j: usize = n_cands;
    while (j > 0) {
        j -= 1;
        for (step_first_cid[j]..step_first_cid[j + 1]) |cid| {
            trimmer.clauses.items[cid].enabled = false;
        }
        if (!needed[j]) continue;
        if (cands.items[j].kind != .rup_add) continue;

        const raw_cl = cands.items[j].rup_lits;
        trimmer.resetTrail();
        if (try trimmer.enqueueActiveUnits()) |root_conf_cid| {
            try trimmer.traceConflictFromCid(root_conf_cid, needed, local_used_orig);
            shrunk[j] = try allocator.alloc(u32, 0);
            continue;
        }

        var immediate_true_var: ?u32 = null;
        const prop_start = trimmer.trail.items.len;
        for (raw_cl) |l| {
            const neg_l = l ^ 1;
            const v = trimmer.litVal(neg_l);
            if (v == 2) {
                immediate_true_var = l >> 1;
                break;
            }
            if (v == 0) {
                try trimmer.enqueueLit(neg_l, reason_assump);
            }
        }

        if (immediate_true_var) |tv| {
            try trimmer.traceFromVar(tv, needed, local_used_orig);
            for (raw_cl) |l| {
                if ((l >> 1) == tv) {
                    shrunk[j] = try allocator.dupe(u32, &.{l});
                    break;
                }
            }
            continue;
        }

        const conf_cid = (try trimmer.propagate(prop_start)) orelse return;
        for (raw_cl) |l| trimmer.used_assump[l >> 1] = false;
        try trimmer.traceConflictFromCid(conf_cid, needed, local_used_orig);

        var kept: std.ArrayList(u32) = .empty;
        errdefer kept.deinit(allocator);
        for (raw_cl) |l| {
            if (trimmer.used_assump[l >> 1]) {
                var dup = false;
                for (kept.items) |prev| if (prev == l) {
                    dup = true;
                    break;
                };
                if (!dup) try kept.append(allocator, l);
            }
            trimmer.used_assump[l >> 1] = false;
        }
        shrunk[j] = try kept.toOwnedSlice(allocator);
    }

    // Count surviving steps (stopping at the first empty clause!):
    var keep_raw = try allocator.alloc(bool, raw_steps.len);
    defer allocator.free(keep_raw);
    @memset(keep_raw, false);

    var out_count: usize = 0;
    for (0..n_cands) |idx| {
        if (!needed[idx]) continue;
        const r_idx = cands.items[idx].raw_idx;
        keep_raw[r_idx] = true;
        out_count += 1;
        if (cands.items[idx].kind == .rup_add) {
            if (shrunk[idx].?.len == 0) break;
        } else {
            const st = raw_steps[r_idx];
            if ((st == .euf_lemma and st.euf_lemma.clause.len == 0) or
                (st == .lia_lemma and st.lia_lemma.clause.len == 0))
            {
                break;
            }
        }
    }

    const new_steps = try allocator.alloc(proof.SmtStep, out_count);
    var out_pos: usize = 0;
    for (0..n_cands) |idx| {
        const r_idx = cands.items[idx].raw_idx;
        if (!keep_raw[r_idx]) continue;
        if (cands.items[idx].kind == .rup_add) {
            allocator.free(raw_steps[r_idx].rup_add);
            const s_lits = shrunk[idx].?;
            shrunk[idx] = null;
            new_steps[out_pos] = .{ .rup_add = s_lits };
            out_pos += 1;
            if (s_lits.len == 0) break;
        } else {
            new_steps[out_pos] = raw_steps[r_idx];
            out_pos += 1;
            const st = raw_steps[r_idx];
            if ((st == .euf_lemma and st.euf_lemma.clause.len == 0) or
                (st == .lia_lemma and st.lia_lemma.clause.len == 0))
            {
                break;
            }
        }
    }

    for (raw_steps, 0..) |*st, r_idx| {
        if (!keep_raw[r_idx]) st.deinit(allocator);
    }
    allocator.free(raw_steps);
    steps_inout.* = new_steps;
    if (used_orig_out) |uo| @memcpy(uo, local_used_orig);
}

pub fn trimSmtStepsInPlace(
    allocator: Allocator,
    orig_clauses: []const []const u32,
    steps_inout: *[]proof.SmtStep,
) Allocator.Error!void {
    return trimSmtStepsInPlaceEx(allocator, orig_clauses, steps_inout, null);
}

/// Compacts `clauses_inout` in-place to retain only entries with `used_orig[idx] == true`.
pub fn pruneOwnedClausesInPlace(
    allocator: Allocator,
    clauses_inout: *[][]u32,
    used_orig: []const bool,
) Allocator.Error!void {
    const old = clauses_inout.*;
    if (old.len == 0) return;
    var kept_n: usize = 0;
    for (used_orig) |u| {
        if (u) kept_n += 1;
    }
    if (kept_n == old.len) return;

    const next: [][]u32 = if (kept_n == 0) &.{} else try allocator.alloc([]u32, kept_n);
    var pos: usize = 0;
    for (old, 0..) |cl, idx| {
        if (used_orig[idx]) {
            next[pos] = cl;
            pos += 1;
        } else {
            allocator.free(cl);
        }
    }
    allocator.free(old);
    clauses_inout.* = next;
}

/// Trims an `OwnedProofBundle` (`SmtProof`) in-place: prunes dead steps/deletions, unused original CNF
/// clauses, and unreferenced `smt_euf_atoms` / `smt_lia_atoms` dictionary entries!
pub fn trimSmtBundleInPlace(bundle: *OwnedProofBundle) Allocator.Error!void {
    if (bundle.cert != .smt or bundle.cert.smt.steps.len == 0) return;
    const allocator = bundle.allocator;
    const used_orig = try allocator.alloc(bool, bundle.clauses.len);
    defer allocator.free(used_orig);

    const orig_views: []const []const u32 = @ptrCast(bundle.clauses);
    var mut_steps: []proof.SmtStep = @constCast(bundle.cert.smt.steps);
    try trimSmtStepsInPlaceEx(allocator, orig_views, &mut_steps, used_orig);
    bundle.cert.smt.steps = mut_steps;
    try pruneOwnedClausesInPlace(allocator, &bundle.clauses, used_orig);

    // Prune `smt_euf_atoms` & `smt_lia_atoms` whose `sat_var` never appears in surviving clauses/steps:
    if (bundle.smt_euf_atoms.len > 0 or bundle.smt_lia_atoms.len > 0) {
        var ref_vars: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer ref_vars.deinit(allocator);
        for (bundle.clauses) |cl| {
            for (cl) |l| try ref_vars.put(allocator, l >> 1, {});
        }
        for (bundle.cert.smt.steps) |st| switch (st) {
            .rup_add, .rup_del => |lits| for (lits) |l| try ref_vars.put(allocator, l >> 1, {}),
            .euf_lemma => |el| for (el.clause) |l| try ref_vars.put(allocator, l >> 1, {}),
            .lia_lemma => |ll| for (ll.clause) |l| try ref_vars.put(allocator, l >> 1, {}),
            .no_bridge => |nb| {
                try ref_vars.put(allocator, nb.eq_var, {});
                try ref_vars.put(allocator, nb.le_var, {});
                try ref_vars.put(allocator, nb.ge_var, {});
            },
        };

        if (bundle.smt_euf_atoms.len > 0) {
            var keep_euf: usize = 0;
            for (bundle.smt_euf_atoms) |ea| {
                if (ref_vars.contains(ea.sat_var)) keep_euf += 1;
            }
            if (keep_euf < bundle.smt_euf_atoms.len) {
                const new_euf: []proof.SmtEufAtom = if (keep_euf == 0) &.{} else try allocator.alloc(proof.SmtEufAtom, keep_euf);
                var ep: usize = 0;
                for (bundle.smt_euf_atoms) |ea| {
                    if (ref_vars.contains(ea.sat_var)) {
                        new_euf[ep] = ea;
                        ep += 1;
                    }
                }
                allocator.free(bundle.smt_euf_atoms);
                bundle.smt_euf_atoms = new_euf;
            }
        }

        if (bundle.smt_lia_atoms.len > 0) {
            var keep_lia: usize = 0;
            for (bundle.smt_lia_atoms) |la| {
                if (ref_vars.contains(la.sat_var)) keep_lia += 1;
            }
            if (keep_lia < bundle.smt_lia_atoms.len) {
                const new_lia: []proof.SmtLiaAtom = if (keep_lia == 0) &.{} else try allocator.alloc(proof.SmtLiaAtom, keep_lia);
                var lp: usize = 0;
                for (bundle.smt_lia_atoms) |la| {
                    if (ref_vars.contains(la.sat_var)) {
                        new_lia[lp] = la;
                        lp += 1;
                    } else {
                        allocator.free(la.terms);
                    }
                }
                allocator.free(bundle.smt_lia_atoms);
                bundle.smt_lia_atoms = new_lia;
            }
        }
    }
}

/// Auto-detects `LMPRF005` binary, `LEMMA-PROOF-V5` text, or `Alethe` S-expression proof bytes,
/// deserializes into an `OwnedProofBundle`, and independently checks soundness with `ProofChecker.verifyChecked`.
pub fn verifyProofBuffer(allocator: Allocator, bytes: []const u8) Allocator.Error!bool {
    if (bytes.len == 0) return false;
    var bundle = (if (std.mem.startsWith(u8, bytes, binary_magic))
        deserializeBinary(allocator, bytes)
    else if (std.mem.startsWith(u8, bytes, text_header))
        deserializeText(allocator, bytes)
    else
        deserializeAlethe(allocator, bytes)) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return false,
    };
    defer bundle.deinit();
    return bundle.verifyChecked();
}
