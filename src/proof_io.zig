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
