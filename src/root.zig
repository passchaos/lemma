//! `lemma` — Zero-dependency Zig 0.16 symbolic constraint & proof-producing CDCL(T) SMT solver library.

// Phase 1 modules
pub const expr = @import("expr.zig");
pub const analyzer = @import("analyzer.zig");
pub const proof = @import("proof.zig");
pub const lia = @import("lia.zig");
pub const ilp = @import("ilp.zig");
pub const compiler = @import("compiler.zig");

// Phase 2 CDCL(T) SMT modules
pub const sat = @import("sat.zig");
pub const euf = @import("euf.zig");
pub const bv = @import("bv.zig");
pub const smt = @import("smt.zig");
pub const smtlib = @import("smtlib.zig");

pub const ExprArena = expr.ExprArena;
pub const ExprId = expr.ExprId;
pub const VarId = expr.VarId;
pub const AffineTerm = expr.AffineTerm;

pub const Interval = analyzer.Interval;
pub const Modular = analyzer.Modular;
pub const ValueInfo = analyzer.ValueInfo;
pub const TriBool = analyzer.TriBool;
pub const Analyzer = analyzer.Analyzer;

pub const ProofCertificate = proof.ProofCertificate;
pub const ProofChecker = proof.ProofChecker;

pub const LiaSolver = lia.LiaSolver;
pub const Model = lia.Model;
pub const LiaResult = lia.Result;

pub const IlpSolver = ilp.IlpSolver;
pub const IlpResult = ilp.IlpResult;

pub const SatSolver = sat.SatSolver;
pub const EufSolver = euf.EufSolver;
pub const BvBuilder = bv.BvBuilder;
pub const BvVal = bv.BvVal;
pub const SmtSolver = smt.SmtSolver;
pub const SmtLibRunner = smtlib.SmtLibRunner;

test {
    _ = @import("tests.zig");
}
