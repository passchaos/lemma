//! `lemma` — Zero-dependency Zig 0.16 symbolic constraint & proof-producing SMT solver library.

pub const expr = @import("expr.zig");
pub const analyzer = @import("analyzer.zig");
pub const proof = @import("proof.zig");
pub const lia = @import("lia.zig");
pub const ilp = @import("ilp.zig");
pub const compiler = @import("compiler.zig");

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

test {
    _ = @import("tests.zig");
}
