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

// Phase 3 QF_FP, Alive2 Rewrite Verifier, Quantifier E-Matching & Parallel Portfolio modules
pub const fp = @import("fp.zig");
pub const fp_mixed = @import("fp_mixed.zig");
pub const alive = @import("alive.zig");
pub const quant = @import("quant.zig");
pub const portfolio = @import("portfolio.zig");

// Phase 4 Arrays, Word-Level BV Opt / AIG Sweeping, MaxSMT/OMT & Nonlinear Arithmetic modules
pub const arrays = @import("arrays.zig");
pub const abv_memory = @import("abv_memory.zig");
pub const bv_opt = @import("bv_opt.zig");
pub const word_bv_opt = @import("word_bv_opt.zig");
pub const omt = @import("omt.zig");
pub const nia = @import("nia.zig");

// Phase 5 CaDiCaL-Grade Inprocessing, Algebraic Datatypes (QF_DT) & Proof Certificate I/O modules
pub const inprocess = @import("inprocess.zig");
pub const datatypes = @import("datatypes.zig");
pub const proof_io = @import("proof_io.zig");

// Phase 6 Strings/Regex (QF_SLIA), Craig Interpolation, IC3/PDR CHC & 64-bit BV SLS modules
pub const strings = @import("strings.zig");
pub const interpolant = @import("interpolant.zig");
pub const chc = @import("chc.zig");
pub const bv_sls = @import("bv_sls.zig");

// Phase 7 Z3-Grade MBQI & Standalone SMT-LIB2 CLI modules
pub const mbqi = @import("mbqi.zig");
pub const cli = @import("cli_runner.zig");

// Phase 8 Word-Level 128-Bit BV Propagation (`bv_prop`) & Multivariate `NLSAT` CAD modules
pub const bv_prop = @import("bv_prop.zig");
pub const poly = @import("poly.zig");
pub const nlsat = @import("nlsat.zig");

pub const version = "1.10.0";

// Phase 13–18 Exact Rational Simplex, Algebraic Real Sturm & Transcendental modules
pub const simplex = @import("simplex.zig");
pub const qe = @import("qe.zig");
pub const transcendental = @import("transcendental.zig");
pub const rational_simplex = @import("rational_simplex.zig");
pub const algebraic_real = @import("algebraic_real.zig");
pub const bv_simplify = @import("bv_simplify.zig");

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
pub const Solver = smtlib.SmtLibRunner;
pub const SparseTableau = simplex.SparseTableau;
pub const QeArena = qe.QeArena;
pub const QeFormulaId = qe.QeFormulaId;
pub const ModResidue = word_bv_opt.ModResidue;

pub const FpFormat = fp.FpFormat;
pub const FpVal = fp.FpVal;
pub const FpBuilder = fp.FpBuilder;
pub const QuantEngine = quant.QuantEngine;
pub const CnfFormula = portfolio.CnfFormula;
pub const PortfolioSolver = portfolio.PortfolioSolver;
pub const CubeAndConquerSolver = portfolio.CubeAndConquerSolver;

pub const ArraySolver = arrays.ArraySolver;
pub const AbvMemoryArena = abv_memory.AbvMemoryArena;
pub const MemRegion = abv_memory.MemRegion;
pub const WordBvOpt = bv_opt.WordBvOpt;
pub const WordInfo = bv_opt.WordInfo;
pub const MaxSmtOptimizer = omt.MaxSmtOptimizer;
pub const OmtOptimizer = omt.OmtOptimizer;
pub const NiaSolver = nia.NiaSolver;
pub const NraSolver = nia.NraSolver;

pub const DatatypeSolver = datatypes.DatatypeSolver;
pub const OwnedProofBundle = proof_io.OwnedProofBundle;
pub const verifyProofBuffer = proof_io.verifyProofBuffer;

pub const StringSolver = strings.StringSolver;
pub const RegexArena = strings.RegexArena;
pub const LiaPdr = chc.LiaPdr;
pub const PropPdr = chc.PropPdr;
pub const ChcSolver = chc.ChcSolver;
pub const PortfolioChc = chc.PortfolioChc;
pub const PortfolioChcResult = chc.PortfolioChcResult;
pub const PortfolioChcStrategy = chc.PortfolioChcStrategy;
pub const MultiChunkMbarrierSpec = chc.MultiChunkMbarrierSpec;
pub const verifyMultiChunkMbarrierWrapProtocol = chc.verifyMultiChunkMbarrierWrapProtocol;
pub const TransSolver = transcendental.TransSolver;
pub const RealInterval = transcendental.RealInterval;
pub const TaylorModel1D = transcendental.TaylorModel1D;
pub const TaylorModelND = transcendental.TaylorModelND;
pub const OptDirection = transcendental.OptDirection;
pub const OptStatus = transcendental.OptStatus;
pub const OptTransResult = transcendental.OptTransResult;
pub const BvSlsSolver = bv_sls.BvSlsSolver;
pub const BvPropSolver = bv_prop.BvPropSolver;
pub const BvAbsVal = bv_prop.BvAbsVal;
pub const NlsatSolver = nlsat.NlsatSolver;
pub const MultiPoly = nlsat.MultiPoly;
pub const BigInt = rational_simplex.BigInt;
pub const BigRat = rational_simplex.BigRat;
pub const DeltaRat = rational_simplex.DeltaRat;
pub const RationalSimplex = rational_simplex.RationalSimplex;
pub const FarkasCertificate = rational_simplex.FarkasCertificate;
pub const PrimalWitness = rational_simplex.PrimalWitness;
pub const RatPoly = algebraic_real.RatPoly;
pub const SturmChain = algebraic_real.SturmChain;
pub const AlgebraicReal = algebraic_real.AlgebraicReal;
pub const ExactMultiPoly = algebraic_real.ExactMultiPoly;

test {
    _ = @import("tests.zig");
    _ = @import("tests_v110.zig");
    _ = @import("bv_simplify.zig");
}
