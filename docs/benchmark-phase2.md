# `lemma` Phase 2 Benchmark Report (`ReleaseFast`)

- **Toolchain**: Zig `0.16.0` (`/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig`), zero external dependencies
- **Target**: `aarch64-linux` native (`-Doptimize=ReleaseFast`)
- **Command**: `zig build bench -Doptimize=ReleaseFast`
- **Host comparison note**: `z3` is not installed on this host; all workloads below are reproducible via `zig build bench -Doptimize=ReleaseFast` and standard SMT-LIB2 scripts via `SmtLibRunner`.

## Phase 2 CDCL(T) SMT Microbenchmarks

| Workload | Iterations | Latency (µs/op) | Latency (ns/op) | Throughput (ops/s) |
| --- | ---: | ---: | ---: | ---: |
| `QF_BV` BF16 16-bit pack/unpack universal proof (AIG + Tseitin + CDCL) | 2,000 | **0.589 µs** | 589.1 ns | ~1,697,500 |
| `EufSolver` 16-node congruence + O(log N) LCA explanation + backtrack | 5,000 | **3.710 µs** | 3,710.1 ns | ~269,500 |
| `SatSolver` PHP(5,4) CDCL UNSAT (20 vars, 45 clauses) | 1,000 | **13.944 µs** | 13,943.7 ns | ~71,700 |
| `SMT-LIB2` `QF_LIA` disjunctive + `push`/`pop` (parse + CDCL(T) + Farkas) | 1,000 | **27.545 µs** | 27,545.4 ns | ~36,300 |
| `SatSolver` PHP(5,4) UNSAT + independent DRAT/RUP `ProofChecker` | 200 | **31.283 µs** | 31,282.5 ns | ~31,960 |
| `SMT-LIB2` `QF_UFLIA` Nelson–Oppen 3-pigeonhole UNSAT (splitting-on-demand) | 500 | **342.757 µs** | 342,756.8 ns | ~2,918 |
| `QF_BV` 32-bit Hacker's Delight `(x^y) + 2*(x&y) == x + y` universal proof ($2^{64}$ inputs) | 200 | **3,808.080 µs** | 3,808,080.3 ns | ~263 |

## Phase 1 Regression Check (Same `ReleaseFast` Run)

| Workload | Iterations | Latency (µs/op) | Latency (ns/op) |
| --- | ---: | ---: | ---: |
| `verifyMbarrierProtocol` (6 phases, 2 barriers) | 20,000 | **0.504 µs** | 504.5 ns |
| `Analyzer` hot query (symbolic K-tail + 16B align, 0-alloc) | 100,000 | **1.701 µs** | 1,700.8 ns |
| `LiaSolver` Gomory-cut UNSAT + `ProofChecker` | 2,000 | **4.938 µs** | 4,938.1 ns |
| `verifyTmaAndVectorAlignment` (symbolic BF16) | 5,000 | **17.534 µs** | 17,534.4 ns |
| `verifyViewInjectivity` (3D transposed + verified proofs) | 2,000 | **21.187 µs** | 21,187.3 ns |
| `verifyViewInjectivity` (coprime `[4,3]` strides `[3,4]` + verified proofs) | 2,000 | **23.620 µs** | 23,620.2 ns |
| `IlpSolver` E-Graph DAG extraction (8c/16n/3r) | 1,000 | **29.231 µs** | 29,231.5 ns |
| `IlpSolver` SPMD sharding (6 ops × 3 strategies, memory budget + resharding) | 500 | **930.010 µs** | 930,010.0 ns |

## Key Performance Takeaways
- **Structural AIG hashing** collapses bit-packing equivalence proofs (like BF16 sign/exponent/mantissa pack-unpack) in **589 ns** before SAT even branches.
- **2-Watched-Literal blocking literals + inline binary-clause fast path + EVSIDS + 1-UIP recursive minimization** solves PHP(5,4) in **13.9 µs** and produces independently RUP-verified proofs in **31.3 µs**.
- **Backtrackable union-by-size EUF + Nieuwenhuis–Oliveras proof forest** computes minimal conflict explanations and undoes 16 levels of merges in **3.7 µs**.
- **CDCL(T) + Farkas minimal conflicts + Nelson–Oppen model-based splitting-on-demand** parses and solves end-to-end SMT-LIB2 `QF_LIA` incremental scripts in **27.5 µs** and `QF_UFLIA` pigeonhole in **343 µs**.
