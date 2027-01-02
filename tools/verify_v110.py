#!/usr/bin/env python3
"""Independent CPU-only, stdlib Fraction oracles; no calls into solver arithmetic.
Checks existential BV-array aliasing, polynomial identities/feasibility, exact
resultants by Sylvester determinants, exported AlgebraicReal certificates by
Sturm, and bounded mixed-integer polyhedra by enumeration + rational intervals.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
import hashlib
import json
import math
from pathlib import Path
import random
import re
import subprocess
import time

def smt(q):
    q = Q(q)
    n = str(q.numerator) if q.numerator >= 0 else f"(- {-q.numerator})"
    return n if q.denominator == 1 else f"(/ {n} {q.denominator})"

def parse_sexprs(s):
    toks = re.findall(r"\(|\)|[^\s()]+", s)
    i = 0
    def one():
        nonlocal i
        t = toks[i]
        i += 1
        if t != "(":
            return t
        out = []
        while toks[i] != ")":
            out.append(one())
        i += 1
        return out
    out = []
    while i < len(toks):
        out.append(one())
    return out

def value(v):
    if isinstance(v, str):
        return Q(v)
    if v[0] == "_":
        return int(v[1][2:])
    if v[0] == "-":
        return -value(v[1])
    if v[0] == "/":
        return value(v[1]) / value(v[2])
    raise ValueError(v)

def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def peval(p, x):
    v = Q(0)
    for c in reversed(p):
        v = v * x + c
    return v

def pdiv(a, b):
    a, b = trim(list(a)), trim(list(b))
    q = [Q(0)] * max(0, len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        k, c = len(a) - len(b), a[-1] / b[-1]
        q[k] = c
        for j, bc in enumerate(b):
            a[k + j] -= c * bc
        trim(a)
    return trim(q), a

def pgcd(a, b):
    while b:
        a, b = b, pdiv(a, b)[1]
    return [c / a[-1] for c in a] if a else []

def sturm(p):
    p = trim(list(p))
    dp = [j * p[j] for j in range(1, len(p))]
    g = pgcd(p, dp)
    if len(g) > 1:
        p = pdiv(p, g)[0]
        dp = [j * p[j] for j in range(1, len(p))]
    seq = [p, dp]
    while seq[-1]:
        rem = pdiv(seq[-2], seq[-1])[1]
        if not rem:
            break
        seq.append([-x for x in rem])
    return [x for x in seq if x]

def variations(seq, x):
    signs = [(v > 0) - (v < 0) for v in (peval(p, x) for p in seq)]
    signs = [x for x in signs if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def roots(p, lo, hi):
    if lo == hi:
        return int(peval(p, lo) == 0)
    assert peval(p, lo) and peval(p, hi), "Sturm endpoints must not be roots"
    s = sturm(p)
    return variations(s, lo) - variations(s, hi)

def determinant(m):
    m = [list(map(Q, row)) for row in m]
    det = Q(1)
    for j in range(len(m)):
        piv = next((i for i in range(j, len(m)) if m[i][j]), None)
        if piv is None:
            return Q(0)
        if piv != j:
            m[j], m[piv] = m[piv], m[j]
            det = -det
        d = m[j][j]
        det *= d
        for i in range(j + 1, len(m)):
            f = m[i][j] / d
            for k in range(j + 1, len(m)):
                m[i][k] -= f * m[j][k]
    return det

def resultant(f, g):
    n, m = len(f) - 1, len(g) - 1
    mat = []
    for k in range(m):
        mat.append([Q(0)] * k + list(reversed(f)) + [Q(0)] * (m - 1 - k))
    for k in range(n):
        mat.append([Q(0)] * k + list(reversed(g)) + [Q(0)] * (n - 1 - k))
    return determinant(mat)

def coefficient(seed, j, second, linear):
    return (seed * (11 if second else 7) + j * (5 if linear else 3) + (2 if second else 1)) % 9 - 4

def check_raw(path):
    counts = {"resultants": 0, "algebraic_witnesses": 0}
    for line in Path(path).read_text().splitlines():
        row = json.loads(line)
        if row["kind"] == "resultant":
            seed = row["seed"]
            t = Q(seed % 7 - 3, 2)
            polys = []
            for second, degree in [(False, 3 + seed % 2), (True, 2 + (seed // 2) % 3)]:
                coeffs = []
                for j in range(degree + 1):
                    c = coefficient(seed, j, second, False)
                    if j == degree and c == 0:
                        c = 1
                    coeffs.append(Q(c) + t * coefficient(seed, j, second, True))
                polys.append(coeffs)
            assert resultant(*polys) == Q(row["value"]), row
            counts["resultants"] += 1
        elif row["kind"] == "witness":
            r, p = Q(row["r"]), Q(row["p"])
            g = [p * p, Q(0), -r, Q(0), Q(1)]
            intervals = []
            for coordinate in row["coordinates"]:
                lo, hi = Q(coordinate["lo"]), Q(coordinate["hi"])
                poly = list(map(Q, coordinate["poly"]))
                assert 0 < lo <= hi
                assert roots(poly, lo, hi) == 1
                assert roots(pgcd(poly, g), lo, hi) == 1
                intervals.append((lo, hi))
            (xl, xh), (yl, yh) = intervals
            # If x is a root of g, p/x is also a root. There is exactly one
            # root of g in the hull of its interval and y's interval, so
            # y=p/x EXACTLY. Then g(x)=0 implies x^2+y^2=r exactly.
            lo, hi = min(p / xh, yl), max(p / xl, yh)
            assert roots(g, lo, hi) == 1
            counts["algebraic_witnesses"] += 1
        else:
            raise AssertionError(row)
    assert counts == {"resultants": 96, "algebraic_witnesses": 4}, counts
    return counts

class Oracle:
    def __init__(self, binary, out):
        self.binary = str(Path(binary).resolve())
        self.out = Path(out)
        self.out.mkdir(parents=True, exist_ok=True)
        self.counts = {}
        self.unknown = []
        self.cases = []
    def case(self, pillar, script, expected, verifier=None):
        n = len(self.cases)
        casefile = self.out / "case.smt2"
        casefile.write_text(script)
        proc = subprocess.run([self.binary, str(casefile)], capture_output=True, text=True, timeout=45)
        if proc.returncode:
            raise AssertionError((pillar, n, proc.returncode, proc.stdout, proc.stderr, script))
        parsed = parse_sexprs(proc.stdout)
        got = parsed[0] if parsed else ""
        record = {"pillar": pillar, "expected": expected, "actual": got, "script": script, "stdout": proc.stdout}
        self.cases.append(record)
        if got == "unknown":
            self.unknown.append(n)
        else:
            assert got == expected, record
            if got == "sat" and verifier:
                verifier(parsed[1])
        self.counts[pillar] = self.counts.get(pillar, 0) + 1
        if n % 25 == 0:
            print(f"checked {n+1} cases", flush=True)

def pillar_a(o):
    rng = random.Random(11001)
    for i in range(160):
        width = [4, 5, 8, 64][i % 4]
        mod = 1 << width
        aa, bb = rng.randrange(1, 17), rng.randrange(1, 17)
        c, d = rng.randrange(mod), rng.randrange(mod)
        expected_sat = (d - c) % math.gcd(aa, bb, mod) == 0
        if width <= 5:
            # Exhaustive finite-domain reference as well as the congruence oracle.
            assert expected_sat == any((aa*x+c-bb*y-d) % mod == 0 for x in range(mod) for y in range(mod))
        p = f"(bvadd (bvmul (_ bv{aa % mod} {width}) x) (_ bv{c} {width}))"
        q = f"(bvadd (bvmul (_ bv{bb % mod} {width}) y) (_ bv{d} {width}))"
        # For an unconstrained base array this disequality is satisfiable iff p=q.
        script = f"""(set-logic QF_ABV)
(declare-const x (_ BitVec {width})) (declare-const y (_ BitVec {width}))
(declare-const a (Array (_ BitVec {width}) (_ BitVec 8)))
(define-fun p () (_ BitVec {width}) {p}) (define-fun q () (_ BitVec {width}) {q})
(assert (distinct (select (store a p #x5a) q) (select a q))) (check-sat)
"""
        if expected_sat:
            script += "(get-value (x y p q (select a q) (select (store a p #x5a) q)))\n"
        def verify(entries, aa=aa, bb=bb, c=c, d=d, mod=mod):
            x, y, pv, qv, old, new = map(lambda e: value(e[1]), entries)
            assert pv == (aa*x+c) % mod and qv == (bb*y+d) % mod
            assert pv == qv and new == 90 and old != new
        o.case("A_array_alias", script, "sat" if expected_sat else "unsat", verify)

    # Exact pinned byte reconstruction and modular wraparound SAT models.
    for i in range(32):
        width = [16, 32, 64, 128][i % 4]
        n = rng.getrandbits(width)
        half = width // 2
        script = f"""(set-logic QF_ABV)
(declare-const x (_ BitVec {width}))
(declare-const a (Array (_ BitVec {width}) (_ BitVec 8)))
(assert (= x (_ bv{n} {width})))
(define-fun y () (_ BitVec {width}) (concat ((_ extract {width-1} {half}) x) ((_ extract {half-1} 0) x)))
(assert (= (select (store a y #xab) x) #xab))
(check-sat) (get-value (x y (select (store a y #xab) x)))
"""
        def verify(entries, n=n):
            vals = [value(e[1]) for e in entries]
            assert vals == [n, n, 171], vals
        o.case("A_bytes_model", script, "sat", verify)

def pillar_b(o):
    rng = random.Random(11002)
    # Circle/ellipse plus product: eliminate y=p/x to obtain
    # a*x^4-r*x^2+b*p^2=0. Positive solutions iff r>0 and
    # r^2>=4*a*b*p^2, a,b,p>0. All checks are Fraction comparisons.
    for i in range(64):
        a, b = Q(rng.randrange(1, 4)), Q(rng.randrange(1, 4))
        p = Q(rng.randrange(1, 5), rng.randrange(1, 4))
        r = Q(rng.randrange(1, 15), rng.randrange(1, 4))
        sat = r*r >= 4*a*b*p*p
        script = f"""(set-logic QF_NRA) (declare-const x Real) (declare-const y Real)
(assert (= (+ (* {smt(a)} x x) (* {smt(b)} y y)) {smt(r)}))
(assert (= (* x y) {smt(p)})) (assert (> x 0.0)) (assert (> y 0.0)) (check-sat)
"""
        o.case("B_ellipse_product", script, "sat" if sat else "unsat")
    for i in range(32):
        dim = 3 + i % 2
        lower = [Q(1) for _ in range(dim)]
        radius = Q(dim) + Q((i % 3) - 1, 2)
        strict = i % 4 == 0
        sat = radius > dim if strict else radius >= dim
        names = [f"x{j}" for j in range(dim)]
        script = "(set-logic QF_NRA) " + " ".join(f"(declare-const {x} Real)" for x in names)
        script += f" (assert (= (+ {' '.join(f'(* {x} {x})' for x in names)}) {smt(radius)}))"
        script += " " + " ".join(f"(assert ({'>' if strict and j==0 else '>='} {x} 1.0))" for j,x in enumerate(names))
        script += " (check-sat)"
        o.case("B_3D4D_barrier", script, "sat" if sat else "unsat")
    for i in range(16):
        u = Q((i % 5) - 1)
        p = Q(1, 1 + i % 3)
        script = f"""(set-logic QF_NRA) (declare-const x Real) (declare-const y Real)
(assert (= (* (- (* x x) {smt(u)}) (- (* x x) {smt(u)})) 0.0))
(assert (= (* x y) {smt(p)})) (assert (> x 0.0)) (check-sat)
"""
        o.case("B_repeated_factor", script, "sat" if u > 0 else "unsat")

def feasible(rows, ints):
    lo, hi, ls, hs = Q(-2), Q(2), False, False
    for coeffs, c, rhs, strict in rows:
        rem = rhs - sum(Q(x)*y for x,y in zip(coeffs, ints))
        if not c:
            if not (0 < rem if strict else 0 <= rem):
                return False
        elif c > 0:
            bound = rem / c
            if bound < hi:
                hi, hs = bound, strict
            elif bound == hi:
                hs |= strict
        else:
            bound = rem / c
            if bound > lo:
                lo, ls = bound, strict
            elif bound == lo:
                ls |= strict
    return lo < hi or (lo == hi and not ls and not hs)

def pillar_c(o):
    rng = random.Random(11003)
    for i in range(160):
        mixed = i % 2 == 1
        dim = 2 + (i % 4 == 0)
        names = [f"x{j}" for j in range(dim)]
        rows = []
        for _ in range(3 + i % 3):
            coeffs = tuple(rng.randrange(-4, 5) for _ in names)
            c = Q(rng.randrange(-3, 4), rng.randrange(1, 4)) if mixed else Q(0)
            rhs = Q(rng.randrange(-6, 7), rng.randrange(1, 4))
            rows.append((coeffs, c, rhs, rng.randrange(4) == 0))
        sat = any(feasible(rows, values) for values in product(range(-2, 3), repeat=dim))
        script = f"(set-logic {'QF_LIRA' if mixed else 'QF_LIA'}) "
        script += " ".join(f"(declare-const {x} Int)" for x in names)
        if mixed:
            script += " (declare-const r Real) (assert (and (>= r (- 2.0)) (<= r 2.0)))"
        script += " " + " ".join(f"(assert (and (>= {x} (- 2)) (<= {x} 2)))" for x in names)
        for coeffs, c, rhs, strict in rows:
            # Integer-sort LIA rows use cleared denominators; no coercion to Real.
            den = math.lcm(rhs.denominator, c.denominator) if not mixed else 1
            ts = [f"(* {smt(Q(v)*den)} {f'(to_real {x})' if mixed else x})" for x,v in zip(names, coeffs)]
            if mixed:
                ts.append(f"(* {smt(c)} r)")
            script += f" (assert ({'<' if strict else '<='} (+ {' '.join(ts)}) {smt(rhs*den)}))"
        script += " (check-sat)"
        if sat:
            script += f" (get-value ({' '.join(names)}{' r' if mixed else ''}))"
        def verify(entries, rows=rows, dim=dim, mixed=mixed):
            vals = [value(e[1]) for e in entries]
            ints = vals[:dim]
            rr = vals[-1] if mixed else Q(0)
            assert all(v.denominator == 1 and -2 <= v <= 2 for v in ints)
            assert -2 <= rr <= 2
            for coeffs, c, rhs, strict in rows:
                lhs = sum(Q(v)*x for v,x in zip(coeffs, ints)) + c*rr
                assert lhs < rhs if strict else lhs <= rhs
        o.case("C_LIRA" if mixed else "C_LIA", script, "sat" if sat else "unsat", verify)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", required=True)
    ap.add_argument("--exact-raw", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    start = time.monotonic()
    o = Oracle(args.binary, args.out)
    raw_counts = check_raw(args.exact_raw)
    try:
        pillar_a(o)
        pillar_b(o)
        pillar_c(o)
    finally:
        (o.out / "cases.json").write_text(json.dumps(o.cases, indent=2))
    summary = {
        "counts": {**raw_counts, **o.counts},
        "total": sum(raw_counts.values()) + len(o.cases),
        "unknown_indices": o.unknown,
        "false_sat": 0, "false_unsat": 0,
        "binary_sha256": hashlib.sha256(Path(args.binary).read_bytes()).hexdigest(),
        "seconds": round(time.monotonic() - start, 3),
    }
    (o.out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    assert not o.unknown, "Unknown outcomes are reported separately, not counted as passes."

if __name__ == "__main__":
    main()
