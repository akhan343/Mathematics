#!/usr/bin/env python3
"""Exact reduced-constant checks for the Lean Newton and doubling kernels."""
import argparse
import json
import platform
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter

from lean_variant import Slots, Prepared, inverse_steps, Normal, solve
from verify import add, inverse, scale, mm, mv, tr, ident, rnd, positive


def q(x, U, B):
    # Independent integer-quotient oracle, upper half ties included.
    return rnd(max(-2**U, min(2**U, x)), B)


def fixed(A, U, B):
    return [[q(a, U, B) for a in row] for row in A]


def bounds(n, U, B, D):
    w = D+2*(U+B+1)
    scalar = B + 5*(U+B) + 16
    setup = n*n*scalar+w+2+2*n*n
    act = n*scalar + w + 2*n + n*(4*w+15) + B + 1+n
    comparisons = n*n*(U+B+4)
    act_tests = n*(U+B+4+w+2)
    return setup, act, comparisons, act_tests


def inverse_check(name, K, p, U, B, expect=True):
    n, m = len(K), Slots()
    exact = inverse(K)
    initial = scale(F(1, 2**(4*p)), ident(n))
    E = fixed(K, U, B)
    oracle = initial
    snapshots = 0
    for step, X in enumerate(inverse_steps(m, K, p, U, B)):
        if step:
            T = fixed(oracle, U, B)
            oracle = add(scale(2, oracle), scale(-1, mm(T, fixed(mm(E, T), U, B))))
        assert X == oracle
        snapshots += 1
    assert snapshots == 8*p+1
    err = max((abs(a-b) for u, v in zip(X, exact) for a, b in zip(u, v)), default=F(0))
    assert (err <= F(1, 2**p)) == expect
    setup, act, ac, bc = bounds(n, U, B, 2*p)
    limit = 4*p+n*n+8*p*(2*(setup+n*act)+2*n*n)
    assert m.ops <= limit
    assert m.tests == 16*p*(ac+n*bc)
    assert m.calls == 16*p*n
    return X, dict(name=name, n=n, p=p, U=U, B=B, steps=8*p, slot_cap=limit,
                   target_met=expect, max_error=str(err), **m.result())


def calibration():
    """Intentional half ties and clipping on both sides of zero."""
    U, B, D = 3, 3, 2
    A = [[F(-1,16), F(1,16)], [F(3,16), F(-3,16)]]
    assert fixed(A,U,B) == [[F(0), F(1,8)], [F(1,4), F(-1,8)]]
    m = Slots()
    w = Prepared(m, A, U, B, D)
    for v in ([F(-1,16), F(1,16)], [F(2**1000), F(-2**1000)], [8, -8]):
        assert w.act(v) == mv(fixed(A,U,B), [q(x,U,B) for x in v])
    a, b, c, d = bounds(2, U, B, D)
    assert m.ops <= a+3*b and m.tests == c+3*d and m.clips == 2
    return m.result()


def plus(x, y, f=1, g=1):
    return [f*a+g*b for a, b in zip(x, y)]


def poly(T, v, degree):
    """Ordinary degree-by-degree recurrence with no doubling."""
    z, y = v, mv(T, v)
    for _ in range(1, degree):
        z, y = y, plus(mv(T, y), z, 2, -1)
    return y


def energy(x):
    return sum(a*a for a in x)


def solve_check(name, A, b, D, U, B, depth):
    n = len(A)
    lo, hi = F(1,16), F(2)
    I = ident(n)
    G = mm(tr(A), A)
    P = add(I, scale(F(1,2), G))
    Q = inverse(P)
    assert positive(add(G, scale(-lo, P))) and positive(add(scale(hi, P), scale(-1, G)))
    K = add(scale(2,I), mm(A,tr(A)))
    assert Q == add(I, scale(-1, mm(mm(tr(A), inverse(K)), A)))
    coords = [(i,j,a) for i,row in enumerate(A) for j,a in enumerate(row) if a]
    m = Slots()
    op = Normal(m, coords, D, U, B, 4)
    rhs = op.sparse(b, True)
    answer = solve(op, lo, hi, depth, rhs)

    # Verify the computed nonlinear solution via the composed error map.
    DR = fixed(D, U, B)
    def callback(x):
        peak = max(map(abs, x))
        if not peak:
            return [F(0)]*n
        z = [u/peak for u in x]
        y = mv(DR, [q(a,U,B) for a in mv(A,z)])
        return plus(z, mv(tr(A),y), peak, -peak)

    c = (hi+lo)/(hi-lo)
    scalar = [poly([[c]],[F(1)],2**j)[0] for j in range(depth+1)]
    def err(x, i, action):
        if i == 0:
            return plus(x, action(mv(G,x)), 1, -2/(hi+lo))
        alpha = 1+1/scalar[i]
        return plus(x, err(err(x,i-1,action), i-1,action), 1-alpha, alpha)

    solution = mv(inverse(A), b)
    assert answer == plus(solution, err(solution,depth,callback), 1, -1)
    # Verify the exact linear comparison iterate against a Chebyshev polynomial.
    Z = add(scale(c, I), scale(-2/(hi-lo), mm(Q, G)))
    ideal = [a/scalar[depth] for a in poly(Z,solution,2**depth)]
    assert ideal == err(solution, depth, lambda v: mv(Q,v))
    residual = plus(mv(A,answer), b, 1, -1)
    ratio = energy(residual)/energy(b) if energy(b) else F(0)
    if energy(b) and B >= 40 and depth >= 5:
        assert ratio < F(1,10**8)
    if not energy(b):
        assert answer == [0]*n and m.zero_peaks == 2**depth

    # Counts start with the supplied D, then include setup, A^T b, and solve.
    setup, act, ac, bc = bounds(n,U,B,4)
    N = len(coords)
    one = 4*N+act+7*n+3+n+3
    for i in range(depth):
        one = 2*one+4*N+3*n+3*i+12
    cap = setup+2*N+one
    assert m.ops <= cap and m.calls == 2**depth
    assert m.tests == ac + 2**depth*(bc+2*n+1)
    return answer, dict(name=name, U=U, B=B, depth=depth, degree=2**depth,
                        rel_residual_squared=str(ratio) if energy(b) else None,
                        slot_cap=cap, **m.result())


def nonlinear():
    """A positive-homogeneous callback can fail to preserve addition."""
    A = [[1,3],[0,-1]]
    D = inverse(add(scale(2,ident(2)),mm(A,tr(A))))
    m = Slots()
    callback = Normal(m, [(0,0,1),(0,1,3),(1,1,-1)], D, 12, 8, 4)
    u, v = [1,0], [0,3]
    defect = plus(callback.q(plus(u,v)), plus(callback.q(u),callback.q(v)), 1, -1)
    assert defect == [F(7,16384), F(7,8192)]
    setup, act, ac, bc = bounds(2,12,8,4)
    assert m.ops <= setup+3*(12+act+7*2+3)
    assert m.tests == ac+3*(bc+5)
    return dict(additivity_defect=list(map(str,defect)), **m.result())


def run():
    rows = dict(calibration=calibration(), nonlinear=nonlinear(), inverse=[], solve=[])
    for name, K, p, U, B, target in [
        ("empty", [], 10, 14, 60, True),
        ("negative_offdiag", [[F(5,3),F(-1,4)],[F(-1,4),F(7,5)]],10,14,64,True),
        ("endpoints", [[F(1,1024),0],[0,1024]],10,14,72,True),
        ("lost_eigenvalue", [[F(1,1024),0],[0,1024]],10,14,4,False),
        ("clipped", [[16,0],[0,1]],4,2,20,False)]:
        _, row = inverse_check(name, K, p, U, B, target)
        rows["inverse"].append(row)
    for name, A in [("negative", [[-1,0],[0,-2]]),
                    ("nonnormal", [[1,3],[0,-1]]),
                    ("mixed", [[-1,F(1,2)],[F(1,3),-1]])]:
        if name == "nonnormal":
            assert mm(A,tr(A)) != mm(tr(A),A)
        K = add(scale(2,ident(2)), mm(A,tr(A)))
        D, row = inverse_check(name, K, 10, 14, 64)
        rows["inverse"].append(row)
        b = [F(-7,5),F(3,7)]
        for B, depth in ((8,5),(48,0),(48,2),(48,5)):
            x, row = solve_check(name,A,b,D,12,B,depth)
            rows["solve"].append(row)
        scale_b = F(1,2**130)
        y, row = solve_check(name+"_tiny",A,[a*scale_b for a in b],D,12,48,5)
        assert y == [a*scale_b for a in x]
        rows["solve"].append(row)
        _, row = solve_check(name+"_zero",A,[F(0),F(0)],D,12,48,3)
        rows["solve"].append(row)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path)
    group.add_argument("--check", type=Path)
    args = ap.parse_args()
    start = perf_counter()
    rows = run()
    elapsed = round(perf_counter()-start,6)
    print(len(rows["inverse"]), "inverse cases,", len(rows["solve"]), "doubling cases,",
          elapsed, "seconds including reference checks")
    if args.output:
        data = dict(checks=rows, python=platform.python_version(),
                    wall_seconds_including_oracles=elapsed)
        args.output.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    if args.check:
        saved = json.loads(args.check.read_text())
        assert rows == saved["checks"]
        print("All deterministic fields match.")
