#!/usr/bin/env python3
"""Standalone exact checks. Only the imported kernels enter operation counts."""
import argparse
import hashlib
import itertools
import json
import platform
import sys
from fractions import Fraction as F
from pathlib import Path
from random import Random
from time import perf_counter

from kernels import Meter, Radix, RoundedAction, moments, newton, core_two, Filter, chebyshev


PHYSICAL_TIMES = []


# Independent unmetered reference arithmetic. No packed numbers or FWHT here.
def tr(A):
    return [list(row) for row in zip(*A)]


def mv(A, x):
    return [sum(a*b for a, b in zip(row, x)) for row in A]


def mm(A, B):
    return tr([mv(A, col) for col in tr(B)])


def scale(c, A):
    return [[c*x for x in row] for row in A]


def add(A, B):
    return [[a+b for a, b in zip(u, v)] for u, v in zip(A, B)]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(A):
    """Rational Gauss-Jordan used only as a small reference."""
    n = len(A)
    R = [list(map(F, a+e)) for a, e in zip(A, ident(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if R[j][i])
        R[j], R[i] = R[i], R[j]
        R[i] = [x/R[i][i] for x in R[i]]
        for j in range(n):
            if j != i:
                R[j] = [x-R[j][i]*y for x, y in zip(R[j], R[i])]
    D = [row[n:] for row in R]
    assert mm(D, A) == ident(n)
    return D


def rnd(a, bits):
    q = F(a)*2**bits + F(1, 2)
    return F(q.numerator // q.denominator, 2**bits)


def rounded(A, bits):
    return [[rnd(x, bits) for x in row] for row in A]


def trunc(x, bits):
    y = min(2**bits, max(-2**bits, F(x)))
    return F(int(y*2**bits), 2**bits)


def test_radix():
    stats = []
    for q, w, alphabet in [(0, 0, (0,)), (4, 2, range(-4, 5)),
                           (6, 19, (-2**19, 0, 2**19)),
                           (3, 257, (-2**257, -1, 1, 2**257))]:
        m = Meter()
        R = Radix(m, q, w)
        count = 0
        for v in itertools.product(alphabet, repeat=q):
            u = R.pack(v)
            assert u == sum(x*2**(i*(w+2)) for i, x in enumerate(v))
            assert tuple(R.decode(u)) == v
            count += 1
        assert m.ops == w+3+q+count*q*(2+3*(w+2)+6)
        assert m.cmp == count*q*(w+2)
        stats.append(dict(digits=q, w=w, inputs=count, **m.totals()))
    return stats


def moment_family(n, r, ell, shift, case, seed):
    rng = Random(seed)
    d = 4
    while d < n:
        d *= 4
    c = 2**shift

    def value(i, j):
        if case == "point":
            return -c if (i, j) == (0, n-1) else 0
        if case == "zero":
            return 0
        if i == j:
            return (-1)**i*c
        if case == "hub":
            return rng.randint(-c, c) if i == 0 or j == n-1 else 0
        if case == "triangular":
            return rng.randint(-c, c) if j > i else 0
        if case == "cancellation":
            return (-1)**(i+j)*c
        return rng.randint(-c, c) if rng.random() < 0.18 else 0

    B = [[value(i, j) for j in range(n)] for i in range(n)]
    coo = [(i, j, a) for i, row in enumerate(B) for j, a in enumerate(row) if a]
    rng.shuffle(coo)
    signs = [rng.choice((-1, 1)) for _ in range(n)]
    pick = rng.sample(range(d), r)
    # Absolute coefficient bound n*(n*c)^(2z) for both z.
    w = n.bit_length()+2*(2*ell+1)*(n*c).bit_length()
    m = Meter()
    got = moments(m, n, d, coo, signs, pick, ell, w)
    logd = d.bit_length()-1
    assert m.ops == (w+3+r + 3*(d*logd+n) + 4*(2*ell+1)*len(coo)
                     + 2*r*r*(3*(w+2)+6))
    assert m.cmp == 2*r*r*(w+2)
    O = [[signs[i]*(-1)**bin(i&j).count("1") for j in pick] for i in range(n)]
    if r:
        V = O
        gram = mm(B, tr(B))
        for z in range(1, 2*ell+2):
            V = mm(gram, V)
            if z >= 2*ell:
                assert got[z-2*ell] == mm(tr(O), V)
    else:
        assert got == [[], []]
    info = dict(n=n, nnz=len(coo), d=d, r=r, ell=ell, shift=shift, w=w,
                case=case, seed=seed, **m.totals())
    return info, B, O, got


def test_moments():
    rows = []
    cases = [
        (3, 0, 3, 3, "triangular"), (4, 4, 3, 3, "zero"),
        (5, 5, 4, 7, "point"), (7, 7, 5, 3, "triangular"),
        (9, 4, 5, 10, "hub"), (11, 8, 3, 6, "cancellation"),
        (16, 16, 2, 3, "triangular"), (19, 10, 3, 3, "random"),
        (24, 3, 2, 20, "hub"), (33, 4, 10, 5, "random")]
    for i, params in enumerate(cases):
        rows.append(moment_family(*params, 1741+i)[0])
    return rows


def test_action():
    rows = []
    seed = 80311
    rng = Random(seed)
    for r, p in [(0, 8), (1, 4), (4, 2), (7, 17), (16, 20), (32, 20),
                 (64, 20), (128, 20), (8, 147)]:
        M = 2**p
        A = [[rng.choice([M, -M, F(rng.randint(-M, M), 7), F(1, M+1)])
              for _ in range(r)] for _ in range(r)]
        if A:
            A[0] = [M]*r
        mat = [[trunc(x, p) for x in row] for row in A]
        m = Meter()
        action = RoundedAction(m, A, p)
        setup = m.totals()
        w = 5*p
        assert m.ops == w+3+r+1 + (2*p+4)*r*r + 2*r*r
        assert m.cmp == (2*p+3)*r*r
        values = [[M]*r, [-M]*r, [0]*r, [(-1)**j*2**(2*p+1000) for j in range(r)],
                  [F((-1)**j, M+1) for j in range(r)],
                  [F(2*(-1)**j, M) for j in range(r)]]
        for _ in range(4):
            values.append([F(rng.randint(-M, M), rng.randint(1, M)) for _ in range(r)])
        prev = [F(1, 3)]*r
        clipped = 0
        for i in range(len(values)+3):
            v = values[i] if i < len(values) else prev
            clipped += sum(abs(x) > M for x in v)
            prev = action.apply(v)
            assert prev == mv(mat, [trunc(x, p) for x in v])
        count = len(values)+3
        cost = r*(2*p+4+2+3*(w+2)+6+1)
        cmp = r*(2*p+3+w+2)
        assert m.ops-setup["field"] == count*cost
        assert m.cmp-setup["comparisons"] == count*cmp
        rows.append(dict(r=r, p=p, seed=seed, calls=count, clipped=clipped,
                         setup_field=setup["field"], field_per_call=cost,
                         comparisons_per_call=cmp, **m.totals()))
    return rows


def run_newton(K, p, case):
    n = len(K)
    m = Meter()
    inv = inverse(K)
    E = rounded(K, 20*p)
    X = scale(F(1, 2**(p+1)), ident(n))
    t = 4*p+4
    it = newton(m, K, p)

    def check(expected):
        num, denom = next(it)
        assert scale(F(1, denom), num) == expected

    check(X)
    for _ in range(t):
        X = rounded(add(scale(2, X), scale(-1, mm(X, mm(E, X)))), 20*p)
        check(X)
    error2 = sum((x-d)**2 for u, v in zip(X, inv) for x, d in zip(u, v))
    assert error2 <= F(1, 2**(8*p))  # Frobenius is an upper bound for spectral norm.
    ans = rounded(X, p)
    check(ans)
    assert next(it, None) is None
    err = max(abs(x-d) for u, v in zip(ans, inv) for x, d in zip(u, v))
    assert err <= F(1, 2**p)
    w = 66*p+8
    search = 21*p+6
    rd = 3*search+4
    prod = 2+2+3*(w+2)+6
    assert m.ops == w+3+n+1 + n*n*(1+rd+t*(2*prod+3+rd)+rd)
    assert m.cmp == n*n*((t+2)*search + 2*t*(w+2))
    return dict(r=n, p=p, case=case, steps=t, frobenius_squared=str(error2),
                max_final_entry_error=str(err), **m.totals())


def test_newton():
    out = []
    rot = [[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]]
    for p in (5, 9, 16):
        for name, a, b in [("both_endpoints", F(1, 2**p), 2**p),
                           ("nondyadic", F(1, 7), F(1, 5)),
                           ("lower_endpoint", F(1, 2**p), F(1, 2**p))]:
            K = mm(tr(rot), mm([[a, 0], [0, b]], rot))
            out.append(run_newton(K, p, name))
    p = 8
    # Inputs lie exactly on both positive and negative rounding ties.
    tie = F(1, 2**(20*p+1))
    K = [[1+tie, -tie, F(1, 5)], [-tie, 2-tie, F(-1, 4)],
         [F(1, 5), F(-1, 4), 3]]
    out.append(run_newton(K, p, "ties"))
    # A multi-column SPD family. A Householder reflection gives a rational
    # frame, and prescribed positive eigenvalues certify the spectrum.
    for n in (1, 4, 8):
        H = [[F(int(i == j))-F(2, n) for j in range(n)] for i in range(n)]
        assert mm(H, tr(H)) == ident(n)
        eig = [[F(2)**(2*i-7) if i == j else 0 for j in range(n)] for i in range(n)]
        out.append(run_newton(mm(tr(H), mm(eig, H)), 8, "reflection"))
    return out


def positive(A):
    """Exact Sylvester test by successive scalar Schur complements."""
    assert tr(A) == A
    while A:
        pivot = A[0][0]
        if pivot <= 0:
            return False
        A = [[a - row[0]*b/pivot for a, b in zip(row[1:], A[0][1:])] for row in A[1:]]
    return True


def physical(p, degree, via_newton=False):
    # Signed permutation of an uneven diagonal. The scaling, filter,
    # and sketch draw are fixed.
    n, d, r = 5, 16, 2
    shift, ell, denominator = 3, 2, 2
    h = F(1, 16)
    signs = [1, -1, -1, 1, -1]
    pick = [0, 1]
    b = [F(1), F(-1, 2), F(1, 3), F(1, 5), F(-1, 4)]
    coo = [(i, j, a) for i, (j, a) in enumerate(zip([3, 4, 1, 0, 2],
                                                    [8, -4, 1, 1, -1]))]
    w = n.bit_length()+2*(2*ell+1)*(n*2**shift).bit_length()
    # Input includes the exact dyadic sparse entries as well as their
    # integer numerators. The counts start at this kernel boundary.
    sparse = [(i, j, F(a, 2**shift)) for i, j, a in coo]
    m = Meter()
    start = perf_counter()
    pair = moments(m, n, d, coo, signs, pick, ell, w)
    K, D = core_two(m, pair, shift, h, ell, denominator, exact=not via_newton)
    if via_newton:
        for numerator, grid in newton(m, K, p):
            pass  # keep the final pair only
        D = [[F(x, grid) for x in row] for row in numerator]
        m.ops += r*r
    q = Filter(m, n, d, sparse, signs, pick, ell, h, denominator, D, p)
    setup = m.totals()
    setup_seconds = perf_counter()-start

    # Independent direct rational construction of the entire reference operator.
    A = [[F(0)]*n for _ in range(n)]
    for i, j, a in sparse:
        A[i][j] = a
    O = [[F(signs[i]*(-1)**bin(i&j).count("1"), denominator) for j in pick]
         for i in range(n)]
    Z = scale(1/h, mm(A, tr(A)))
    W = O
    for _ in range(ell):
        W = mm(Z, W)
    Y = mm(tr(A), W)
    U = add(ident(r), mm(tr(W), W))
    assert K == add(scale(h, U), mm(tr(Y), Y))
    exact_d = inverse(K)
    if via_newton:
        assert positive(add(K, scale(F(-1, 2**p), ident(r))))
        assert positive(add(scale(2**p, ident(r)), scale(-1, K)))
        assert max(abs(x-y) for u, v in zip(D, exact_d) for x, y in zip(u, v)) <= F(1, 2**p)
    else:
        assert D == exact_d
    P = add(scale(h, ident(n)), mm(mm(Y, inverse(U)), tr(Y)))
    assert inverse(P) == scale(1/h, add(ident(n), scale(-1, mm(mm(Y, exact_d), tr(Y)))))
    G = mm(tr(A), A)
    lo, hi = F(1, 16), F(2)
    assert positive(add(G, scale(-lo, P))) and positive(add(scale(hi, P), scale(-1, G)))
    dr = [[trunc(x, p) for x in row] for row in D]
    clips = 0
    actions = 0

    def observer(arg, result):
        nonlocal clips, actions
        actions += 1
        y = mv(tr(Y), arg)
        clips += sum(abs(a) > 2**p for a in y)
        correction = mv(Y, mv(dr, [trunc(a, p) for a in y]))
        assert result == [(a-b)/h for a, b in zip(arg, correction)]

    observed = []
    start = perf_counter()
    x = chebyshev(q, b, lo, hi, degree, lambda arg, y: observed.append((arg, y)))
    solve_seconds = perf_counter()-start
    PHYSICAL_TIMES.append(dict(p=p, inverse="newton" if via_newton else "exact",
                               setup=round(setup_seconds, 7), iteration=round(solve_seconds, 7)))
    for arg, result in observed:
        observer(arg, result)
    assert actions == degree
    # Independently evaluate the recurrence with direct dense operators,
    # combining scalar factors differently from the metered path.
    rhs = mv(tr(A), b)
    cur, old = [0]*n, [0]*n
    den, previous = F(1), F(0)
    for i in range(degree):
        u = [den*a-g for a, g in zip(rhs, mv(G, cur))]
        z = mv(Y, mv(dr, [trunc(v, p) for v in mv(tr(Y), u)]))
        factor = 1 if i == 0 else 2
        old, cur = cur, [factor*((hi+lo)*v+2*(a-c)/h)/(hi-lo)-pre
                         for v, a, c, pre in zip(cur, u, z, old)]
        previous, den = den, factor*(hi+lo)*den/(hi-lo)-previous
    assert x == [a/den for a in cur]
    eta2 = sum((a-u)**2 for a, u in zip(mv(A, x), b))/sum(a*a for a in b)
    if p <= 18:
        assert clips > 0 and eta2 > 1
    if p >= 20:
        assert clips == 0
        assert eta2 < F(1, 10**12)
    logd = d.bit_length()-1
    N = len(coo)
    moment_work = w+3+r + 3*(d*logd+n) + 4*(2*ell+1)*N + 2*r*r*(3*(w+2)+6)
    inverter = 10
    extra_tests = 0
    if via_newton:
        nw, nt, searches = 66*p+8, 4*p+4, 21*p+6
        rounded_digit = 3*searches+4
        product = 4+3*(nw+2)+6
        inverter = (nw+4+r+r*r*(2+2*rounded_digit+
                    nt*(2*product+3+rounded_digit)))
        extra_tests = r*r*((nt+2)*searches+2*nt*(nw+2))
    k_work = 2*shift+4+2*ell+1+5*r*r+inverter
    pack_work = 5*p+3+r+1+(2*p+4)*r*r+2*r*r
    assert setup["field"] == moment_work+k_work+pack_work+2
    dense_cost = r*(2*p+4+2+3*(5*p+2)+6+1)
    q_cost = 4*N+2*ell*(4*N+n)+2*(d*logd+n+r)+2*n+dense_cost
    assert m.ops-setup["field"] == (2*N+6+2*n+degree*q_cost
                                    +(degree-1)*(4*N+6*n+2))
    assert m.cmp == extra_tests+2*r*r*(w+2)+(2*p+3)*r*r+degree*r*(2*p+3+5*p+2)
    return dict(n=n, nnz=N, d=d, r=r, ell=ell, h=str(h), p=p, degree=degree,
                inverse="newton" if via_newton else "exact",
                setup_field=setup["field"], q_field=q_cost, clipped=clips,
                rel_residual_squared=str(eta2), **m.totals())


def test_physical():
    return [physical(p, 48) for p in (8, 16, 18, 20, 24, 40, 48, 64, 96)] + [
        physical(24, 48, via_newton=True)]


def test_coupling():
    """One non-dyadic small core from packed Walsh moments, followed by Newton."""
    ell, shift, h, denominator = 2, 3, F(83, 57), 2
    info, B, O, pair = moment_family(5, 2, ell, shift, "hub", 991)
    m = Meter()
    K, D = core_two(m, pair, shift, h, ell, denominator)
    A = scale(F(1, 2**shift), B)
    Z = scale(1/h, mm(A, tr(A)))
    W = scale(F(1, denominator), O)
    for _ in range(ell):
        W = mm(Z, W)
    Y = mm(tr(A), W)
    assert K == add(scale(h, add(ident(2), mm(tr(W), W))), mm(tr(Y), Y))
    assert D == inverse(K)
    assert m.ops == 2*shift+4+2*ell+1+5*4+10
    p = 16
    assert positive(add(K, scale(F(-1, 2**p), ident(2))))
    assert positive(add(scale(2**p, ident(2)), scale(-1, K)))
    step = run_newton(K, p, "moments")
    return [dict(moment=info, core=m.totals(), iteration=step,
                 smallest_inverse_entry=str(min(map(min, D))))]


def main():
    if not __debug__:
        sys.exit("Assertions must be enabled. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group()
    opts.add_argument("--output", type=Path, help="save checks and timings to JSON")
    opts.add_argument("--check", type=Path, help="compare deterministic fields with a saved run")
    args = parser.parse_args()
    checks = {}
    elapsed = {}
    for suite in [test_radix, test_moments, test_action, test_newton,
                  test_physical, test_coupling]:
        name = suite.__name__[5:]
        start = perf_counter()
        checks[name] = suite()
        elapsed[name] = round(perf_counter()-start, 6)
        print(f"{name:10s} {len(checks[name]):3d} cases   {elapsed[name]:.6f} s")
    hashes = {p: hashlib.sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("kernels.py", "verify.py")}
    if args.check:
        saved = json.loads(args.check.read_text(encoding="utf-8"))
        if saved["checks"] != checks:
            sys.exit("Mismatch with saved exact values or operation counts")
        print("All deterministic results match.")
        if saved["source_sha256"] != hashes:
            print("Source hashes differ from those of the saved run.")
    if args.output:
        payload = dict(checks=checks, wall_seconds_including_oracles=elapsed,
                       physical_kernel_seconds=PHYSICAL_TIMES,
                       python=platform.python_version(), system=platform.system(),
                       machine=platform.machine(), source_sha256=hashes)
        args.output.write_text(json.dumps(payload, indent=2, sort_keys=True)+"\n",
                               encoding="utf-8")


if __name__ == "__main__":
    main()
