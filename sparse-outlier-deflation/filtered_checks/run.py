"""Replay both setup algorithms and test exact and binary64 arithmetic."""
import argparse
import csv
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
from time import perf_counter_ns
from decimal import Decimal, localcontext

import census
import refinement
import wedges

from terminal import Terminal
from fixtures import fixtures, stress_cases
import reference as ref

HERE = Path(__file__).resolve().parent


def digest(M):
    # Hex avoids decimal conversion limits on very large rational witnesses.
    s = ";".join(",".join(f"{x.numerator:x}/{x.denominator:x}" for x in row) for row in M)
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def max_bits(A):
    return max((max(x.numerator.bit_length(), x.denominator.bit_length())
                for row in A for x in row), default=0)


def slots(case, r, overflow, iterations, shifted):
    """Independent formula ledger. Dot sums and sparse outputs start at zero."""
    m, d = case["shape"]
    D, N = len(case["sign_bits"]), len(case["coo"])
    walsh = 0 if overflow else D*(D.bit_length() + int(case["mode"] == "normalized"))
    T = 4*N + m + 2
    F = walsh + 10*case["L"]*T
    apply = 2*F + 4*N + 2*r*r + 2*d + 1
    return dict(
        moments=r*(3*walsh + (20*case["L"]+1)*T + 1 + 4*r),
        fused=r*(2*F + 4*N + 2*m + 2*r),
        inverse=4*r**3+r*(4*r*r+2*r+2),
        apply=apply,
        pcg=(0 if shifted else 2*N) + iterations*(apply + 4*N + 2*d*shifted + 8*d + 1)
        + (iterations-1)*(2*d+1))


def execute(case, timings):
    source = ref.verify_sampling(case)
    t = Terminal(case)
    log = {}

    def stage(name, function):
        t.a.clear()
        start = perf_counter_ns()
        output = function()
        timings.append((case["name"], name, perf_counter_ns()-start))
        log[name] = t.a.counts.copy()
        return output

    shifted = t.m != len(source) or t.d != len(source)
    b = list(map(Q, case["rhs"]))
    M, N, K = stage("moments", t.moments)
    direct_K = stage("fused", t.basis_core)
    Kinv = stage("inverse", lambda: t.a.inverse(K))
    applied = stage("apply", lambda: t.apply(Kinv, b))
    x, iterations = stage("pcg", lambda: t.solve(Kinv, b, shifted))
    n = len(source)
    full_b = list(map(Q, case["physical_rhs"]))
    sparse_source = [(i, j, a) for i, row in enumerate(source) for j, a in enumerate(row) if a]
    expected = slots(case, t.r, t.overflow, iterations, shifted)
    if shifted:
        physical, steps = stage("lifted_pcg", lambda: t.physical(Kinv, sparse_source, full_b))
        N0 = len(sparse_source)
        tail = n - t.d + int(t.d < n)
        expected["lifted_pcg"] = (2*N0 + steps*(expected["apply"] + tail + 4*N0 + 8*n + 1)
                                  + (steps-1)*(2*n+1))
    else:
        physical, steps = x, iterations
    assert physical == ref.matvec(ref.inv(source), full_b)
    assert ref.matvec(source, physical) == full_b
    measured = {name: sum(counts.values()) for name, counts in log.items()}
    assert measured == expected, (case["name"], measured, expected)
    M0, N0, K0, P, G = ref.direct(case, t.r)
    assert (M, N, K) == (M0, N0, K0) and direct_K == K
    assert Kinv == ref.inv(K)
    Pinv = ref.inv(P)
    assert applied == ref.matvec(Pinv, b)
    # Compare all columns, in addition to the measured right-hand side.
    for j, e in enumerate(ref.eye(t.d)):
        assert t.apply(Kinv, e) == [row[j] for row in Pinv]
    x0 = ref.reference_solve(case, shifted, b)
    assert x == x0
    assert ref.matvec(G if shifted else source, x) == b
    rho = ref.integer_upper(G, P)
    if case["quality"] == "good":
        assert rho <= 33
    if case["quality"] == "miss":
        assert rho > 113
    return dict(name=case["name"], shape=case["shape"], source_n=len(source), nnz=len(t.coo),
                order=t.D, retained=len(t.idx), width=t.r, overflow=t.overflow,
                bits=t.bits, system=("shifted" if shifted else "physical"),
                max_core_bits=max_bits(K), max_inverse_bits=max_bits(Kinv),
                least_gram_upper=rho, iterations=iterations, solution=list(map(str, x)),
                physical_solution=list(map(str, physical)), physical_iterations=steps,
                lhs_residual_squared="0", moments_sha256=[digest(M), digest(N)],
                core_sha256=digest(K), inverse_sha256=digest(Kinv), apply_sha256=digest([applied]),
                counts=log, slots=measured)


def rel(y, yref):
    # Exact squared error before conversion to a decimal log avoids overflow.
    diff = [Q(y0)-a for y0, a in zip(y, yref, strict=True)]
    q = ref.dot(diff, diff)/ref.dot(yref, yref)
    if not q:
        return "exact", False
    with localcontext() as ctx:
        ctx.prec = 32
        value = (Decimal(q.numerator)/Decimal(q.denominator)).log10()/2
    return f"{value:.6f}", q >= Q(1, 10**12)


def stress(case):
    ref.verify_sampling(case)
    t = Terminal(case)
    b = list(map(Q, case["rhs"]))
    _, _, K = t.moments()
    J = t.a.inverse(K)
    yref = t.apply(J, b)
    _, _, K0, P, _ = ref.direct(case, t.r)
    assert K == K0 and yref == ref.matvec(ref.inv(P), b)
    h = Terminal(case, float)
    row = dict(case=case["name"], m=t.m, d=t.d, L=t.L, core_bits=max_bits(K),
               status="ok", relative_error_log10="", computed_first="",
               exact_first=f"{float(yref[0]):.8g}", rounded_inverse_log10="")
    # One diagnostic control feeds an independently rounded exact K inverse
    # to the same binary64 filter. No such values enter the tested algorithm.
    try:
        yr = h.apply([list(map(float, r)) for r in J], list(map(float, b)))
        row["rounded_inverse_log10"] = rel(yr, yref)[0]
    except (OverflowError, ZeroDivisionError) as exc:
        row["rounded_inverse_log10"] = type(exc).__name__
    try:
        stage = "moments"
        _, _, Kf = h.moments()
        stage = "inverse"
        Jf = h.a.inverse(Kf)
        stage = "apply"
        y = h.apply(Jf, list(map(float, b)))
        row["computed_first"] = f"{y[0]:.8g}"
        row["relative_error_log10"], bad = rel(y, yref)
        if bad:
            row["status"] = "relative_error_ge_1e-6"
    except (OverflowError, ZeroDivisionError) as exc:
        row["status"] = f"{stage}_{type(exc).__name__}"
    return row


def save_csv(path, rows):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=HERE/"results")
    ap.add_argument("--time", action="store_true")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    args.out.mkdir(parents=True, exist_ok=True)
    cases = json.loads((HERE/"cases.json").read_text())
    assert cases == list(fixtures())
    times = []
    rows = [execute(c, times) for c in cases]
    (args.out/"terminal.json").write_text(json.dumps(rows, indent=2) + "\n")
    binary = [stress(c) for c in stress_cases()]
    save_csv(args.out/"binary64.csv", binary)
    (args.out/"wedges.json").write_text(json.dumps(wedges.results(), indent=2) + "\n")
    (args.out/"census.json").write_text(json.dumps(census.report(), indent=2) + "\n")
    (args.out/"refinement.json").write_text(json.dumps(refinement.report(), indent=2) + "\n")
    if args.time:
        save_csv(args.out/"timings.csv", [dict(case=c, kernel=k, elapsed_ns=t) for c, k, t in times])
    print(f"{len(rows)} exact terminals, {len(binary)} binary64 comparisons")


if __name__ == "__main__":
    main()
