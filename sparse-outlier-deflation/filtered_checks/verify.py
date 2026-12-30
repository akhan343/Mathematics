"""Check the archived numbers against dense rational identities and cost formulas."""
import argparse
import csv
import json
from fractions import Fraction as Q
from pathlib import Path
from typing import NamedTuple

import census
import refinement
import fixtures
import reference as ref
import run
import wedges


class Count(NamedTuple):
    add: int = 0
    sub: int = 0
    mul: int = 0
    div: int = 0

    def __add__(self, y):
        return Count(*(a+b for a, b in zip(self, y, strict=True)))

    def __rmul__(self, n):
        return Count(*(a*n for a in self))


def counts(case, r, overflow, iterations, shifted):
    """Instruction counts derived independently, by each operation type."""
    m, d = case["shape"]
    D, N = len(case["sign_bits"]), len(case["coo"])
    h = D*(D.bit_length()-1)//2
    W = Count() if overflow else Count(h, h, D*(1 + int(case["mode"] == "normalized")))
    C = Count(N, 0, N, 0)
    ell = 10*case["L"]
    T = 2*C + Count(0, 0, m+1, 1)
    F = W + ell*T
    moments = r*(3*W + (2*ell+1)*T + Count(2*r, 0, 2*r+1, 0))
    fused = r*(2*F + 2*C + Count(m+r, 0, m+r, 0))
    inverse = Count(2*r**3, 0, 2*r**3) + r*Count(r*r+1, r+r*r, 2*r*r+r, 1)
    apply = 2*F + 2*C + Count(r*r, d, r*r+d, 1)
    normal = 2*C + (Count(d, 0, d) if shifted else Count())
    loop = normal + apply + Count(3*d, d, 4*d, 1)
    pcg = (Count() if shifted else C) + iterations*loop + (iterations-1)*Count(d, 0, d, 1)
    return {key: val._asdict() for key, val in
            dict(moments=moments, fused=fused, inverse=inverse, apply=apply, pcg=pcg).items()}


def terminal(case, out):
    A = ref.verify_sampling(case)
    m, d = case["shape"]
    D = len(case["sign_bits"])
    retained = sum("1" not in word for word in case["words"])
    r = case.get("width", retained)
    over = retained > r
    assert (out["name"], out["shape"], out["nnz"], out["source_n"]) == (
        case["name"], case["shape"], len(case["coo"]), len(A))
    assert (out["retained"], out["width"], out["overflow"], out["order"]) == (retained, r, over, D)
    assert out["bits"] == D*(1+2*case["depth"])
    b = list(map(Q, case["rhs"]))
    M, N, K, P, G = ref.direct(case, r)
    Kinv = ref.inv(K)
    assert out["max_core_bits"] == run.max_bits(K)
    assert out["max_inverse_bits"] == run.max_bits(Kinv)
    assert out["moments_sha256"] == [run.digest(M), run.digest(N)]
    assert out["core_sha256"] == run.digest(K)
    assert out["inverse_sha256"] == run.digest(Kinv)
    assert out["apply_sha256"] == run.digest([ref.matvec(ref.inv(P), b)])
    rho = out["least_gram_upper"]
    assert ref.psd(ref.add(ref.scale(rho, P), G, -1))
    assert not ref.psd(ref.add(ref.scale(rho-1, P), G, -1))
    shifted = m != len(A) or d != len(A)
    assert out["system"] == ("shifted" if shifted else "physical")
    assert ref.matvec(G if shifted else A, list(map(Q, out["solution"]))) == b
    assert Q(out["lhs_residual_squared"]) == 0
    it = out["iterations"]
    assert 1 <= it <= d
    full_b = list(map(Q, case["physical_rhs"]))
    assert ref.matvec(A, list(map(Q, out["physical_solution"]))) == full_b
    steps, n = out["physical_iterations"], len(A)
    assert 1 <= steps <= n
    expected = counts(case, r, over, it, shifted)
    if shifted:
        entries = sum(bool(a) for row in A for a in row)
        S = Count(entries, 0, entries, 0)
        lift = Count(**expected["apply"]) + Count(0, 0, n-d, int(d < n))
        loop = 2*S + lift + Count(3*n, n, 4*n, 1)
        expected["lifted_pcg"] = (S + steps*loop + (steps-1)*Count(n, 0, n, 1))._asdict()
    else:
        assert steps == it and out["solution"] == out["physical_solution"]
    assert expected == out["counts"]
    assert {k: sum(v.values()) for k, v in out["counts"].items()} == out["slots"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=run.HERE/"results")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    cases = json.loads((run.HERE/"cases.json").read_text())
    assert cases == list(fixtures.fixtures())
    rows = json.loads((args.out/"terminal.json").read_text())
    for c, row in zip(cases, rows, strict=True):
        terminal(c, row)
    assert json.loads((args.out/"wedges.json").read_text()) == wedges.results()
    assert json.loads((args.out/"census.json").read_text()) == census.report()
    assert json.loads((args.out/"refinement.json").read_text()) == refinement.report()
    with (args.out/"binary64.csv").open(newline="") as f:
        floats = list(csv.DictReader(f))
    for c, recorded in zip(fixtures.stress_cases(), floats, strict=True):
        observed = run.stress(c)
        assert {k: str(v) for k, v in observed.items()} == recorded, c["name"]
    print("Verified terminal identities, operation counts, refinement, Walsh laws, wedges and binary64 replay.")


if __name__ == "__main__":
    main()
