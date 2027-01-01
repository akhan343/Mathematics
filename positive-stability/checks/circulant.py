"""Check or rediscover the positive polynomial certificate for order five.

Run `python3 checks/circulant.py` to verify the recorded identity exactly.
The optional --discover reruns the search and verifies any candidate from
scratch. HiGHS is used only to guess the support of a null vector.
"""
import argparse
import json
from math import prod
from pathlib import Path
from time import perf_counter

import sympy as sy

HERE = Path(__file__).resolve().parent
DATA = HERE / "circulant.json"
LEAN = HERE.parent / "lean" / "MF31" / "CircBase.lean"
LETTERS = "apqDEghrRSTUVK"
TWICE = str.maketrans("pqDERSTU", "qpEDSRUT")
VARIABLES = sy.symbols("a b c d e")


def polynomials():
    """Reconstruct the minors independently from the two full matrices."""
    A = sy.Matrix(5, 5, lambda i, j: VARIABLES[(i - j) % 5])
    indices = [[0], [0, 1], [0, 2], [0, 1, 2], [0, 2, 4], [0, 1, 2, 3], list(range(5))]
    gates = {}
    for M, symbols in [(A, "apqDEgh"), (A * A, "rRSTUV")]:
        for name, I in zip(symbols, indices):
            gates[name] = sy.Poly(M.extract(I, I).det(method="berkowitz"), *VARIABLES)
    a, p, q, D, E, g = (gates[k] for k in "apqDEg")
    gates["K"] = a * g - (p + q) * (D + E)
    assert ''.join(gates) == LETTERS
    return gates


def compare_lean(certificate):
    """Also check the printed coefficients match the two terms of every Lean row."""
    body = LEAN.read_text().split("def cert ", 1)[1].split(":=", 1)[1].split("end", 1)[0]
    lines = [s.strip(" +") for s in body.splitlines() if s.strip()]
    assert len(lines) == len(certificate)
    for line, (word, coeff) in zip(lines, certificate.items(), strict=True):
        twin = word.translate(TWICE)
        assert line == f"{coeff}*({'*'.join(word)}+{'*'.join(twin)})"


def verify(gates, certificate):
    """Ordinary integer polynomial arithmetic, without any quotient by symmetry."""
    assert any("K" not in w for w in certificate)
    zero = sy.Poly(0, *VARIABLES)
    total = zero
    for word, coeff in certificate.items():
        assert isinstance(coeff, int) and coeff > 0
        assert sum(gates[key].total_degree() for key in word) == 14
        for w in (word, word.translate(TWICE)):
            total += coeff * prod(gates[key] for key in w)
    if total != zero:
        raise ArithmeticError(total.as_expr())
    print(f"Exact identity verified for {len(certificate)} two-term sums of degree 14.")


def orbit(index):
    """Multiplication by 2 on residue classes, leaving exponent of a implicit."""
    x, y, z, w = index
    return min((x, y, z, w), (y, w, x, z), (w, z, y, x), (z, x, w, y))


def multiply(left, right):
    out = {}
    for (p, q, r, s), v in left.items():
        for (i, j, k, ell), u in right.items():
            key = (p+i, q+j, r+k, s+ell)
            out[key] = out.get(key, 0) + v * u
    return {m: k for m, k in out.items() if k}


def system(gates, degree):
    from scipy.sparse import csc_matrix

    coeff = {s: {m[1:]: int(k) for m, k in f.terms()} for s, f in gates.items()}
    deg = {s: f.total_degree() for s, f in gates.items()}
    names = sorted(gates, key=deg.get)
    rows, columns, seen = {}, [], set()
    I, J, X = [], [], []

    def visit(rem, first, poly, word):
        if rem == 0:
            folded = {}
            for m, c in poly.items():
                k = orbit(m)
                folded[k] = folded.get(k, 0) + c
            signature = frozenset(folded.items())
            if signature in seen:
                return
            seen.add(signature)
            for m, c in folded.items():
                if c:
                    I.append(rows.setdefault(m, len(rows)))
                    J.append(len(columns))
                    X.append(c)
            columns.append(word)
            return
        for j in range(first, len(names)):
            s = names[j]
            if deg[s] > rem:
                break
            visit(rem - deg[s], j, multiply(poly, coeff[s]), word + s)

    visit(degree, 0, {(0, 0, 0, 0): 1}, "")
    return csc_matrix((X, (I, J)), shape=(len(rows), len(columns))), columns


def reconstruct(A, columns, x):
    import numpy as np

    ids = np.where(x > 1.e-9)[0]
    kernel = sy.Matrix(A[:, ids].toarray().astype(int)).nullspace()
    if len(kernel) != 1:
        return None
    p = kernel[0]
    if sum(p) < 0:
        p = -p
    if min(p) < 0:
        return None
    p *= sy.ilcm(*(v.q for v in p))
    answer = {columns[k]: int(g) for k, g in zip(ids, p) if g > 0}
    return answer if any("K" not in w for w in answer) else None


def search(gates, trials=60):
    import numpy as np
    from scipy.optimize import linprog

    A, columns = system(gates, 14)
    matrix = A.toarray()
    domain_matrix = sy.polys.matrices.DomainMatrix.from_list_sympy(*matrix.shape, matrix.tolist())
    rows = domain_matrix.transpose().rref_den()[2]
    print(f"After folding: {A.shape}, rank {len(rows)}.", flush=True)
    normalization = np.array([float("K" not in word) for word in columns])
    lhs = np.vstack([matrix[np.asarray(rows)], normalization])
    rhs = np.r_[np.zeros(len(rows)), 1]
    rng = np.random.default_rng(31)
    best, answer = 1.e6, None
    for trial in range(trials):
        cost = np.ones(len(columns)) if trial == 0 else np.exp(
            rng.normal(size=len(columns))*1.5 + np.array([len(w) for w in columns])*.4)
        for _ in range(4):
            result = linprog(cost, A_eq=lhs, b_eq=rhs, bounds=(0, None), method="highs",
                             options={"primal_feasibility_tolerance": 1.e-9,
                                      "dual_feasibility_tolerance": 1.e-9})
            if not result.success:
                break
            if np.sum(result.x > 1.e-9) < best+20:
                candidate = reconstruct(A, columns, result.x)
                if candidate:
                    score = len(candidate) + 2*np.log(float(max(candidate.values())))
                    if score < best:
                        best, answer = score, candidate
                        print(trial, len(answer), max(answer.values()), flush=True)
            cost = (1.e-5+result.x)**(-.8)
    if answer is None:
        raise RuntimeError("No exactly reconstructed support.")
    return answer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--discover", action="store_true")
    args = parser.parse_args()
    started = perf_counter()
    gates = polynomials()
    stored = json.loads(DATA.read_text())
    compare_lean(stored)
    verify(gates, stored)
    if args.discover:
        candidate = search(gates)
        verify(gates, candidate)
        if candidate == stored:
            print("Recovered the stored certificate.")
        else:
            print("A different valid certificate was recovered.")
            print(json.dumps(candidate))
    print(f"Elapsed seconds: {perf_counter() - started:.2f}")

