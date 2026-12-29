"""Independent, standard-library checks for the finite integer data in the paper.

Run python3 code/verify.py from any directory. Pass --write to regenerate the
derived JSON and TeX tables. The analytic proofs are in Lean.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from argparse import ArgumentParser
import json

from emit import generate

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
# Published r7_integer_matrices.json, listed in bundle-sha256.json, 2026-09-11.
COLBROOK = "8154521268747f8f1de0a61753cd201c8e716df05782445bb37b023aabf8aa2f"


def check(test, reason):
    if not test:
        raise ValueError(reason)


def colbrook():
    """Exact Gaussian integer calculation by evaluation on coordinate pairs."""
    def times(x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c

    def vec(i):
        a, b, c, d, e, f, g = [int(i == j) for j in range(7)]
        return [(5*a, 5*b), (12*c, 12*d), (9*g-a-c, -2*g-b-d), (12*e, 12*f)]

    def rows(i, j):
        x, y = vec(i), vec(j)
        p = [[0, 0] for _ in range(7)]
        for k, l in product(range(4), repeat=2):
            for a, u in enumerate(times(x[k], y[l])):
                p[k+l][a] += u
        for a, u in enumerate(p[6]):
            v = (-1)**a * u
            p[1][a] += F(5*v, 12)
            p[2][a] -= v
            p[5][a] += F(5*u, 12)
        z = sum(p[:6], [])
        check(all(v == int(v) for v in z), "non-integral Colbrook entry")
        return list(map(int, z))

    a = [[[rows(i, j)[k] for j in range(7)] for i in range(7)] for k in range(12)]
    obj = dict(dimension=7, measurements=12, entries="exact integers",
               coordinate_order=[f"x{i}" for i in range(7)], matrices=a)
    out = json.dumps(obj, indent=2) + "\n"
    check(sha256(out.encode()).hexdigest() == COLBROOK, "Colbrook source mismatch")
    margins = [77-85*(F(5,12)+F(283,1728)+F(139,720)),
               36*F(283,144)-85*(F(5,12)*F(3,2)+F(139,3456)*3),
               77*F(5,144)]
    check(min(margins) == F(385,144), "coefficient margins")
    print("Colbrook: all 588 entries agree, SHA-256", COLBROOK)
    print("Lower margins after monic normalization:", *margins)
    return out


def eight():
    data = json.loads((CERT / "eight.json").read_text())
    A, w = data["A"], data["w"]
    n = range(8)
    check(len(A) == len(w) == 24 and data["c"] == 12, "header")
    check(all(type(z) is int for z in w), "integer weights")
    check(all(0 < z <= 30 for z in w[:12]) and max(w[12:]) < 0, "weight signs")
    check(all(len(M) == 8 and all(len(row) == 8 for row in M) for M in A), "shape")
    check(all(type(a) is int and abs(a) <= 4 for M in A for row in M for a in row), "entries")
    for r, M in enumerate(A):
        sign = 1 if r < 18 else -1
        check(all(M[i][j] == sign*M[j][i] for i,j in product(n, repeat=2)), "symmetry")
        check(sum(M[i][i] for i in n) == 8*(r == 12), "trace")
        for s, N in enumerate(A):
            dot = sum(x*y for a,b in zip(M,N) for x,y in zip(a,b))
            target = (240 if r < 12 else -432 if r == 12 else -48 if r < 18 else -240)
            check(w[r]*dot == target*(r == s), f"Gram {r} {s}")
    print("8D: 12 traceless symmetric, 1 identity, 5 traceless symmetric, 6 skew")
    print("All 576 Gram entries checked. Positive-row weighted squared norm = 240.")

    def T(i,j,k,l,count):
        return sum(w[a]*A[a][i][j]*A[a][k][l] for a in range(count))

    for i,j,k,l in product(n, repeat=4):
        check(T(i,j,k,l,24)+T(i,l,k,j,24) == 24*(i == k)*(j == l),
              f"signed tensor {i,j,k,l}")
        alpha = T(i,j,k,l,12)+T(j,l,k,i,12)+T(l,i,k,j,12)
        check(alpha == 72*((i == j)*(k == l)+(j == l)*(k == i)+(l == i)*(k == j)),
              f"polarized sphere tensor {i,j,k,l}")
    print("Signed and cubic tensors: 4096 + 4096 exact coefficient tests passed.")
    pairs = [(i,j) for i,j in product(n, repeat=2) if i < j and T(i,j,i,j,12) == 12]
    check((2,3) in pairs, "sharpness")
    print("Weighted lower bound attained on coordinate pairs:", pairs)
    P = [[3*(i == j)-A[2][i][j] for j in n] for i in n]
    B = [P if a == 2 else [[13*P[i][j]+A[a][i][j] for j in n] for i in n]
         for a in range(12)]
    for M in B:
        # Exact Schur complements for all leading principal blocks.
        N = [[F(x) for x in row] for row in M]
        while N:
            check(N[0][0] > 0, "positive definiteness")
            N = [[row[j]-row[0]*N[0][j]/N[0][0] for j in range(1,len(N))]
                 for row in N[1:]]
    print("All 12 modified matrices have strictly positive rational LDL pivots.")
    check(generate(CERT / "eight.json") == (ROOT/"lean/FR11/Data.lean").read_text(),
          "Lean source and integer certificate differ")
    return A, w, B


def four():
    # (row, column, real part, imaginary part). Each pair stores the entry
    # below or above the diagonal indicated by the monomial z_i conj(z_j).
    rows = []
    for i in (0,2):
        rows.append([(i,i,1,0),(i+1,i+1,-1,0)])
        rows += [[(i+1,i,1,0)],[(i+1,i,0,-1)]]
    for j,k,sign in [(2,3,-1),(3,2,1)]:
        rows += [[(j,0,1,0),(1,k,sign,0)], [(j,0,0,-1),(1,k,0,-sign)]]
    A = []
    for row in rows:
        M = [[[0,0] for j in range(4)] for i in range(4)]
        for i,j,a,b in row:
            M[i][j], M[j][i] = [a,b], [a,-b]
        A.append(M)
    for r,M in enumerate(A):
        for s,N in enumerate(A):
            dot = sum(a*b for row,col in zip(M,N) for x,y in zip(row,col) for a,b in zip(x,y))
            check(dot == (2 if r < 6 else 4)*(r == s), "Pauli Gram")
    print("4D complex: ten Gaussian integer Hermitian matrices, Gram entries checked.")
    return {"entry_format":"[real, imaginary]", "A":A, "norm_squared":[2]*6+[4]*4}


def table(A,w):
    out = [r"% Generated by code/verify.py. One character per entry.",
           r"\begin{tabular}{rrl}",r"\toprule",r"$a$ & $w_a$ & \text{Rows of the stored triangle}\\",
           r"\midrule"]
    for a,M in enumerate(A):
        if a in (12,18):
            out.append(r"\midrule")
        rows = ["".join("DCBA01234"[v+4] for v in row[i+int(a>=18):]) for i,row in enumerate(M)]
        out.append("%d & %d & \\texttt{%s}\\\\" % (a,w[a]," ".join(rows).rstrip()))
    return "\n".join(out+[r"\bottomrule",r"\end{tabular}"])+"\n"


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    generate_tables = p.parse_args().write
    a,w,b = eight()
    files = {"colbrook.json":colbrook(),"table.tex":table(a,w)}
    for name,obj in [("four",four()),("definite",{"A":b}),
                     ("seven",{"A":[[row[:7] for row in m[:7]] for m in a[:12]], "w":w[:12]})]:
        files[name+".json"] = json.dumps(obj,separators=(",",":"))+"\n"
    for name,out in files.items():
        if generate_tables:
            (CERT/name).write_text(out)
        check((CERT/name).read_text() == out, f"derived file {name}")
    print("All finite tests passed, including the Lean data comparison and typeset table.")


if __name__ == "__main__":
    main()

