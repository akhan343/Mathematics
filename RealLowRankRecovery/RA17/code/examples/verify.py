"""Standalone exact verifier. No imports from the construction or discovery code."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def decode(rows, d):
    for row in rows:
        vec = {}
        for i,x in row:
            require(type(i) is int and type(x) is int and 0 <= i < d*d and i not in vec
                    and x != 0, "sparse integer row required")
            vec[i] = x
        yield vec


def rank(rows):
    """Independent exact elimination on sparse integer rows."""
    pivots = {}
    for x in rows:
        w = x.copy()
        while w:
            i = max(w)
            if i not in pivots:
                pivots[i] = {j: Fraction(a, w[i]) for j,a in w.items()}
                break
            a = w[i]
            for j,b in pivots[i].items():
                w[j] = w.get(j, 0) - a*b
                if not w[j]:
                    del w[j]
    return len(pivots)


def norm_identity(B, d):
    """Verify both the square and mixed coefficients of B(x)^T B(x)."""
    def gram(M, N):
        out = Counter()
        for i in range(d):
            for a,x in M[i]:
                for b,y in N[i]:
                    out[a,b] += x*y
        return out
    sparse = []
    for m in B:
        rows = [[] for _ in range(d)]
        for p,x in m.items():
            rows[p//d].append((p%d,x))
        require(gram(rows,rows) == Counter({(i,i):1 for i in range(d)}), "Gram diagonal")
        for old in sparse:
            g = gram(rows,old)
            require(all(g[i,j] == -g[j,i] for i,j in g), "Gram mixed coefficient")
        sparse.append(rows)


def diagonal(A, d, t):
    """Check the moment rows exactly, including all short anti-diagonals."""
    expected = []
    for h in range(2*d-1):
        row = [i*d+j for i in range(d) for j in range(d) if i+j == h]
        v = {a:1 for a in row}
        for _ in range(min(t, len(row))):
            expected.append(v)
            v = {a:(i+1)*v[a] for i,a in enumerate(row)}
    require(A == expected, "Vandermonde certificate")


# Sparse polynomials indexed by sorted tuples of variable numbers.
def times(a,b):
    out = Counter()
    for u,x in a.items():
        for v,y in b.items():
            out[tuple(sorted(u+v))] += x*y
    return out


def det(M):
    if not M:
        return Counter({():1})
    out = Counter()
    for j,a in enumerate(M[0]):
        if a:
            sub = det([row[:j]+row[j+1:] for row in M[1:]])
            for key,val in times(a,sub).items():
                out[key] += (-1)**j * val
    return out


def minors(B, d, k):
    """Yield every k-by-k minor as an exact polynomial of the pencil variables."""
    M = [[{(h,):b[d*i+j] for h,b in enumerate(B) if d*i+j in b}
          for j in range(d)] for i in range(d)]
    for I in combinations(range(d), k):
        for J in combinations(range(d), k):
            yield I,J,det([[M[i][j] for j in J] for i in I])


def sos(B, certificate):
    require(len(B) == 5, "five generators required")
    error = Counter()
    for _,_,p in minors(B,4,3):
        for key,val in times(p,p).items():
            error[key] += 2*val
    norm = {(j,j):1 for j in range(5)}
    for key,val in times(norm, times(norm,norm)).items():
        error[key] -= 4*val
    for weight, terms in certificate:
        require(type(weight) is int and weight >= 0, "negative or noninteger SOS weight")
        q = Counter()
        for c,i,j,k in terms:
            require(all(type(v) is int for v in (c,i,j,k)) and 0 <= i <= j <= k < 5,
                    "cubic term")
            q[i,j,k] += c
        for key,val in times(q,q).items():
            error[key] -= weight*val
    require(not any(error.values()), "SOS coefficient mismatch")


def lift(B, d, cert):
    require(len(B) == 5 and d % 8 == 4, "lifted dimension")
    first = []
    tail = []
    for m in B:
        u, v = {}, {}
        for p,x in m.items():
            i,j = divmod(p,d)
            require((i < 4) == (j < 4), "off-block coefficient")
            if i < 4:
                u[4*i+j] = x
            else:
                v[(d-4)*(i-4)+j-4] = x
        first.append(u)
        tail.append(v)
    sos(first,cert)
    norm_identity(tail,d-4)


def six(B):
    """Verify the hypotheses and seven residual cases of the complex-plane lemma."""
    require(len(B) == 17, "dimension of the six-by-six space")
    n = range(3)
    ix = list(product(n, repeat=2))
    def mat(fun):
        return {(i,j):fun(i,j) for i,j in ix}
    def G(i,j):
        return 1+int(i==j)
    def S(x, t=0):
        return mat(lambda i,j: G(i,j)*(x[i]+x[j]-t)
                   - (sum(G(i,k)*x[k] for k in n) if i == j else 0))
    def mult(M, x):
        return [sum(M[i,j]*x[j] for j in n) for i in n]
    def skew(M):
        return [M[i,j]-M[j,i] for i,j in [(2,1),(0,2),(1,0)]]
    for m in B:
        # Twice each part, to keep all identities integral.
        P,Q,R,T = [mat(lambda i,j: m.get(6*(i+a)+j+b,0)) for a,b in product([0,3], repeat=2)]
        H = mat(lambda i,j: P[i,j]+T[i,j])
        K = mat(lambda i,j: R[i,j]-Q[i,j])
        require(sum(H[i,i] for i in n) == 0, "traceless Hermitian real part")
        require(all(H[i,j] == H[j,i] and
                    K[i,j]+K[j,i] == 2*int(i==j)*K[0,0] for i,j in ix),
                "Hermitian plus imaginary scalar")
        U = mat(lambda i,j: P[i,j]-T[i,j])
        V = mat(lambda i,j: R[i,j]+Q[i,j])
        # U=[b_re]-2 S(b_im,t_im), V=[b_im]+2 S(b_re,t_re).
        for W,b,sign in [(V,skew(U),1), (U,skew(V),-1)]:
            residual = mat(lambda i,j: 2*S(b)[i,j]-sign*(W[i,j]+W[j,i]))
            require(all(residual[i,j] == G(i,j)*residual[0,1] for i,j in ix),
                    "antilinear coefficient constraint")
    # G has eigenvalues 4,1,1. S(x)x=G(x_i^2) by quadratic polarization.
    require(rank([{j:G(i,j) for j in n} for i in n]) == 3, "invertible G")
    for w in product([0,1], repeat=3):
        if not any(w):
            continue
        require(mult(S(w),w) == mult(mat(G),w), "quadratic identity")
        C = S(w,1)
        require(mult(C,w) == [0,0,0], "kernel vector")
        # Since C kills w, its second elementary symmetric function is det(C|w^perp).
        D = sum(C[i,i]*C[j,j]-C[i,j]*C[j,i] for i,j in combinations(n,2))
        require(sum(w)-4*D < 0, "negative plane determinant")


def verify(doc):
    d,r = doc["d"],doc["r"]
    require(type(d) is int and type(r) is int and 1 <= r <= d//2, "dimensions")
    A = list(decode(doc["measurements"],d))
    B = list(decode(doc["basis"],d))
    require(len(A)+len(B) == d*d, "codimension")
    require(rank(A) == len(A) and rank(B) == len(B), "basis independence")
    for a,b in product(A,B):
        require(sum(t*b.get(i,0) for i,t in a.items()) == 0, "trace pairing")
    mode = doc["kind"]
    if mode == "diagonal":
        diagonal(A,d,2*r)
    elif mode == "clifford":
        require(2*r < d, "strict rank threshold")
        a = (d & -d).bit_length()-1
        require(len(B) == 8*(a//4)+2**(a%4), "Hurwitz-Radon count")
        norm_identity(B,d)
    elif mode == "lift":
        require(2*r < d, "strict rank threshold")
        lift(B,d,doc["sos4"])
    elif mode == "six":
        require((d,r) == (6,1), "six-dimensional parameters")
        six(B)
    else:
        raise ValueError("unknown certificate family")
    return (d,r,len(A),len(B))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Usage: python3 verify.py certificate.json [...]")
    for filename in sys.argv[1:]:
        d,r,m,k = verify(json.loads(Path(filename).read_text(encoding="utf8")))
        print(f"{filename} verified d={d} r={r} measurements={m} kernel_dim={k}")
