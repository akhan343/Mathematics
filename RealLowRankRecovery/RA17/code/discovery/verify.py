"""Independent exact replay of the three discovery experiments.

No imports from search.py or gram.py. Standard-library integers and Fractions only.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(check, message):
    if not check:
        raise ValueError(message)


def load(name):
    return json.loads((HERE / name).read_text())


def rank(rows):
    pivots = {}
    for v in rows:
        w = list(v)
        for j in range(len(w)):
            if not w[j]:
                continue
            if j not in pivots:
                pivots[j] = w
                break
            u = pivots[j]
            w = [u[j]*a - w[j]*b for a,b in zip(w,u)]
            g = gcd(*w)
            if g:
                w = [a//g for a in w]
    return len(pivots)


def check_failed_diagonal(r):
    """Test W0 + span(I) by exhibiting a low-rank matrix in it."""
    require(r in (1,2), "rank must be 1 or 2")
    n = 7
    if r == 1:
        M = [[((-1)**i + (-1)**j)//2 for j in range(n)] for i in range(n)]
        multiple = 1
    else:
        multiple = 2
        M = [[2*int(i == j) for j in range(n)] for i in range(n)]
        for a,b,coefficient in [(2,0,-2),(1,1,-3),(0,2,-2)]:
            for i, x in enumerate((1,-4,6,-4,1)):
                M[a+i][b+4-i] += x*coefficient
    forms = []
    for h in range(2*n-1):
        for k in range(min(h+1, 2*n-1-h, 2*r)):
            row = [(i+1)**k if i+j == h else 0 for i in range(n) for j in range(n)]
            require(sum(row[n*i+j]*(M[i][j]-multiple*int(i == j))
                        for i in range(n) for j in range(n)) == 0, "moment mismatch")
            forms.append(row)
    require(rank(forms) == n*n-(n-2*r)**2, "wrong subspace dimension")
    require(forms[0][0] == 1 and sum(forms[0]) == 1, "identity already in kernel")
    require(rank(M) == 2*r, "wrong collision rank")
    return M


def int_vector(v, n):
    return type(v) is list and len(v) == n and all(type(x) is int for x in v)


def check_rounded(doc, r):
    """Prove a low-rank collision by rational box contraction."""
    require(r in (1,2) and type(doc.get("r")) is int and r == doc["r"], "parameter")
    d, t, c = 7, 2*r, 7-2*r
    h, n = c*c, d*c
    B, i0, p, z, L = [doc[k] for k in ("basis","pivot","columns","point","inverse")]
    require(type(B) is list and len(B) == h+1 and all(int_vector(a, d*d) for a in B), "basis")
    require(type(i0) is int and 0 <= i0 <= h, "pivot")
    require(int_vector(p,t) and len(set(p)) == t and set(p) <= set(range(d)), "columns")
    require(int_vector(z,n) and type(L) is list and len(L) == n and
            all(int_vector(a,n) for a in L), "box center or preconditioner")
    require(rank(B) == h+1, "dependent matrices")
    S = 10**40
    rho = Q(1, 10**23)
    others = [j for j in range(d) if j not in p]
    nonpivot = [i for i in range(h+1) if i != i0]
    x = z[:i0]+[S]+z[i0:h]
    # Scaled equations. Y and M contain S times their rational values.
    Y = [[z[h+c*p.index(j)+a] if j in p else S*int(j == others[a])
          for a in range(c)] for j in range(d)]
    M = [sum(w*A[j] for w,A in zip(x,B)) for j in range(d*d)]
    F = [sum(M[i*d+j]*Y[j][a] for j in range(d)) for i in range(d) for a in range(c)]
    J = []
    for i in range(d):
        for a in range(c):
            row = [sum(B[l][i*d+j]*Y[j][a] for j in range(d)) for l in nonpivot]
            J.append(row+[M[i*d+j] if b == a else 0 for j in p for b in range(c)])
    # F is S^2 F(q), J is S J(q), L is S times the rational preconditioner.
    eta = Q(max(abs(sum(a*b for a,b in zip(row,F))) for row in L), S**3)
    defect = Q(max(sum(abs(S*S*int(i == j)-sum(L[i][k]*J[k][j] for k in range(n)))
                       for j in range(n)) for i in range(n)), S*S)
    normL = Q(max(sum(map(abs,row)) for row in L), S)
    K = max(sum(abs(B[l][i*d+j]) for l in nonpivot for j in p) for i in range(d))
    radius = eta + defect*rho + normL*K*rho*rho
    lipschitz = defect + 2*normL*K*rho
    require(radius < rho, "failure of box inclusion")
    require(lipschitz < 1, "failure of contraction")
    return radius/rho, lipschitz


def simplex(n, degree):
    if n == 1:
        yield (degree,)
        return
    for i in range(degree+1):
        for tail in simplex(n-1, degree-i):
            yield (i,)+tail


def energy4(B, v):
    M = [sum(v[i]*B[i].get(j, 0) for i in range(5)) for j in range(16)]
    F = 0
    for I in combinations(range(4), 3):
        for J in combinations(range(4), 3):
            a,b,c,d,e,f,g,h,i = [M[4*x+y] for x in I for y in J]
            F += (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))**2
    return F


def read_ldl(row):
    require(len(row) == 3 and all(type(q) is str for q in row), "invalid LDL")
    l, a, b = map(Q, row)
    require(min(a,b) >= 0, "negative diagonal")
    return lambda P, T: a*(P+l*T)**2+b*T**2


def check_gram(doc):
    pencil = load("../examples/four.json")
    B = [dict(a) for a in pencil["basis"]]
    require(len(B) == 5 and all(all(type(z) is int and 0 <= z < 16
            and type(b[z]) is int for z in b) for b in B), "integer pencil expected")
    eps, node = Q(doc["epsilon"]), Q(doc["upper_node"])
    require(eps > 2 and 0 < node < 1, "wrong sign")
    G, H = read_ldl(doc["P"]), read_ldl(doc["Q"])
    for v in simplex(5,6):
        P = sum(a*a for a in v[:3])
        T = sum(a*a for a in v[3:])
        F = energy4(B, v)
        require(F == 4*P**3-20*P**2*T+92*P*T*T+180*T**3+64*v[2]**2*T*(P+T),
                "reduced polynomial")
        lhs = F-eps*(P+T)**3
        rhs = P*G(P,T)+T*H(P,T)+64*v[2]**2*T*(P+T)
        require(lhs == rhs, "failed homogeneous interpolation identity")
    # x²=1-node, s²=node, other three coordinates zero.
    gap = (1-node)*G(1-node,node)+node*H(1-node,node)
    require(0 <= gap < Q(1,10**27), "margin bracket")
    return eps, gap


if __name__ == "__main__":
    epsilon, gap = check_gram(load("gram.json"))
    print(f"Gram replay passed, lower bound {float(epsilon):.13f}, gap < 10^(-27)")
    for r in (1,2):
        check_failed_diagonal(r)
        inclusion, contraction = check_rounded(load(f"attempt-{r}.json"),r)
        print(f"d=7, r={r}: verified two failures. Relative radius {float(inclusion):.3g}, "
              f"Lipschitz bound {float(contraction):.3g}")
