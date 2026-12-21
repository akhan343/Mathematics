"""Exact checks for the derivative and leading-term identities, with no root solver."""
from math import prod
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import fmpq_poly as Poly, fmpq
import sympy as sp

def plane():
    """Q=tr(U^t U), D=det U for a generic two-by-two matrix."""
    T, t, D, Q, s = sp.symbols("T t D Q s")
    resultant = sp.resultant(
        t**4 - (2+D)*t**2 - Q*t + 1-D,
        T*(1-t**2)**2 - t**2*((1+t**2)*Q+4*t*D), t)
    raw = sp.Poly(resultant, T)
    p = sp.Poly(sp.cancel(resultant / raw.LC()), T)
    assert p.degree() == 4 and p.LC() == 1
    v = p.as_expr()
    assert sp.discriminant(v.subs({D: 1, Q: 5}), T) != 0
    # The reconstructed numerator is A*U+B*cof(U) with denominator L.
    L = 2*sp.diff(v, T)
    A, B = L + 2*sp.diff(v, Q), sp.diff(v, D)
    tests = [
        D*(A*A+B*B)+Q*A*B-L*L,                 # det X=1
        (L-A)*A + B*B,                         # proportional to cof(X)
        Q*((A-L)**2+B*B)+4*D*(A-L)*B-T*L*L,   # q(X-U)=T
    ]
    assert all(sp.Poly(t, T).rem(p).is_zero for t in tests)
    H = sp.expand(s**8 * v.subs({D: D/s**2, Q: Q/s**2, T: T/s**2}))
    assert sp.expand(H.subs(s, 0)-(T-Q)**2*(T*T-Q*T+D*D)) == 0
    disc = sp.Poly(sp.discriminant(H, T), s)
    assert disc.nth(0) == 0 and disc.nth(1) == 0 and disc.nth(2) != 0
    print("group m=1 over Q(Q,D), monic distance polynomial", v)
    print("scaled initial polynomial (T-Q)^2 (T^2-Q*T+D^2)")
    print("scaled discriminant order 2, leading coefficient", sp.factor(disc.nth(2)))
    print("3 exact identities modulo the quartic passed")

def first():
    """Specialization experiment only. The generic rank-one result is checked in Lean."""
    n = 8
    U = sp.Matrix(n, n, lambda i,j: ((31*i*i + 17*j*j + 19*i*j + 2*i + j) % 43) - 21)
    print("first m=4 r=1 integer datum", U.tolist())

    def char(B):
        gram = B.T*B
        return Poly([int(c) for c in (gram.trace()*sp.eye(n)-gram).charpoly().all_coeffs()[::-1]])

    p = char(U)
    L = p.derivative()*2
    gcd, inv, _ = L.xgcd(p)
    assert gcd == 1 and (L*inv) % p == 1
    # Each coefficient has degree at most 2n on a coordinate line.
    # Differentiate by exact Lagrange interpolation at h=0.
    grid = range(-n,n+1)
    weight = {h: fmpq(prod(-k for k in grid if k and k!=h),
                       prod(h-k for k in grid if k!=h)) for h in grid if h}
    def entry(i,j):
        B = U.copy()
        partial = Poly()
        for h, c in weight.items():
            B[i,j] = U[i,j] + h
            partial += char(B)*c
        return (int(U[i,j]) + partial*inv) % p

    def mat(f):
        return [[f(i,j) for j in range(n)] for i in range(n)]

    def tr(A):
        return list(zip(*A))

    def mul(A,B):
        return mat(lambda i,j: sum((A[i][k]*B[k][j] for k in range(n)),Poly()) % p)

    Z = mat(entry)
    W = mat(lambda i,j: int(U[i,j])-Z[i][j])
    J = mat(lambda i,j: int(j==i+4)-int(i==j+4))
    for A,R in [(Z,W),(tr(Z),tr(W))]:
        assert all(y==0 for row in mul(mul(tr(A),J),A) for y in row)
        K = mul(mul(tr(R),A),J)
        assert all(K[i][j]+K[j][i]==0 for i in range(n) for j in range(n))
    assert p.degree()==8 and p.gcd(Z[0][0])==1
    assert all((Z[i][j]*Z[0][0]-Z[i][0]*Z[0][j])%p==0 for i in range(n) for j in range(n))
    assert sum((x*x for row in W for x in row), Poly()) % p == Poly([0,1])
    print("rank-one polynomial", p)
    print("rank-one congruences passed for all 8 roots at one datum")
    print("The specialized test alone does not prove generic completeness or give D4.")

if __name__ == "__main__":
    assert __debug__, "Python assertion checking must be enabled."
    start = time.monotonic()
    print("Run python3 symplectic-ed/code/"+Path(__file__).name)
    print(platform.platform(), "Python", sys.version.split()[0], "SymPy", sp.__version__,
          "python-flint", flint.__version__)
    print("All computations exact, deterministic, no root approximations or isolation balls.")
    plane()
    first()
    print(f"Wall time {time.monotonic()-start:.3f} s")
    print("Maximum resident set", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "bytes" if sys.platform == "darwin" else "KiB")
