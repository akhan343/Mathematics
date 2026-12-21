"""Verify the two-frame pole in Section 20 by exact Laurent arithmetic.

Run with python3 code/diag_pole.py. Inputs are indeterminates. The frame
check uses A=a+b and C=c+d as coordinates, with the two square roots n,m.
The pencil check uses eighteen fresh indeterminates, so the two local
data need not have the same parameters. The proof in Lean is independent.
"""
import sympy as sy


e = sy.I
t = sy.Symbol("t", nonzero=True)
j = sy.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]])
form = sy.Matrix([[0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]])
gram = sy.Matrix([[0, 0, -1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, 1, 0, 0]])
h = sy.diag(e, e, -e, -e)


def equal(a, b):
    if a.shape != b.shape:
        raise AssertionError((a.shape, b.shape))
    for i, x in enumerate(a - b):
        if sy.cancel(x) != 0:
            raise AssertionError((i, x))


def frames():
    A, C, n, m = sy.symbols("A C n m", nonzero=True)
    a, b = (A - 1/(A*n**2))/2, (A + 1/(A*n**2))/2
    c, d = (C + 1/(C*m**2))/2, (C - 1/(C*m**2))/2
    x, y = a*b, c*d
    f, g = e/(n*(y-x)), -e/(m*(y-x))
    L = sy.Matrix([[n, -x*n/2, f, y*f/2], [m, -y*m/2, g, x*g/2]])
    L = L.col_join(L*h)
    B = sy.Matrix([b*n, d*m, e*a*n, e*c*m])
    P = sy.diag(1, -1, 1, -1)*B
    R = sy.Matrix.hstack(B, -j*B, -P/2, -j*P/2)
    equal(L.T*j*L, form)
    equal(R.T*j*R, form)
    equal(R.T*R, gram)
    equal(j*L, L*h)
    M = -form*L.T*j*sy.diag(a, c, b, d)*R
    equal(M[:, 0], sy.Matrix([0, -2, 0, 0]))
    equal(M[3, :], sy.Matrix([[0, 0, 0, 1]]))
    equal(M[1:2, 1:2], sy.Matrix([[-e*(a**2+b**2-c**2-d**2)/(y-x)]]))


def local(x):
    u, b, c, n, s, z, o, p, q = x
    w = p*z + q
    F = sy.Matrix([[0, e*u, e*b, e*c], [-2, e*n, -e*n*z, z+e*w],
                   [0, -e*n*s, e*n*(s*z-1)-2*o, s*z-1-e*(s*w-p)], [0, 0, 0, 1]])
    P = sy.Matrix([[0]*4, [0, z, 1, 0], [o, z*s-1, s, 0], [0]*4])
    X = sy.Matrix([[1/t, 0, 0, 0], [0]*4, [0]*4, [0, t*z*o, t*o, t]])
    G = sy.Matrix([[0, 0, -e, 0], [0, 0, -n, p], [e, n, 0, q], [0, -p, -q, 0]])
    Q = sy.zeros(4)
    Q[3, 0] = -e*(b*o + c + o*u*z)
    return F, P, X, G, Q


def between(x, y):
    u, b, c, n, _, z, o, p, q = x
    v, w, a, _, l, r, k, _, _ = y
    S = sy.Matrix([[0, t*u, t*b, t*c], [t*v, 0, 0, 0],
                   [t*w, 0, 0, 0], [t*a, 0, 0, e/t]])
    E = sy.Matrix([[0]*4, [-e*(w+v*r), 0, 0, 0],
                   [e*(w*l+l*v*r-v), e*k*u, e*b*k, e*c*k],
                   [0, 1+e*(p-n*o), e*(n*o*z+q), o*(z-e*(p*z+q))]])
    return S, E


def triangular_inverse():
    a, b, c, d, f, g, k, l, r = sy.symbols("a b c d f g k l r")
    M = sy.Matrix([[0, a, b, c], [-2, d, f, g], [0, k, l, r], [0, 0, 0, 1]])
    n, s, z = -e*d, -k/d, -f/d
    w = -e*(g-z)
    p = s*w - e*(r+1-z*s)
    o = (e*n*(s*z-1)-l)/2
    equal(local((-e*a, -e*b, -e*c, n, s, z, o, p, w-p*z))[0], M)


def pencils():
    x, y = sy.symbols("x:9"), sy.symbols("y:9")
    F, P, A, G, Q = local(x)
    H, R, B, K, N = local(y)
    S, E = between(x, y)
    Z, D = between(y, x)
    Y = P.row_join(-B).col_join(A.row_join(R))
    T = G.row_join(Z).col_join((-S).row_join(K))
    J = sy.diag(form, form)
    equal(Y.T*J*Y, J)
    equal(T.T, -T)
    U = Y*sy.diag(gram, gram) + sy.diag(h, h)*Y*T
    U0 = sy.diag(F, H)
    U1 = sy.zeros(4).row_join(-D).col_join(E.row_join(sy.zeros(4)))
    equal(U, U0 + t*U1 + t**2*sy.diag(N, Q))
    lead = (t*Y).applyfunc(sy.expand).subs(t, 0)
    if lead.rank() != 2 or Y[4, 0] != 1/t:
        raise AssertionError("incorrect polar part")


if __name__ == "__main__":
    print("SymPy", sy.__version__, "exact rational functions over Q(i)")
    frames()
    print("local frame identities verified")
    triangular_inverse()
    print("triangular inverse verified")
    pencils()
    print("symplectic, skew and quadratic data identities verified")
    print("simple pole, leading matrix of rank two")
