"""Verify exact identities in Q[t]/P for a rational specialization of the Stein map.

No approximate roots or discovery code are used. All matrix entries are
rational polynomials and every inversion checks the Bezout identity.
"""
import json
import platform
import resource
import time
from hashlib import sha256
from pathlib import Path

import flint
from flint import fmpq_poly as Poly, fmpq
import numpy as np

start = time.perf_counter()
raw = (Path(__file__).resolve().parents[1]/"certificates"/"diagonal.json").read_bytes()
data = json.loads(raw)
assert data["data"] == [[1,0,1,2], [0,1,-1,1], [1,-1,2,-1], [2,2,1,2]]
print("python", platform.python_version(), "flint", flint.__version__, "numpy", np.__version__)
print("certificate SHA256", sha256(raw).hexdigest())


def parse(a):
    return Poly([fmpq(x) for x in a])


P = parse(data["polynomial"])
assert P.degree() == 24 and P[24] == 1
assert P.gcd(P.derivative()) == 1
Z = Poly([0,1])


def inv(a):
    g, v, _ = Poly(a).xgcd(P)
    assert g == 1 and a*v % P == 1
    return v % P


def red(a):
    return np.fromiter((Poly(y) % P for y in a.flat), dtype=object).reshape(a.shape)


def inverse(A):
    # Standard row reduction on an augmented matrix. Find unit pivots.
    n = len(A)
    B = red(np.hstack([A, np.eye(n, dtype=object)]))
    for i in range(n):
        j = next(k for k in range(i,n) if B[k,i].gcd(P)==1)
        B[[i,j]] = B[[j,i]]
        v = inv(B[i,i])
        B[i] = np.fromiter((a*v % P for a in B[i]), dtype=object)
        for k in range(n):
            if k != i:
                B[k] = np.fromiter(((a-b*B[k,i]) % P for a,b in zip(B[k],B[i])),dtype=object)
    result = B[:, n:]
    assert (red(A@result) == np.eye(n, dtype=object)).all()
    return result


def matvec(A):
    return A.reshape(4,1)


U = red(np.array(data["data"],dtype=object))
I, O = red(np.eye(2,dtype=object)),red(np.zeros((2,2),dtype=object))
assert (U[:2,:2]==I).all()
b,c,d = U[:2,2:],U[2:,:2],U[2:,2:]
v = inv(P.derivative())
C = np.fromiter([Z]+[parse(a)*v % P for a in data["weighted"]],dtype=object).reshape(2,2)
W = C+I
H = inverse(W).T
M = red(np.kron(C,C)-np.eye(4,dtype=object))
L = inverse(M)
S = red(L@matvec(W@b.T+b@W.T)).reshape(2,2)
T = red(L.T@matvec(c.T@W+W.T@c)).reshape(2,2)
assert (S==S.T).all() and (T==T.T).all()
assert (red(C@S@C.T-S-W@b.T-b@W.T)==0).all()
assert (red(C.T@T@C-T-c.T@W-W.T@c)==0).all()
assert (red(T@C@S-c@S-T@b+16*H@H-d)==0).all()
A = W*fmpq(1,4)
X = red(np.block([[A,A@S],[T@A,T@A@S+4*H]]))
assert 4*X[0,0]-1 == Z
J = np.block([[O,I],[-I,O]])
D = np.block([[I,O],[O,-I]])
Q = np.block([[O,I],[I,O]])
R = (U-X).T@Q@X@D
assert (red(X.T@J@X-J)==0).all() and (red(R+R.T)==0).all()
print("Squarefree degree 24, coordinate t, reciprocal units, both Stein systems,",
      "rational map and symplectic split equations verified.")
# Differentiate all sixteen split equations simultaneously.
def differential(Y):
    V = (U-X).T@Q@Y@D - Y.T@Q@X@D
    return red(Y.T@J@X+X.T@J@Y+V+V.T)


Jac = np.column_stack([differential(y).reshape(16) for y in
                       red(np.eye(16,dtype=object)).reshape(16,4,4)])
inverse(Jac)
print("All 24 distinct specialized critical matrices are simple.",
      "No specialized upper bound inferred.")
print("seconds", time.perf_counter()-start, "peak RSS", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
