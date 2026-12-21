"""Derive the symmetric homogeneous direction by exact symbolic elimination.

Run with python3 code/triangle_direction.py. These calculations explain the
witness. Lean verifies the direction independently, without computing a kernel.
"""
from itertools import product
import platform
import resource
import sys
import time

import sympy as sp


def discover():
    u, v, x, y, z = sp.symbols("u v x y z")
    # A common shift cancels from the homogeneous equations.
    d = [u+x, v+y, z, u-x, v-y, -z]
    Y = sp.symbols("Y0:6")
    a = sp.symbols("a0:6")
    M = sp.diag(*Y)
    for e, h in product(range(3), range(2)):
        i, j = (e+1) % 3, (e+2) % 3
        r, s = j+3*h, j+3*(1-h)
        M[i,r] = M[r,i] = a[2*e+h]*(1-2*h)*(d[s]-d[i+3])
        M[i+3,s] = M[s,i+3] = a[2*e+h]*(d[i]-d[r])
    J = sp.zeros(3).row_join(sp.eye(3)).col_join((-sp.eye(3)).row_join(sp.zeros(3)))
    S = M.T*J*M
    G = -M.T*M*J
    G += G.T
    # Use a common unnormalized product scale x/v on edge zero.
    c = [x/v, -y/u, z/(u-v)]
    T = sp.symbols("T0:4")
    triples = [t for t in product(range(2), repeat=3) if sum(t) % 2]
    equations = []
    for e, h in ((0,0), (0,1), (1,0)):
        i, j = (e+1) % 3, (e+2) % 3
        for r in (S[i,j+3*(1-h)], S[i+3,j+3*h], G[i,j+3*(1-h)]):
            q = sp.expand(r)
            eq = c[e]*q.coeff(a[2*e+h])
            eq += sum(T[k]*q.coeff(a[2*i+t[i]]*a[2*j+t[j]])
                      for k, t in enumerate(triples) if t[e] != h)
            equations.append(sp.cancel(eq*(v if e == 0 else -u)))
    A = sp.linear_eq_to_matrix(equations, Y+T)[0]
    W = A.to_DM().nullspace().primitive()[1].to_Matrix()
    if W.shape != (1,10) or (A*W.T).applyfunc(sp.expand) != sp.zeros(9,1):
        raise ArithmeticError("kernel")
    # Normalize the sign by the final square.
    if W[9].coeff(x, 2) == -v**2:
        W = -W
    squares = {}
    for e, h in product(range(3), range(2)):
        l, r = (e+1) % 3, (e+2) % 3
        i, j = [k for k, t in enumerate(triples) if t[e] == h]
        squares[a[2*e+h]**2] = sp.cancel(W[6+i]*W[6+j]/(c[l]*c[r]))
    if sp.cancel(sp.expand(S[0,3]).subs(squares).subs(dict(zip(Y, W)))):
        raise ArithmeticError("isotropy")
    for name, entry in zip(Y+T, W):
        print(name, "=", sp.factor(entry))
    print("Multiply the last four entries by v/x for normalized products.")
    print("Checked nine linear identities and the homogeneous neutral identity.")


if __name__ == "__main__":
    start = time.monotonic()
    print("Python", sys.version.split()[0], "SymPy", sp.__version__, platform.system())
    discover()
    print("elapsed seconds %.3f" % (time.monotonic()-start))
    print("peak process RSS in platform units", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
