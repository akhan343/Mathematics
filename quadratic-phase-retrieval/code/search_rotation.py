"""Generate twelve circle-equivariant real quadratic measurements on R^7.

The symbolic identities are exact. The proof of universal retrieval, including
zeros of exceptional coordinates, is in FR11.RotationExample.
"""
import argparse
import json
from pathlib import Path

import sympy as sp


def generate():
    u = sp.symbols('u:7', real=True)
    t = u[0]
    a, b, c = (u[i] + sp.I*u[i+1] for i in (1, 3, 5))
    out = [t*t, a*sp.conjugate(a)]
    for z in [2*t*a-2*sp.conjugate(b)*c, 2*t*b+a*a+2*sp.I*sp.conjugate(a)*c,
              2*t*c+2*a*b, 2*a*c+b*b, c*c]:
        out.extend(z.as_real_imag())
    matrices = [sp.hessian(q, u)/2 for q in out]
    assert len(matrices) == 12
    assert all(M == M.T for M in matrices)
    assert set.union(*(set(M) for M in matrices)) == {-1, 0, 1}
    for q, M in zip(out, matrices):
        assert sp.expand(q-(sp.Matrix(u).T*M*sp.Matrix(u))[0]) == 0
    R = sp.Matrix([[0, -1], [1, 0]])
    T = sp.diag(0, R, 2*R, 3*R)
    S = sp.diag(0, 0, R, 2*R, 3*R, 4*R, 6*R)
    assert T.T == -T and S.T == -S
    for i, M in enumerate(matrices):
        assert T.T*M+M*T == sum((S[i, j]*H for j, H in enumerate(matrices)), sp.zeros(7))
    print('Checked 12 integer matrices, entries in {-1,0,1}, and both infinitesimal generators.')
    return {'A': [M.tolist() for M in matrices], 'T': T.tolist(), 'S': S.tolist()}


def check_identity():
    t, s, a, ca, b, x, y, z = sp.symbols('t s a ca b x y z')
    # ca represents the conjugate of a.
    f = t*y+s*b+a*x+sp.I*ca*z
    g = t*z+a*y+b*x
    h = a*z+b*y
    e = (-t*t+sp.I*ca*a)*z*z+s*b*a*z+b*b*x*x
    assert sp.expand(a*z*f+(b*x-t*z)*g-a*x*h-e) == 0
    print('Checked the elimination identity.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    result = json.dumps(generate(), default=int)
    check_identity()
    if args.write:
        args.write.write_text(result+'\n')
    if args.check:
        assert json.loads(result) == json.loads(args.check.read_text())
