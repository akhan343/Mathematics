"""Additional modular audit of the original product circuits, including derivatives.
This file is diagnostic. The contraction inequalities are checked over integers.
"""
import json
from pathlib import Path

import regverify as core
import verify42
import polyverify

here = Path(__file__).resolve().parents[1] / 'certificates'
P = 1_000_000_007
inv = pow(core.D, -1, P)


def require(b):
    if not b:
        raise ArithmeticError("independent modular check failed")


class Node:
    """Value in F_p together with reverse differentiation edges."""
    tape = []

    def __init__(self, value, *edges):
        self.x = value % P
        self.edges = edges
        self.adj = 0
        self.tape.append(self)

    def __add__(self, y):
        return Node(self.x+y.x, (self, 1), (y, 1))

    def __sub__(self, y):
        return Node(self.x-y.x, (self, 1), (y, -1))

    def __mul__(self, y):
        return Node(self.x*y.x, (self, y.x), (y, self.x))

    def backward(self):
        self.adj = 1
        for a in reversed(self.tape):
            for b, w in a.edges:
                b.adj = (b.adj + a.adj*w) % P


def program(n, z, point, ops):
    """Evaluate raw products at a field point, with no coefficient convolutions."""
    Z = iter(z)
    x = Node(point)
    b = [Node(1), x]

    def addweights(q, inputs):
        for w in inputs:
            q = q + next(Z)*w
        return q

    def head(i):
        return addweights(b[i], b[1:i])

    if ops is not None:
        for a, c in ops:
            b.append(head(a)*head(c))
        result = addweights(b[-1], b[1:-1])
    else:
        x2 = x*x
        b.append(x2)
        if n == 42:
            g, beta, gamma = next(Z), next(Z), next(Z)
            v = x2*(x2+g*x)
            a = beta-g
            h = gamma+a*g*g
            c = (x2+a*x)*(v+h*x) - a*g*v - a*h*x2
            b.extend([v,c])
            b.append(head(4)*head(4))
        else:
            u, v, w = next(Z), next(Z), next(Z)
            x4 = x2*x2
            a = (u+Node(1))*Node((P+1)//2)
            b0 = u-a
            p = a*v-w
            q = v-p
            c = (x4+a*x2+p*x)*(x4+b0*x2+q*x)
            b.extend([x4, c-a*b0*x4-p*q*x2])
            b.append(head(3)*head(4))
        m = head(5)
        u = head(4)
        a = addweights(Node(0), b[1:5])
        b0 = addweights(Node(0), b[1:5])
        t2 = next(Z)
        # Multiply the actual conjugate pairs in F_p[t]/(t^2 - T).
        # Recover the even and odd components of their product.
        j, k, l, h = m-a, u+b0, m+a, u-b0
        b.append((j*h+k*l)*Node((P+1)//2))
        b.append(j*l+t2*k*h)
        result = addweights(head(6)*head(7), b[4:])
        if n == 42:
            result = result+next(Z)*b[3]
    require(next(Z,None) is None)
    return result


def check(record, n):
    ops = record.get('ops')
    z = record['z']
    if n == 44:
        k, s = record['k'], record['s']
        core.N = len(polyverify.rows)
        I = polyverify.rows
        cols = list(range(len(z)))
        _, J, den = polyverify.data(k,s,z)
        values, exp = polyverify.chart(z)
        if k == 43:
            ct = polyverify.target(k,s,den)
            for x in range(45):
                a = -pow(32,-1,P)
                u = den*((x+a)**44-44*a*(x+a)**43)
                for i in (0,1,2,4,43,44):
                    from math import comb
                    u -= den*(comb(44,i)-44*comb(43,i))*a**(44-i)*x**i
                require((u-sum(v*x**i for i,v in zip(I,ct))) % P == 0)
    elif n == 42:
        core.N = len(verify42.rows)
        I = verify42.rows
        cols = record['cols']
        _, J, den = verify42.data(z,cols)
        values, exp = verify42.chart(z)
    else:
        core.N = n-1
        I = list(range(1,n))
        cols = record['idx']
        _, J, den = core.data(ops,z,cols)
        values, exp = core.chart(ops,z)
    require(den == core.D**exp)
    den %= P
    J = [[a % P for a in row] for row in J]
    values = [a % P for a in values]
    for x in range(n+1):
        Node.tape.clear()
        weights = [Node((v % P)*inv) for v in z]
        out = program(n,weights,x,ops)
        out.backward()
        powers = [pow(x,i,P) for i in range(n+1)]
        require((out.x*den - sum(a*b for a,b in zip(values,powers))) % P == 0)
        # Compare all derivatives on the selected rows with forward-mode data.
        # Remove free rows by interpolating after all points have been evaluated.
        if x == 0:
            residuals = []
        residuals.append([(weights[c].adj*den - sum(row[j]*powers[i]
                          for i,row in zip(I,J))) % P for j,c in enumerate(cols)])
    free = sorted(set(range(n+1))-set(I)-{n})
    # Project out the missing low powers by Gaussian elimination on all rows.
    B = [[pow(k,i,P) for i in free]+row for k,row in enumerate(residuals)]
    for j in range(len(free)):
        k = next(k for k in range(j,n+1) if B[k][j])
        B[k], B[j] = B[j], B[k]
        fac = pow(B[j][j],-1,P)
        B[j] = [z*fac % P for z in B[j]]
        for k in range(j+1,n+1):
            B[k] = [(z-B[k][j]*w) % P for z,w in zip(B[k],B[j])]
    require(all(not any(row) for row in B[len(free):]))


for path in sorted(here.glob('reg-*.json')):
    rec = json.loads(path.read_text())
    check(rec,rec['n'])
    print('verified',rec['n'],flush=True)
check(json.loads((here/'exact42.json').read_text()),42)
print('verified 42', flush=True)
axes = json.loads((here/'axes44.json').read_text())
for rec in axes:
    check(rec,44)
print('verified 44 at',len(axes),'centers')
print('All program values and all active Jacobian entries match modulo',P)

