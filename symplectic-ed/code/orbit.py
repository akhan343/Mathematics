"""Export the quadratic quotient in 2*m*m variables over Q(d).

Coefficients form a straight-line program. The integers in a polynomial
term [monomial, k] refer to c[k]. Monomials are sorted lists of free
variable indices, with [] for a constant. Each node in c is either
["int", value], ["param", name], or [op, i, j] with earlier operands.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import resource
import sys
import time

import sympy as sp
from sparse import equations, linear_slice, require


class Program:
    def __init__(self):
        self.nodes = []
        self.index = {}
        self.at_diagonal = []
        self.zero = self.constant(0)
        self.one = self.constant(1)

    def put(self, key, value):
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
            self.at_diagonal.append(value)
        return self.index[key]

    def constant(self, n):
        return self.put(("int", n), Fraction(n))

    def op(self, op, i, j):
        if op == "*":
            if i == self.zero or j == self.zero:
                return self.zero
            if i == self.one:
                return j
            if j == self.one:
                return i
        if op in ("+", "-") and j == self.zero:
            return i
        if op == "+" and i == self.zero:
            return j
        if op == "-" and i == j:
            return self.zero
        if op in ("+", "*") and j < i:
            i, j = j, i
        a, b = self.at_diagonal[i], self.at_diagonal[j]
        if op == "/":
            require(b, "denominator vanishes at diagonal witness")
            if i == self.zero or j == self.one:
                return i
            if i == j:
                return self.one
            v = a/b
        elif op == "*":
            v = a*b
        elif op == "+":
            v = a+b
        else:
            require(op == "-", "bad operation")
            v = a-b
        return self.put((op, i, j), v)

    def scalar(self, s):
        if s.is_Integer:
            return self.constant(int(s))
        if s.is_Symbol:
            _, a, b = str(s).split("_")
            return self.put(("param", str(s)), Fraction(int(a)+1 if a == b else 0))
        require(s.is_Add or s.is_Mul, "expected polynomial coefficient")
        t = self.scalar(s.args[0])
        for x in s.args[1:]:
            t = self.op("+" if s.is_Add else "*", t, self.scalar(x))
        return t

    def add(self, target, key, a):
        b = self.op("+", target.get(key, self.zero), a)
        if b == self.zero:
            target.pop(key, None)
        else:
            target[key] = b

    def multiply(self, f, g):
        out = {}
        for t, a in f.items():
            for s, b in g.items():
                self.add(out, tuple(sorted(t+s)), self.op("*", a, b))
        return out


def eliminate(m, *, thin=False):
    u, x, f = equations(m, thin=thin)
    linears, pivots, minor = linear_slice(m, u, x)
    a, b = sp.linear_eq_to_matrix(linears, list(x))
    require(b.is_zero_matrix, "orbit system is not homogeneous")
    c = Program()
    mat = [[c.scalar(a[i, j]) for j in range(a.cols)] for i in range(a.rows)]
    swaps, divisors = [], []
    det = Fraction(1)
    for k, col in enumerate(pivots):
        pivot = next(i for i in range(k, len(mat)) if c.at_diagonal[mat[i][col]])
        if k != pivot:
            det = -det
        swaps.append(pivot)
        mat[k], mat[pivot] = mat[pivot], mat[k]
        t = mat[k][col]
        divisors.append(t)
        det *= c.at_diagonal[t]
        mat[k] = [c.op("/", v, t) for v in mat[k]]
        for i, r in enumerate(mat):
            if i == k or r[col] == c.zero:
                continue
            h = r[col]
            mat[i] = [c.op("-", v, c.op("*", h, w)) for v, w in zip(r, mat[k])]
            # The entry is h-h, exactly zero, independently of the witness.
            require(mat[i][col] == c.zero, "pivot elimination")
    require(det == int(minor), "pivot product")
    free = [j for j in range(a.cols) if j not in pivots]
    z = [None]*a.cols
    for i, j in enumerate(free):
        z[j] = {(i,): c.one}
    for i, j in enumerate(pivots):
        z[j] = {(k,): c.op("-", c.zero, mat[i][l])
                for k, l in enumerate(free) if mat[i][l] != c.zero}
    require(len(free) == 2*m*m, "orbit rank")

    def translated(e):
        out = {}
        for powers, coeff in sp.Poly(e, *list(x)).terms():
            p = {(): c.scalar(coeff)}
            for j, r in enumerate(powers):
                for _ in range(r):
                    p = c.multiply(p, z[j])
            for t, v in p.items():
                require(len(t) <= 2, "degree increase")
                c.add(out, t, v)
        return sorted(out.items())

    rows = [translated(e) for e in f]
    return dict(m=m, index_base=0, parameters=[str(d) for d in u if d != 0],
                free=[str(x[i]) for i in free], pivots=list(pivots), swaps=swaps,
                divisors=divisors, diagonal_minor=str(minor), c=c.nodes,
                reconstruction=[sorted(v.items()) for v in z], rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--nine", dest="thin", action="store_const", const="nine",
                       help="Use the nine-parameter rank-four pattern")
    group.add_argument("--ten", dest="thin", action="store_const", const="ten",
                       help="Use the ten-parameter rank-four pattern")
    group.add_argument("--thin", action="store_true", help="Use the fourteen-parameter rank-four pattern")
    parser.add_argument("--write", type=Path, required=True)
    parser.add_argument("ranks", type=int, nargs="*", default=[1, 2, 3, 4])
    opt = parser.parse_args()
    opt.write.mkdir(exist_ok=True, parents=True)
    print(sys.version.split()[0], platform.system(), "sympy", sp.__version__)
    print("Q(d), no random input or root enumeration")
    for m in opt.ranks:
        start = time.monotonic()
        data = eliminate(m, thin=opt.thin)
        tag = "orbit"
        if opt.thin:
            data["family"] = tag = opt.thin if opt.thin in ("ten", "nine") else "thin"
        raw = (json.dumps(data, sort_keys=True, separators=(",", ":"))+"\n").encode()
        (opt.write/f"{tag}-{m}.json").write_bytes(raw)
        print("rank", m, "parameters", len(data["parameters"]), "variables",
              len(data["free"]), "quadrics", len(data["rows"]), "nodes", len(data["c"]),
              "sha256", hashlib.sha256(raw).hexdigest(), "seconds", time.monotonic()-start)
    print("maxrss (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
