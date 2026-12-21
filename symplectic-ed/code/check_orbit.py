"""Replay orbit JSON with rational arithmetic independently of the exporter.

The coefficient check covers every monomial in the 2*m*m variables at two
explicit data. The general algebra isomorphism is proved in OrbitLength.lean.
"""
import hashlib
import json
from operator import add, sub, mul, truediv
from pathlib import Path
import platform
import resource
import sys
import time

import flint
from flint import fmpq as Q, fmpq_mat as Mat


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def evaluate(program, parameters):
    arithmetic = {"+": add, "-": sub, "*": mul, "/": truediv}
    c = []
    for op, *args in program:
        if op == "int":
            value = Q(args[0])
        elif op == "param":
            value = parameters[args[0]]
        else:
            i, j = args
            check(0 <= i < len(c) and 0 <= j < len(c), "noncausal circuit")
            value = arithmetic[op](c[i], c[j])
        c.append(value)
    return c


def replay(d, trial):
    m = d["m"]
    n = 2*m
    size = 2*m*m
    u, j = Mat(n, n), Mat(n, n)
    for i in range(m):
        j[i, m+i], j[m+i, i] = 1, -1
    values = {}
    check(d.get("family","orbit") in {"orbit","thin","ten","nine"}, "unknown support")
    if d.get("family") in {"ten", "nine"}:
        check(m == 4, "marked rank")
    def selected(i, k):
        if d.get("family") == "nine":
            return (i, k) == (3, 0)
        if d.get("family") == "ten":
            return (i, k) in {(3, 0), (3, 1)}
        if i % m < 3 or k % m >= i % m:
            return False
        if d.get("family") != "thin":
            return k % m != 2
        u, v = i // m, k // m
        if k % m >= 3:
            return True
        return (u, v) in (
            {(0,1), (1,0)}, {(0,1), (1,1)}, {(1,0), (1,1)}
        )[k % m]
    for i in range(n):
        for k in range(n):
            if i == k:
                u[i, k] = i+1+trial*(i+2)**2
            elif selected(i, k):
                u[i, k] = Q(trial*(-1)**(i+k)*(i+2*k+1), 37)
            else:
                continue
            values[f"d_{i}_{k}"] = u[i, k]
    check(d["parameters"] == list(values), "parameter support")
    c = evaluate(d["c"], values)
    pivots = d["pivots"]
    free = [i for i in range(n*n) if i not in pivots]
    check(len(free) == len(set(pivots)) == size, "number of variables")
    check(d["free"] == [f"x_{v//n}_{v%n}" for v in free], "coordinate order")
    basis = [Mat(n, n) for _ in free]
    check(len(d["reconstruction"]) == n*n, "matrix size")
    for i, terms in enumerate(d["reconstruction"]):
        for (k,), a in terms:
            check(0 <= k < size, "free coordinate")
            basis[k][i//n, i%n] += c[a]
    for i, v in enumerate(free):
        for k, mat in enumerate(basis):
            check(mat[v//n, v%n] == int(i == k), "projection")
    # Build generators directly as in the Lean action of a matrix unit.
    # Use both left and right actions, without using the exporter's ordering.
    orbit = []
    for i in range(m):
        for k in range(m):
            g = Mat(n, n)
            for a, b in [(i, k), (i+m, k+m), (i, k+m), (k, i+m)]:
                g[a, b] += 1
                g[b, a] -= 1
            check(g*j == j*g and g == -g.transpose(), "Lie generator")
            orbit.extend([g*u, u*g])
    rows = Mat([v.entries() for v in orbit])
    proj = Mat([v.entries() for v in basis]).transpose()
    check(rows*proj == Mat(size, size), "linear annihilation")
    # Fixing the free coordinates must determine the remaining ones.
    minor = Mat([[rows[r, t] for t in pivots] for r in range(size)]).det()
    check(minor != 0, "rank of orbit")
    # Generator bases differ by an invertible constant change.
    # Check the determinant from the exporter's elimination in its own basis.
    det = Q(1)
    check(len(d["swaps"]) == len(d["divisors"]) == size, "blocks")
    for i, (r, k) in enumerate(zip(d["swaps"], d["divisors"])):
        check(c[k] != 0, "pivot")
        det *= c[k] if r == i else -c[k]
    if not trial:
        check(det == Q(int(d["diagonal_minor"])), "determinant")
    check(len(d["rows"]) == n*n, "equation count")
    coefficients = {}
    for row, terms in enumerate(d["rows"]):
        for term, a in terms:
            check(len(term) <= 2 and sorted(term) == term and
                  all(0 <= i < size for i in term), "bad monomial")
            key = tuple(term)
            if key not in coefficients:
                coefficients[key] = Mat(n, n)
            coefficients[key][row//n, row%n] += c[a]

    def verify(key, expected):
        check(coefficients.pop(key, Mat(n, n)) == expected, ("coefficient", key))

    verify((), -j)
    for i, x in enumerate(basis):
        l = u.transpose()*x*j
        verify((i,), l+l.transpose())
        for k in range(i, size):
            y = basis[k]
            w = x.transpose()*j*y
            a = x.transpose()*y
            if i != k:
                w = w-w.transpose()
                a = a+a.transpose()
            r = a*j
            verify((i, k), w-r-r.transpose())
    check(not coefficients, "stray coefficients")
    print("trial", trial, "full orbit rank", size, "monomials checked",
          (size+1)*(size+2)//2, "in each of", n*n, "rows")
    return minor/det


if __name__ == "__main__":
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__)
    print("Exact rational checks on two data per rank. No root count or randomness.")
    for name in sys.argv[1:]:
        start = time.monotonic()
        raw = Path(name).read_bytes()
        data = json.loads(raw)
        print("rank", data["m"], "sha256", hashlib.sha256(raw).hexdigest())
        r = replay(data, 0)
        check(replay(data, 1) == r, "inconsistent determinant ratio")
        print("change of generator determinant", r, "seconds", time.monotonic()-start)
    check(len(sys.argv) > 1, "supply orbit-*.json paths")
    print("maxrss (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
