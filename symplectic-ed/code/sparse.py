"""Generate the polynomial ideal of SparseDegree.lean over its rational function field.

Use --write DIR to export the ordinary square equations in JSON. Symbol names
are zero based and exponents use **. With --small, check the rank-one quotient
by exact standard-monomial counting. See check_sparse.py for rank two.
"""
from argparse import ArgumentParser
import hashlib
import json
import platform
from pathlib import Path
import resource
import sys
import time

import sympy as sp
from systems import J, mat, original


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def sparse_data(m, *, thin=False):
    n = 2*m
    if thin in ("ten", "nine"):
        require(m == 4, "marked test is for rank four")
        marks = (0,) if thin == "nine" else (0, 1)
        return sp.Matrix(8, 8, lambda i, j: sp.Symbol(f"d_{i}_{j}")
                         if i == j or (i == 3 and j in marks) else 0)
    def allowed(i, j):
        if i == j:
            return True
        if i % m < 3 or j % m >= i % m:
            return False
        if not thin:
            return j % m != 2
        # ThinPattern.keep retains two entries in each of the first
        # three blocks. All later strictly lower blocks are retained.
        if j % m == 0:
            return (i < m) != (j < m)
        if j % m == 1:
            return j >= m
        if j % m == 2:
            return i >= m
        return True
    return sp.Matrix(n, n, lambda i, j:
                     sp.Symbol(f"d_{i}_{j}") if allowed(i, j) else 0)


def equations(m, *, thin=False):
    n = 2*m
    x = mat("x", n)
    u = sparse_data(m, thin=thin)
    j = J(m)
    alt = x.T*j*x-j
    r = (u-x).T*x*j
    sym = r+r.T
    system = (alt+sym).applyfunc(sp.expand)
    # Test both inclusions of the ideals against the original split equations.
    split = original(u, x)
    recovered = (system-system.T)/2, (system+system.T)/2
    recovered = [a[i, k] for order, a in enumerate(recovered)
                 for i in range(n) for k in range(i+1-order, n)]
    require(len(recovered) == len(split) == n*n, "wrong number of equations")
    require(all(sp.expand(a-b) == 0 for a, b in zip(recovered, split)), "split")
    require((system.T+alt-sym).applyfunc(sp.expand).is_zero_matrix, "transpose")
    return u, x, system


def linear_slice(m, u, x):
    # Skew-symmetric matrices commuting with J. Pair their left and right
    # motions against the data. The diagonal witness certifies linear rank only.
    from systems import basis
    z = sp.zeros(m)
    skew = [sp.diag(a, a) for a in basis(m, -1)]
    skew += [z.row_join(b).col_join((-b).row_join(z)) for b in basis(m)]
    require(len(skew) == m*m, "generator dimension")
    j = J(m)
    require(all(a.T == -a and a*j == j*a for a in skew), "generator")
    rows = [list(a*u) for a in skew] + [list(u*a) for a in skew]
    linear = sp.Matrix(rows)
    d = {u[i, k]: i+1 if i == k else 0
         for i in range(2*m) for k in range(2*m) if u[i, k] != 0}
    witness = linear.xreplace(d)
    pivots = witness.rref()[1]
    require(len(pivots) == 2*m*m, "deficient orbit")
    minor = witness[:, list(pivots)].det()
    require(minor != 0, "zero minor")
    return linear*sp.Matrix(list(x)), pivots, minor


def small_length(m, u, x, system, linear):
    # Over Q(d), solve the linear orbit constraints and count all standard
    # monomials of the remaining equations, including multiplicity.
    unknowns = list(x)
    base = sp.QQ.frac_field(*sorted(u.free_symbols, key=str))
    a, b = sp.linear_eq_to_matrix(linear, unknowns)
    require(b.is_zero_matrix, "linear part")
    sol = next(iter(sp.linsolve((a, b), unknowns)))
    rewrite = {v: w for v, w in zip(unknowns, sol) if v != w}
    y = [v for v in unknowns if v not in rewrite]
    reduced = [sp.cancel(e.xreplace(rewrite)) for e in system]
    gb = sp.groebner(reduced, *y, order="grevlex", domain=base, method="f5b")
    require(gb.is_zero_dimensional, "positive dimension")
    powers = [g.LM(order=gb.order).exponents for g in gb.polys]
    todo = {(0,)*len(y)}
    standard = set()
    while todo:
        v = todo.pop()
        if v in standard or any(all(i >= j for i, j in zip(v, p)) for p in powers):
            continue
        standard.add(v)
        for i in range(len(y)):
            todo.add(tuple(a+int(j == i) for j, a in enumerate(v)))
    return len(standard)


def run(m, folder, small):
    start = time.monotonic()
    u, x, system = equations(m)
    linear, pivots, minor = linear_slice(m, u, x)
    q = len(u.free_symbols)
    require(q == (2*m if m <= 3 else 2*m*(m-2)), "parameter count")
    obj = dict(m=m, field="rational functions over Q", index_base=0,
               parameters=[str(y) for y in u if y != 0],
               data=[[str(y) for y in row] for row in u.tolist()],
               unknowns=list(map(str, x)), equations=list(map(str, system)),
               orbit_equations=list(map(str, linear)),
               witness_pivots=list(pivots), witness_determinant=str(minor))
    payload = (json.dumps(obj, sort_keys=True, indent=2)+"\n").encode()
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
        (folder/f"sparse-{m}.json").write_bytes(payload)
    print("rank", m, "parameters", q, "unknowns and equations", len(system),
          "orbit rank", len(pivots), "minor", minor)
    print("sha256", hashlib.sha256(payload).hexdigest())
    if small and m == 1:
        length = small_length(m, u, x, system, linear)
        print("symbolic quotient length", length)
        require(length == 4, "unexpected length")
    else:
        print("quotient length unevaluated")
    print("seconds %.3f" % (time.monotonic()-start), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path)
    parser.add_argument("--small", action="store_true")
    parser.add_argument("ranks", type=int, nargs="*", default=[1, 2, 3, 4])
    args = parser.parse_args()
    print(sys.version.split()[0], platform.system(), "sympy", sp.__version__)
    print("Exact. No random inputs, root search or root certificates.")
    for m in args.ranks:
        if m < 1:
            parser.error("ranks must be positive")
        run(m, args.write, args.small)
    print("maxrss (Darwin bytes, Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

