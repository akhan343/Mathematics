"""Check graph.json exactly, independently of the modular sampling code."""
import json
from pathlib import Path
import platform
import resource
import time

import sympy as sp

start = time.monotonic()
path = Path(__file__).resolve().parents[1] / "certificates" / "graph.json"
certificate = json.loads(path.read_text())
assert certificate["variables"] == ["T", "U11", "U12", "U21", "U22"]
x = sp.symbols("T a b c d")
T, a, b, c, d = x
rows = certificate["terms"]
assert all(len(row) == 6 and all(type(i) is int for i in row) and
           all(i >= 0 for i in row[:-1]) and row[-1] != 0 for row in rows)
coeffs = {tuple(row[:-1]): row[-1] for row in rows}
assert len(coeffs) == len(rows)
P = sp.Poly.from_dict(coeffs, *x, domain=sp.ZZ)
assert P.total_degree() == 8 and P.degree(T) == 4

# Match the polynomial checked in Lean after expanding its two invariants.
D, Q, t, L = sp.symbols("D Q t L")
F = (T**4 - 3*Q*T**3 + (D**2-20*D+3*Q**2-8)*T**2
     + (-2*D**2*Q+22*D*Q-Q**3-20*Q)*T + (D-1)**2*(Q**2-16*(D-1)))
assert P == sp.Poly(F.subs({D: a*d-b*c, Q: a*a+b*b+c*c+d*d}), *x, domain=sp.ZZ)
assert sp.expand(F.subs({D: 1+t*t-t*L, Q: (1+t*t)*L-4*t, T: t*t*L})) == 0

# A specialization and explicit finite-field witnesses, without factoring.
f = sp.Poly(P.as_expr().subs({a: 1, b: 0, c: 0, d: 2}), T, domain=sp.ZZ)
assert f.degree() == 4 and f.LC() == 1
g = f.set_modulus(2)
assert g == sp.Poly(T**4+T**3+T**2+T+1, T, modulus=2)
assert sp.Poly(T**16-T, T, modulus=2).rem(g).is_zero
for i, u, v in [(1, 1, T*T+1), (2, T**3+T+1, T**3+T*T)]:
    assert sp.Poly(u*g.as_expr()+v*(T**(2**i)-T)-1, T, modulus=2).is_zero
print("python3 symplectic-ed/code/check_graph.py")
print("Python", platform.python_version(), "SymPy", sp.__version__,
      "deterministic integer and binary polynomial identities")
print("Verified", len(rows), "terms against the Lean formula and checked its scalar identity")
print("Specialized monic polynomial", f.as_expr(), "irreducible mod 2")
print("Generic m=1 count 4 using GraphPlane.exact_graph_plane. No numerical roots used.")
print("seconds", round(time.monotonic()-start, 3), "peak RSS in Darwin bytes",
      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

