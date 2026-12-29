"""Reduced SDP on two 2-by-2 Gram blocks, solved by dyadic bisection."""
from fractions import Fraction as Q
import json
from pathlib import Path


def f(t):
    return 4-32*t+144*t*t+64*t**3


def deriv(t):
    return -32+288*t+192*t*t


def block(t, coefficient, correction):
    u, v = -t, 1-t
    # Gram matrix coefficient*(u,v)^T(u,v)+correction*(1,1)^T(1,1).
    a = coefficient*u*u + correction
    b = coefficient*u*v + correction
    c = coefficient*v*v + correction
    # LDL^T with unit lower triangular L
    return [str(b/a), str(a), str(c-b*b/a)]


def generate(bits=96):
    lo, hi = Q(0), Q(1)
    for _ in range(bits):
        t = (lo+hi)/2
        if deriv(t) > 0:
            hi = t
        else:
            lo = t
    t = hi
    return dict(upper_node=str(t), epsilon=str(f(t)-t*deriv(t)),
                P=block(t,144+128*t,Q(0)), Q=block(t,208+128*t,deriv(t)))


if __name__ == "__main__":
    doc = generate()
    Path("gram.json").write_text(json.dumps(doc, indent=2)+"\n")
    print("lower", float(Q(doc["epsilon"])), "gap", float(f(Q(doc["upper_node"]))-Q(doc["epsilon"])))
