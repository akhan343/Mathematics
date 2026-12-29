#!/usr/bin/env python3
"""Independent replay of the four public square certificates using uniform errors.

Run with Python 3 and NumPy. No call to the original verifier. The inputs are
hash-checked against the FR-09 review. See README.md for sources and proof.
"""
from fractions import Fraction as Rat
from hashlib import sha256
import json
from pathlib import Path
import sys
import numpy as np


HASHES = {
    166: "38c5736270d793594865037bed7e36a77f2ead7c8b2c6a52bb3839fef54117f9",
    209: "df4e8d7e59b3ffad0dca005d2a9f03d9e8085467691bf8cf40399af0ce93f117",
    256: "3a42e436c99a126cc37f60106213553567b1ac34faf8dac32764873a02733fc2",
    1505: "226c6fc4cfa38756b0118b0f4939c8944506a09bf7d732c0af86570277537737",
}
Q, S = 1 << 80, 1 << 22


def anchor(p, D):
    q = D*D + p*p
    return (Q*(D*D-p*p)//q, Q*(2*p*D)//q)


def mul(x, y):
    a, b = x
    c, e = y
    return a*c + b*e, b*c - a*e


def model(data, d):
    h, n = (d-1)//2, d-1
    selectors = data["selected_variables"]
    den = data["anchor_half_angle_denominator"]
    phases = [anchor(p, den) for p in data["anchor_half_angle_numerators"]]
    if (len(phases) != h+n or len(selectors) != n or len(set(selectors)) != n
            or min(selectors) < 0 or max(selectors) >= h+n):
        raise ValueError("phase format")
    a = [(0, 0)] + phases[:h]
    if d % 2 == 0:
        a.append((Q, 0))
    a += [(x, -y) for x, y in reversed(phases[:h])]
    b = [(Q, 0)] + phases[h:]
    F = []
    C = []
    for s in range(1, d//2+1):
        A, B = ([mul(z, w) for z, w in zip(v, v[s:]+v[:s])] for v in [a, b])
        rx, ry = [], []
        for v in selectors:
            U, k, t = (A, 4, v+1) if v < h else (B, 2, v-h+1)
            x, y = U[t]
            u, w = U[t-s]
            rx.append((k*(w-y)*S + Q*Q//2)//(Q*Q))
            ry.append((k*(x-u)*S + Q*Q//2)//(Q*Q))
        F.append(sum(x for x, _ in A+B))
        C.append(rx)
        if 2*s < d:
            F.append(sum(y for _, y in A+B))
            C.append(ry)
    return F, C


def replay(folder, d):
    buf = (folder / f"conference_certificate_d{d}.json").read_bytes()
    if sha256(buf).hexdigest() != HASHES[d]:
        raise ValueError("unrecognized certificate")
    data = json.loads(buf)
    n = d-1
    F, C = model(data, d)
    N, D = data["inverse_numerators"], data["inverse_denominator"]
    r = Rat(data["radius_numerator"], data["radius_denominator"])
    if not (D > 0 and r > 0 and len(N) == n and all(len(row) == n for row in N)):
        raise ValueError("shape or scale")
    worst = max(sum(abs(x) for x in row) for row in N)
    K = Rat(worst, D)
    a = Rat(max(abs(sum(x*y for x, y in zip(row, F))) for row in N), D*Q**2)
    a += K * Rat(8*d, Q)
    peak = max(abs(x) for row in C for x in row)
    if max(worst, peak, worst*peak + D*S) >= 2**63:
        raise OverflowError
    Z = np.asarray(N, dtype=np.int64) @ np.asarray(C, dtype=np.int64)
    for i in range(n):
        Z[i, i] -= D*S
    b = Rat(max(sum(map(abs, row.tolist())) for row in Z), D*S) + K*n/S
    selfmap = a+b*r+16*d*K*r*r
    lip = b+32*d*K*r
    if not (b < 1 and selfmap < r and lip < 1):
        raise ArithmeticError("contraction test failed")
    return dict(d=d, sha256=HASHES[d], a=str(a), b=str(b), K=str(K), radius=str(r),
                selfmap=str(selfmap), lipschitz=str(lip))


if __name__ == "__main__":
    print(json.dumps([replay(Path(sys.argv[1]), d) for d in HASHES], indent=2))
