#!/usr/bin/env python3
"""Dense exact reference checks for the adaptive sparse experiment."""
import argparse
import hashlib
import json
import platform
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter

from adaptive import adaptive
from verify import add, ident, inverse, mm, mv, scale, tr, positive
from check_variant import energy, fixed, q


def dense(n, coo):
    A = [[F(0)]*n for _ in range(n)]
    for i,j,a in coo:
        A[i][j] = a
    return A


def encode(ratio):
    # Decimal output is descriptive. The exact comparison uses the rational.
    return float(ratio)**0.5


class Oracle:
    def __init__(self, raw, b, eps, p, bits, n,A,c,C,signs,pick,h,ell,K,D,s,U,action_bits,record):
        self.raw, self.b, self.eps = raw,b,eps
        self.A, self.s = dense(n,A), s
        self.U, self.bits = U, action_bits
        self.h, self.r, self.record = h,len(pick),record
        self.record["certificates"] = []
        self.record["actions"] = 0
        g = F(1,max(abs(a) for row in raw for a in row))
        assert self.A == scale(g,raw)
        assert c == [F(a,max(map(abs,b))) for a in b]
        T = fixed(self.A,0,record["j"]+2)
        assert T == dense(n,C)
        if not pick:
            assert K == D == []
            return
        W = [[signs[i]*(-1)**bin(i&j).count("1") for j in pick] for i in range(n)]
        Z = scale(1/h,mm(T,tr(T)))
        for _ in range(ell):
            W = mm(Z,W)
        self.Y = mm(tr(T),W)
        core = add(scale(h,add(ident(self.r),mm(tr(W),W))),mm(tr(self.Y),self.Y))
        assert K == core
        X = scale(F(1,2**(4*p)),ident(self.r))
        K1 = fixed(core,U,bits)
        for _ in range(8*p):
            T = fixed(X,U,bits)
            X = add(scale(2,X),scale(-1,mm(T,fixed(mm(K1,T),U,bits))))
        assert X == D
        assert positive(add(K,scale(F(-1,2**p),ident(self.r))))
        assert max(abs(a) for row in K for a in row) <= 2**p
        err = max(abs(a-b) for u,v in zip(X,inverse(K)) for a,b in zip(u,v))
        record["max_inverse_error"] = float(err)
        assert err < F(1,2**p)
        self.D = fixed(D,U,action_bits)

    def action(self, x, result):
        v = max(map(abs,x))
        if self.r and v:
            y = mv(tr(self.Y), [F(a,v) for a in x])
            z = mv(self.Y,mv(self.D,[q(a,self.U,self.bits) for a in y]))
            expected = [(a-v*b)/self.h for a,b in zip(x,z)]
        else:
            expected = [a/self.h for a in x]
        assert expected == result
        self.record["actions"] += 1

    def certify(self,y,passed):
        den = energy(y)
        val = energy(mv(self.A,y))
        assert (den > 0 and val <= 4*self.s*den) == passed
        self.record["certificates"].append(dict(passed=passed,
            quotient_over_threshold=float(val/(4*self.s*den)) if den else None))

    def residual(self,candidate,accepted):
        ratio = energy([a-b for a,b in zip(mv(self.raw,candidate),self.b)])/energy(self.b)
        assert (ratio <= self.eps**2) == accepted
        self.record["relative_residual"] = encode(ratio)
        self.record["ratio_squared_sha256"] = hashlib.sha256(
            f"{ratio.numerator:x}/{ratio.denominator:x}".encode()).hexdigest()


cases = {
    "bounded_tail": [[16,8,0,0],[0,-8,0,0],[0,0,3,0],[0,0,0,-2]],
    "negative": [[-8,0,0],[0,-6,0],[0,0,-4]],
    "nonnormal": [[8,5,0],[0,-8,2],[0,0,4]],
    "mixed": [[9,1,0],[-2,7,1],[0,-2,-5]],
    "strong": [[12,2,0,0],[0,4,0,0],[0,0,1,0],[0,0,0,-1]],
}


def execute(name, seed, eps=F(1,16), kappa=F(1), **opts):
    raw = cases[name]
    n = len(raw)
    b = [F(-22,7),F(4),F(9,4), F(-1,3)][:n]
    inverse(raw)  # also verifies nonsingularity, outside the measured run
    if n == 4:
        high = [list(map(F,u[:2])) for u in raw[:2]]
        u,v = abs(raw[2][2]), abs(raw[3][3])
        assert u >= v and F(u,v) <= kappa
        assert positive(add(mm(tr(high), high),scale(-u*u,ident(2))))
    coo = [(i,j,a) for i,row in enumerate(raw) for j,a in enumerate(row) if a]
    p,bits = opts.get("p",12),opts.get("bits",64)
    def observe(*args):
        return Oracle(raw,b,eps,p,bits,*args)
    ans, row = adaptive(n,coo,b,2,kappa,eps,seed,observe,**opts)
    assert (ans is not None) == (row["status"]=="accepted")
    for j,r in enumerate(row["trials"]):
        assert j == r["j"] and F(r["s"]) == F(n*n,4**j)
        if r["status"] != "row_cap":
            progress = any(x["passed"] for x in r["certificates"])
            assert progress == (r["status"]=="advance")
            assert r["actions"] == 2**row["depth"] * (row["probes"]*row["power_steps"]+int(not progress))
    assert sum(x.get("actions",0)+16*p*len(x["selected"]) for x in row["trials"]
               if x["status"] != "row_cap") == row["cost"]["calls"]
    charge = row["cost"]
    assert charge["slots"] == sum(r["slots"] for r in row["trials"])+sum(charge["phases"]["initial"])
    assert charge["bits"] == (8+n*row["probes"])*len(row["trials"])
    row["case"] = name
    return row


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path)
    group.add_argument("--check", type=Path)
    args = ap.parse_args()
    schedule = [
        ("negative",1,"accepted",{}),
        ("nonnormal",8,"accepted",{}),
        ("mixed",10,"accepted",{}),
        ("strong",8,"accepted",{}),
        ("bounded_tail",1,"accepted",dict(kappa=F(3,2))),
        ("negative",5,"row_cap",{}),
        ("negative",1,"trial_limit",dict(cap=1)),
        ("negative",1,"residual_failure",dict(depth=1)),
    ]
    rows, times = [], []
    for name,seed,status,opts in schedule:
        start = perf_counter()
        row = execute(name,seed,**opts)
        times.append(round(perf_counter()-start,6))
        assert row["status"] == status
        rows.append(row)
        c = row["cost"]
        print(f"{name:13s} {status:17s} {len(row['trials'])} trials  {c['slots']:9d} slots  "
              f"{times[-1]:7.3f}s",flush=True)
    if args.output:
        payload = dict(runs=rows,seconds_including_oracles=times,python=platform.python_version())
        args.output.write_text(json.dumps(payload,sort_keys=True,indent=2)+"\n")
    if args.check:
        saved = json.loads(args.check.read_text())
        assert saved["runs"] == rows
        print("All deterministic fields match.")


if __name__ == "__main__":
    main()
