"""Degree bookkeeping with no packages. See degree-obstruction.tex, sections 3 and 5.

First enumerate strict schedules ending at 32 and the duplicate doublings.
Second, overapproximate *chronological* echelon histories. Even if a degree
cancellation is infeasible, allow every missing lower pivot and allow zero.
These histories are an upper cover only. No dimension follows from counting
them. Third, an independent finite sanity check of the general invariant.
"""
from itertools import combinations_with_replacement
from pathlib import Path
import json

def pairs(D):
    return combinations_with_replacement(sorted(D-{0}),2)

def strict(D,history):
    remaining=6-len(history)
    if remaining==0:
        if max(D)==32:
            yield history
        return
    for i,j in pairs(D):
        if max(D)<i+j<=32 and (i+j)*2**(remaining-1)>=32:
            yield from strict(D|{i+j},history+((i,j),))

def advances(D):
    yield None # an idle step
    for i,j in pairs(D):
        z=i+j
        if z in D:
            yield from set(range(1,z))-D
        else:
            yield z

def histories(D,H):
    if max(D)*2**(6-len(H))<32:
        return
    if len(H)==6:
        if 32 in D:
            yield H
        return
    for v in set(advances(D)):
        yield from histories(D if v is None else D|{v},H+(v,))

def checklist():
    for r in range(1,65):
        # For a fixed D and k retain the greatest permitted parameter count.
        states={frozenset({0,1}):0}
        for k in range(7):
            next_states={}
            for D,s in states.items():
                t=len(D)
                h=sum(v>r for v in D)
                c=max(0,s+2*t-k*(k-1)-4-2*h)
                if not (s<=k*(k-1) and t<=k+2 and any(
                    x<=r and 2**c<=x*x and any(
                    y<x and (not c or x<=2*y) for y in D) for x in D)):
                    raise ArithmeticError((r,k,D,s))
                if k==6:
                    continue
                def put(E,u):
                    next_states[E]=max(next_states.get(E,0),u)
                put(D,s)
                for a,b in pairs(D):
                    cost=sum((0<x<a)+(0<x<b) for x in D)
                    vals=(set(range(1,a+b))-D) if a+b in D else [a+b]
                    for v in vals:
                        put(D|{v},s+cost)
                    if a+b in D:
                        put(D,s+cost)
            states=next_states
    print("Growth bound verified on the enlarged state sets for k <= 6 and 1 <= r <= 64.")

def run():
    D={0,1}
    chains=list(strict(D,()))
    if len(chains)!=20:
        raise ArithmeticError("strict path count")
    print("Strict paths listed as pairs of degrees")
    for path in chains:
        print(*path)
    print("Duplicate schedules before reduction by the old space")
    for d in [2,4,8,16,32]:
        print(*[(u//2,u//2) for u in sorted([2,4,8,16,32,d])])
    print("Chronological pivot histories, with '-' for a redundant step")
    hs=sorted(tuple(v or 0 for v in h) for h in histories(D,()))
    for h in hs:
        print(*(i or '-' for i in h))
    print(len(hs),"possible histories in the enlarged set")
    text=(Path(__file__).resolve().parents[1]/"lean/MF25/Histories.lean").read_text()
    table=text.split("def table : List (List ℕ) := ",1)[1].split("set_option",1)[0]
    if [list(t) for t in hs]!=json.loads(table):
        raise ArithmeticError("disagreement with the kernel-checked table")
    print("All 70 chronological records agree with the explicit Lean table.")
    checklist()

if __name__=="__main__":
    run()
