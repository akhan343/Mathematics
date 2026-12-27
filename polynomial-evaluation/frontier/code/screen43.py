"""Dimension and adjacent-duplicate filters for all seven-product degrees >=43."""
from collections import Counter
from itertools import combinations_with_replacement

def histories(m=7,r=43):
    def rec(d,p,n,h):
        if max(d)*2**n<r:return
        if p+n*(2*(len(d)-2)+n-1)+len(d)+n-1<r:return
        if n==0:
            for t in d:
                if t>=r and p+sum(x<t for x in d)>=t:
                    yield t,d,h,p+sum(x<t for x in d)-t
            return
        yield from rec(d,p,n-1,h)
        for x,y in combinations_with_replacement(sorted(d[1:]),2):
            cap=sum(0<i<x for i in d)+sum(0<i<y for i in d)
            if d==(0,1,2,4) and x==y==4:
                cap=min(cap,3)
            candidates=(x+y,) if x+y not in d else sorted(set(range(1,x+y))-set(d))
            for z in candidates:
                c=min(cap,z-sum(i<z for i in d))
                yield from rec(d+(z,),p+c,n-1,h+((x,y,z),))
    yield from rec((0,1),0,m,())

def impossible(d,h):
    for j,(x,y,z) in enumerate(h):
        if j==0 or h[j-1]!=(x,y,x+y) or z>=x+y:continue
        base=d[:j+1]
        if y!=max(base):continue
        b=sorted(base)[-2]
        if z>max(2*b,y) and z-y not in base:
            return True
    return False
def survives(d,h,excess):
    # Two 16-gates over the degree-eight register determine an affine
    # line in a space of dimension <=6, so the 12 raw weights cost <=10.
    if impossible(d,h):return False
    loss=2 if h[:5]==((1,1,2),(2,2,4),(4,4,8),(8,8,16),(8,8,12)) else 0
    return excess>=loss
if __name__=="__main__":
    records=list(histories())
    print("before adjacent cancellations", Counter(t for t,d,h,e in records))
    print("after adjacent cancellations",Counter(t for t,d,h,e in records if not impossible(d,h)))
    for t,d,h,e in records:
        print(t,d,h,e, "impossible" if impossible(d,h) else "dominant candidate" if survives(d,h,e) else "rank loss")
    live=[(t,d) for t,d,h,e in records if survives(d,h,e)]
    if live!=[(44,(0,1,2,4,8,12,24,20,44))]:
        raise ArithmeticError("unexpected surviving histories")
    print("Sole remaining history",live[0])
