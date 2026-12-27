"""Exact small-box check in the proof of the nearly tetrahedral case.

Each interval is a pair of rational endpoints.  The ordered components
of the fourth coefficient vector lie in [-1/10,1] with minimum <= 9/10.
"""
from fractions import Fraction as F
from collections import Counter
b=Counter()
def test(box,k):
    lo,hi=zip(*box)
    if sum(hi)<F('1.9') or hi[2]<lo[1] or hi[1]<lo[0]:
        b["bound"]+=1
        return
    def sq(x):
        l,h=x
        return (min(l*l,h*h) if l*h>0 else 0,max(l*l,h*h))
    def times(a,z):
        w=[t*u for t in a for u in z]
        return min(w),max(w)
    def add(*a):
        return tuple(map(sum,zip(*a)))
    g=(F('-.334'),F('-.332'))
    y=[add(box[i], times(g,add(box[(i+1)%3],box[(i+2)%3]))) for i in range(3)]
    n=add(*(times(t,u) for t,u in zip(box,y)))
    if not n[0]<=1<=n[1]:
        b["norm"]+=1
        return
    for i in range(3):
        f=add(sq(g),sq(y[i]),sq(y[i-1]),times((-3,)*2,times(g,times(y[i],y[i-1]))))
        if f[1]<=F(4,9):
            b["pair"]+=1
            return
    if k==0:raise ValueError(box)
    i=max(range(3),key=lambda i:hi[i]-lo[i]);m=(lo[i]+hi[i])/2
    for d in [(lo[i],m),(m,hi[i])]:
        x=box.copy();x[i]=d;test(x,k-1)
test([(F('-.1'),F('.9'))]+[(F('-.1'),F(1))]*2,39)
if b != Counter(pair=187, norm=136, bound=97):
    raise ArithmeticError("unexpected leaf count")
print("near tetrahedron:", sum(b.values()), "leaves", dict(b))
