import math
import random
from collections import Counter

cases=Counter()
def check(p,q,n):
    b=p+q-2; m=p*q; r=n*m//(n+b); K=m-r; lam=n*K-b*r
    assert p>=100 and p<=q<=n and n*n*25<=p*p*q
    e=2+math.isqrt(2*b+11)
    assert r>=(e+1)*n and (p-10)*n>2*r and (q-6-e)*n>2*r
    if b%2:
        base=r//n
        base-= (base-K)%2
        B=r-base*n
        L=[i*base+2*((i*B+(2*n-1 if B>n else 0))//(2*n)) for i in range(n)] + [r]
    else:
        L=[i*r//n for i in range(n+1)]
    l=[L[i]-L[i-1] for i in range(1,n+1)]
    a=[(K-b*t)%2 for t in l]; A=sum(a)
    if A<=lam:
        xc=(lam-A)//2
        s=[a[i]+2*(((i+1)*xc)//n-(i*xc)//n) for i in range(n)]
    else:
        assert A==n
        xc=(n-lam)//2
        s=[1-2*(((i+1)*xc)//n-(i*xc)//n) for i in range(1,n+1)]
        assert s[-1]==1 and all(s[i]+s[i+1]>=0 for i in range(n-1))
    cases[(b%2,A>lam,A==1, b%2 and B>n)]+=1
    assert sum(s)==lam
    assert all(t%2==u for t,u in zip(s,a))
    assert min(l)>=e and max(l)*2<p
    U=[t*(t-1)//2 for t in l]; V=[u+(K-b*t-z)//2 for u,t,z in zip(U,l,s)]
    assert sum(U)==sum(V)
    P=[0]; E=[]; D=[]; R=[]; st=0
    for i in range(n):
        P.append(P[-1]+U[i]-V[(i+1)%n])
        st+=s[i]
        E.append((L[i+1]*n-r*(i+1))*b-2*n*U[i])
        D.append(st*n-lam*(i+1))
        R.append(E[-1]+D[-1])
        assert R[-1]-R[0]==2*n*P[i]
    assert P[-1]==0
    assert max(E)-min(E)<=2*b*n
    assert max(D)-min(D)<=3*n
    assert max(P)-min(P)+2<=b+4<=e*(e-1)//2-2

rng=random.Random(411)
for p in [100,101,102,103,200,400,1000]:
    for q in [p,p+1,p+2,2*p-1,2*p,2*p+1,p*p//25-1,p*p//25]:
        for n in (q,math.isqrt(p*p*q//25)):
            check(p,q,n)
for _ in range(1000):
    p=rng.randint(100,150)
    q=rng.randint(p,p*p//25)
    n=rng.randint(q,math.isqrt(p*p*q//25))
    check(p,q,n)
print(sum(cases.values()),dict(cases))
