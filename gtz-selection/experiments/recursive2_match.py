"""Floating exploration of matching two roots of a phased ternary tree."""
from cmath import exp
from math import pi
from random import Random
from itertools import product

W=exp(2j*pi/3)


def merge(rows):
    (l,a),(m,b0),(n,c0)=rows
    t=(l+m+n)/3
    h=(l+m*W+n*W**2)/3
    for b,c in product((b0,-b0),(c0,-c0)):
        x=(a+b+c)/3
        y=(a+b*W+c*W**2)/3
        z=(a+b*W**2+c*W)/3
        den=t*t-abs(z)**2
        if t<=0 or den<1.e-8:
            continue
        j=t-(t*(abs(y)**2+abs(h)**2)-2*(z.conjugate()*h*y).real)/den
        g=x-(2*t*y*h.conjugate()-z.conjugate()*y*y-z*h.conjugate()**2)/den
        if j>0:
            yield j,g


def all_options(v,t):
    choices=[]
    for i in range(0,len(v),3):
        choices.append(list(merge([(1-2*t,exp(1j*u)) for u in v[i:i+3]])))
    if len(v)==3:
        return choices[0]
    return [z for a in product(*choices) for z in merge(a)]


def min_max(p,t):
    opts=all_options(p,t)
    def transfer(j,g):
        r=abs(g)
        return max(2*(1-t)/(j+r),(r-j)/(2*t))
    q=max(j/abs(g) for j,g in opts)
    k=min(transfer(j,g) for j,g in opts)
    num=sum(j/abs(g)>=.7 for j,g in opts)
    return q,k,num


def randtest():
    rng=Random(1)
    for h in [25,35]:
        t=1/(1+h)
        for signal in ['random','symmetric','parallel','phase']:
            low=1
            high=0
            count=1000
            for i in range(1000):
                sig=[]
                for j in range(3):
                    phase=rng.random()*pi
                    step=pi/3*rng.choice([1,-1]) if signal=='phase' else rng.random()*pi
                    if signal=='parallel':
                        step=0
                    if signal=='random':
                        sig.extend([rng.random()*pi for _ in range(3)])
                    else:
                        sig.extend([phase+k*step for k in range(3)])
                q,k,n=min_max(sig,t)
                if q<low:
                    low=q
                    worst=sig
                high=max(k,high)
                count=min(n,count)
            print(h,signal,round(low,4),round(high,4),count,[round(c*180/pi,1)for c in worst],flush=True)


if __name__=='__main__':
    randtest()
