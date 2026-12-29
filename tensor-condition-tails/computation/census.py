"""Enumerate potentially interesting parameter ranges without using identifiability guesses."""
from math import prod

def width(dims):
    return 1 + sum(q - 1 for q in dims)

def excluded(dims, r):
    return (dims == (3,4,4) and r == 5) or (len(dims)==4 and dims[:2]==(2,2)
       and dims[2]==dims[3] and r==2*dims[2]-1)

def first_prefixes(r, dims=()):
    if len(dims)>=3 and prod(dims)>=r*width(dims) and not excluded(dims,r):
        yield dims
        return
    for s in range(dims[-1] if dims else 2, r):
        yield from first_prefixes(r, dims+(s,))

def extends(dims,small):
    return len(dims)>=len(small) and all(a >= b for a,b in zip(reversed(dims),reversed(small)))

def minimal(r):
    ans=[]
    for d in sorted(first_prefixes(r), key=lambda d:(prod(d),d)):
        if not any(extends(d,x) for x in ans):
            ans.append(d)
    return ans

def products(cap,dims=(),size=1):
    if len(dims)>=3:
        yield dims
    for q in range(dims[-1] if dims else 2, cap//size+1):
        yield from products(cap,dims+(q,),size*q)

def requests(last=40,cap=1024):
    wanted={}
    for r in range(2,last+1):
        for t in minimal(r):
            wanted[t]=max(r,wanted.get(t,0))
    for dims in products(cap):
        r=prod(dims)//width(dims)
        if excluded(dims,r):
            r-=1
        if r > max(last,dims[-1]):
            wanted[dims]=max(wanted.get(dims,0),r)
    # Include top-rank tests deliberately outside the main bounded scans.
    for dims in [(2,2,2),(3,3,3),(5,11,12),(4,20,20),(4,25,25),(5,12,12),(6,10,11),
                 (5,10,14),(5,12,15),(6,11,12),(7,10,11),(8,9,12),
                 (3,6,7,8),(2,5,11,12),(2,8,8,8)]:
        wanted[dims]=max(wanted.get(dims,0),prod(dims)//width(dims))
    return sorted(wanted.items(),key=lambda v:(v[1],v[0]))
