"""Independent reconstruction, determinant check and coverage audit.

Only requires Python's standard library and the shared library built from replay.c.
Never imports census.py, discover.py or numerical algebra software.
"""
import argparse
from collections import Counter
import ctypes as C
import hashlib
import json
from math import prod
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def library(path):
    f = C.CDLL(str(Path(path).resolve())).check_jet
    f.argtypes = [C.c_int, C.c_int, C.POINTER(C.c_int32), C.c_int, C.c_char_p, C.c_int, C.c_char_p]
    f.restype = C.c_int
    return f

def check(f, record):
    dims = tuple(record['dims'])
    d = len(dims)
    r = record['r']
    require(3 <= d <= 16 and all(type(q)==int and q>=2 for q in dims), 'invalid format')
    require(tuple(sorted(dims))==dims and prod(dims)<=10000, 'size or ordering')
    require(type(r)==int and 2<=r<=10000, 'invalid rank')
    N = prod(dims)
    D = r*(sum(dims)-d+1)
    require(D<=N, 'dimension bound')
    omit = record['omit']
    require(len(omit)==N-D and len(set(omit))==N-D, 'minor size')
    mask = bytearray(N)
    for i in omit:
        require(type(i)==int and 0<=i<N, 'omitted row')
        mask[i] = 1
    terms = record['ordinary']
    require(len(terms)==r-2, 'ordinary point count')
    x = bytearray()
    for term in terms:
        require(tuple(map(len, term))==dims, 'ordinary point dimensions')
        for v in term:
            require(v[0]==1 and all(type(a)==int and 0<=a<251 for a in v), 'bad coordinate')
            x.extend(v)
    result = f(d,r,(C.c_int32*d)(*dims),len(x),bytes(x),len(mask),bytes(mask))
    require(0<result<251, f'failed minor {dims} r={r} code={result}')
    return dims,r,D,result

def top(s):
    """Sufficient upper bound on identifiable rank, no identifiability claim."""
    u=prod(s)//(sum(s)+1-len(s))
    if s==(3,4,4) and u==5:
        u-=1
    if len(s)==4 and s[0]==s[1]==2 and s[2]==s[3]:
        u=min(u,2*s[-1]-2)
    return u

def immediate_decreases(s):
    for i,a in enumerate(s):
        if i and a==s[i-1]:
            continue
        if a>2:
            yield s[:i]+(a-1,)+s[i+1:]
        elif len(s)>3:
            yield s[1:]

def bounded(witnesses, r):
    """Grow sorted formats from the largest side DOWN, opposite to discovery.
    A global minimal format must be at the first admissible stopping node.
    A qualifying immediate decrease suffices to discard a nonminimal node.
    Any extras retained by this rule must have witnesses too.
    """
    seen=0
    stops=0
    def descend(s):
        nonlocal seen,stops
        if len(s)>=3 and top(s)>=r:
            stops+=1
            if not any(top(t)>=r for t in immediate_decreases(s)):
                require(witnesses.get(s,0)>=r, f'missing rank {r}, format {s}')
                seen+=1
            return
        for a in range(2,(s[0] if s else r-1)+1):
            descend((a,)+s)
    descend(())
    return seen,stops

def volume_cap(witnesses,cap,last):
    formats=0
    pairs=0
    extra=0
    def descend(s,remaining):
        nonlocal formats,pairs,extra
        if len(s)>=3:
            r=top(s)
            if r>s[-1]:
                formats+=1
                pairs+=r-s[-1]
                if r>last:
                    require(witnesses.get(s,0)>=r,f'missing top rank {r}, format {s}')
                    extra+=1
        for a in range(2,1+min(remaining,s[0] if s else remaining)):
            descend((a,)+s,remaining//a)
    descend((),cap)
    return formats,pairs,extra

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('library')
    parser.add_argument('--input',type=Path,default=Path('certificates.jsonl'))
    parser.add_argument('--table',type=Path,default=Path('residues.tsv'))
    parser.add_argument('--last',type=int,default=40)
    parser.add_argument('--cap',type=int,default=1024)
    parser.add_argument('--minors-only',action='store_true')
    args=parser.parse_args()
    f=library(args.library)
    witnesses={}
    cnt=Counter()
    raw=args.input.read_bytes()
    print('Certificate SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
    with args.table.open('w') as table:
        print('dims\tr\tN\tD\tminor_mod_251',file=table)
        for i,line in enumerate(raw.splitlines()):
            d,r,D,v=check(f,json.loads(line))
            require(d not in witnesses,'duplicate format')
            witnesses[d]=r
            cnt[r]+=1
            print('x'.join(map(str,d)),r,prod(d),D,v,sep='\t',file=table)
            if (i+1)%100==0:
                print('Checked',i+1,'minors',flush=True)
    print('Verified',len(witnesses),'nonzero minors modulo 251.',flush=True)
    print('Largest ambient dimension:',max(map(prod,witnesses)))
    print('Largest certified rank:',max(cnt))
    if args.minors_only:
        return
    nminimal=0
    for r in range(2,args.last+1):
        m,s=bounded(witnesses,r)
        print(f'r={r} direct minimal witnesses={m} stopping nodes={s}',flush=True)
        nminimal+=m
    print('Total minimal requests',nminimal)
    nf,np,ne=volume_cap(witnesses,args.cap,args.last)
    print(f'Product cap {args.cap}, {nf} formats, {np} pairs above largest side, {ne} top ranks above {args.last}.')
    print('Coverage audit assumes the separately justified inheritance, exclusions and largest-side bound.')
    print('This is an algebraic certificate. Identifiability is a separate hypothesis.')
if __name__=='__main__':
    main()
