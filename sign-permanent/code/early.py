"""Generate the initial maximal-pair table and explicit transition examples."""
import sys
from pathlib import Path
from subprocess import run
from structures import q, maxpairs, polar, read, pairs, root, cert

def put(p,A):
    n=len(A)
    p.write_text(f'{n} {q(n)}\n'+''.join(' '.join(map(str,r))+'\n' for r in A))

def first(dest,search,bound,paired):
    for n in range(1,30):
        p=dest/f'max{n}.txt'
        t=maxpairs(n)
        if n<=4:
            A=[[1]*n for _ in range(n)]
            if n in (3,4):A[-1][0]=-1
            if n==4:A=[[1,-1,1,1]]*2+[[1,1,1,1],[-1,1,1,1]]
            if polar(A)<0:
                for row in A: row[0]*=-1
            assert polar(A)==q(n)
            put(p,A)
            print(n,t,'explicit')
        else:
            c=n-2*t
            cmd=[paired,n] if not c else [bound,n] if c==1 else [search,n,t]
            for k in range(1,101):
                seed=100*n+k
                r=run(list(map(str,cmd+[seed,1200,p])),capture_output=True,text=True)
                if r.returncode==0:
                    print(n,t,Path(cmd[0]).name,seed,r.stderr.splitlines()[-1])
                    break
                if r.returncode!=1: raise RuntimeError(r.stderr)
            else: raise RuntimeError(n)
        A=read(p)
        assert pairs(A)==t and all(A[2*i]==A[2*i+1] for i in range(t))
        if n<=16: assert polar(A)==q(n)

def lifts(dest):
    for n in (2,3,6,7,14,15,30,31):
        A=read(cert/f'max{n}.txt')
        assert all(A[2*i]==A[2*i+1] for i in range(n//2))
        B=[[1]+(A[-1] if n%2 else [1]*n)]+[[(-1)**i]+row for i,row in enumerate(A)]
        assert q(n+1)==(1+n%2)*q(n)
        put(dest/f'lift{n+1}.txt',B)

if __name__=='__main__':
    if sys.argv[1]=='lifts': lifts(Path(sys.argv[2]))
    else: first(Path(sys.argv[1]),*sys.argv[2:])
