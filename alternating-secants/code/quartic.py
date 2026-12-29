"""Degree four staircases. Run from the root of the project."""
from math import comb
from pathlib import Path
from subprocess import run
from sys import argv

def inc(n):
    return (16*n*n+104*n+259)//64

def start(r,e):
    t=r+8 if r<9 else r
    a=(comb(t,4)+e*(4*t-16))//(4*t-15)
    return a-(inc(r)+e) if r<9 else a

def params(m,j,e):
    if j==0:return start(m,e),0
    if j==1:return inc(m)+e,start(m,e)
    if j==2:return 4*m+29,inc(m)+e
    if j==3:return 32,4*m+29
    if j==4:return 0,32
    raise ValueError(j)

def jobs():
    for j,lo,hi in [(4,0,1),(0,9,17),(1,4,12),(2,0,8),(3,0,8)]:
        for m in range(lo,hi):
            n=m+8*j
            rows=sum((-1)**i*comb(j,i)*comb(n-8*i,4) for i in range(j+1))
            for e in range(1+(j<3)):
                a,b=params(m,j,e)
                cols=a*(4*n-15)+32*j*b
                order=rows if e or j>=3 else cols
                assert order==min(rows,cols)
                name=f'q{j}-{m}-'+('hi' if e else 'lo') if j<3 else f'q3-{m}' if j==3 else 'q4'
                tags=[b]*j+[0]*(3-j)
                yield name,(4,n,*([8]*j+[0]*(3-j)),a,*tags),order

def main():
    for name,params_,m in jobs():
        path=Path('certificates',name+'.txt')
        if '--resume' in argv and path.exists() and int(path.open().readline().split()[-2])==m:
            continue
        for seed in range(42,46):
            run(['build/discover',path,*map(str,params_),str(seed)],check=True)
            if int(path.open().readline().split()[-2])==m:break
        else:raise ValueError((name,m))
if __name__=='__main__':main()
