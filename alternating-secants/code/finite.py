"""Unrestricted finite supplement above the cubic and quartic inductions."""
import subprocess,sys
from pathlib import Path
from math import comb

def jobs():
    for p,lo,hi in ((4,17,26),(5,10,20),(6,12,18),(7,14,17),(8,16,17)):
        for n in range(lo,hi+1):
            m=comb(n,p)
            d=p*(n-p)+1
            for s in sorted({m//d,(m+d-1)//d}):
                yield f'g-{p}-{n}-{s}',p,n,s,min(m,d*s)

def main():
    verifier='build/verify'
    if '--verify' in sys.argv:
        args=sys.argv[sys.argv.index('--verify')+1:]
        if args and not args[0].startswith('--'): verifier=args[0]
    for name,p,n,s,m in jobs():
        path=Path("certificates",name+".txt")
        if '--verify' not in sys.argv:
            for seed in range(42,46):
                if '--resume' in sys.argv and path.exists() and int(path.open().readline().split()[6])==m: break
                subprocess.run(['build/discover',path,str(p),str(n),'0','0','0',str(s),'0','0','0',str(seed)],check=True)
                if int(path.open().readline().split()[6])==m:break
            else:raise ValueError((name,m))
        header=list(map(int,path.open().readline().split()))
        if header[:-1]!=[p,n,s,0,0,0,m]:raise ValueError((name,header))
        if '--verify' in sys.argv:subprocess.run([verifier,path],check=True)
if __name__=='__main__':main()
