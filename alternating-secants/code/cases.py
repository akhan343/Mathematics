"""Complete enumeration of the certificates. Python 3.9+, no packages."""
from math import comb
from pathlib import Path
import subprocess, sys

def low(n):
    return (9*n*n-3*n+10)//162

def jobs():
    known={(3,7,3):34,(4,8,3):50,(4,8,4):64,(3,9,4):74}
    def basic(p,n,s):
        m=min(comb(n,p),s*(p*(n-p)+1))
        yield (f'g-{p}-{n}-{s}',(p,n,0,0,0,s,0,0,0),known.get((p,n,s),m))
    for key in known:
        yield from basic(*key)
    yield from basic(3,10,5)
    yield from basic(4,10,7)
    for p,n,s in [(3,6,2),(3,7,2),(3,7,4),(3,8,3),(3,8,4),(3,9,3),(3,9,5),
                  (4,8,2),(4,8,5)]:
        yield from basic(p,n,s)
    for n in range(10,37):
        for s in [low(n),low(n)+1]:
            if (n,s)!=(10,5):
                yield from basic(3,n,s)
    yield ('r3',(3,60,27,27,6,0,18,18,81),4374)
    for n in range(54,60):
        yield (f'r2-{n}', (3,n,27,27,0,81,3*n-122,3*n-122,0),729*(n-28))
    for n in range(30,57):
        for e in (0,1):
            a,b=3*n-41,low(n-27)+e
            m=min(comb(n,3)-comb(n-27,3),a*(3*n-8)+81*b)
            yield (f'r1-{n}-'+('hi' if e else 'lo'),(3,n,27,0,0,a,b,0,0),m)

def discover():
    for name,params,m in jobs():
        path=Path('certificates',name+'.txt')
        if '--resume' in sys.argv and path.exists() and int(path.open().readline().split()[6])==m:
            continue
        for seed in range(42,46):
            subprocess.run(['build/discover', path, *map(str,params),str(seed)],check=True)
            if int(path.open().readline().split()[6])==m:
                break
        else:
            raise ValueError((name,m))

if __name__=='__main__':
    discover()
