"""Generate the 36 six-step kernel-checkable induction certificates."""
from pathlib import Path
from math import comb
import subprocess,sys

def inc(m,e):return (6*m+17+8*e)//9

def start(m,e):
    if m==7:return 2+2*e
    if m==9:return 3+2*e
    if m<6:return start(m+6,e)-inc(m,e)
    return (comb(m,3)+e*(3*m-9))//(3*m-8)

def jobs():
    for h in range(3):
        for m in range(6-3*h,12-3*h):
            for e in range(2):
                if m==6 and h==0 and e:continue
                a,b=[(start(m,e),0),(inc(m,e),start(m,e)),(4,inc(m,e))][h]
                z=('abc'[h]+(str(m)+'_' if m%6 else '')+('' if m==6 and h==0 else str(e)))
                yield z,m+6*h,h,a,b
    yield 'd',18,3,0,4

def make(name,n,h,a,b):
    path=Path(f'certificates/six-{name}.txt')
    if '--discover' in sys.argv:
        subprocess.run(['build/discover',path,'3',str(n),*map(str,[6]*h+[0]*(3-h)+[a]+[b]*h+[0]*(3-h)),'42'],check=True)
    if not path.exists():
        raise FileNotFoundError(path)
if __name__=='__main__':
    for params in jobs():
        make(*params)
    subprocess.run([sys.executable,'code/words.py','--six'],check=True)
