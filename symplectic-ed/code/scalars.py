"""Recompute every accepted bound and export the exact six integers in Ball.Scale."""
from pathlib import Path
from time import perf_counter
from fractions import Fraction
import sys, resource, hashlib, platform
import numpy as np
import flint
from verify import check, exact

def extract(path, output):
    st=perf_counter()
    a=np.load(path)
    u=exact(a["U"])
    print(sys.version.split()[0], platform.platform(), "numpy",np.__version__,"python-flint",flint.__version__)
    print(path.name, hashlib.sha256(path.read_bytes()).hexdigest(), len(a["roots"]),"candidates")
    maxima=[0]*7
    with open(output,"w") as f:
        for i,(x,ex) in enumerate(zip(a["roots"],a.get("radius_exponents",[None]*len(a["roots"])),strict=True)):
            v=[]
            r=check(8,u,x,ex,v)
            t=(Fraction(float(x[0].real))+2**16)*2**80
            if t.denominator!=1 or not 0<t<2**97 or r.denominator>2**80:
                raise ArithmeticError("out of range")
            entry=[int(t),*v[0]]
            maxima=[max(j,k.bit_length()) for j,k in zip(maxima,entry)]
            print(*entry,file=f)
            if (i+1)%5000==0: print("accepted",i+1,flush=True)
    print("maximum bit lengths",maxima)
    print("rows",i+1,"seconds",perf_counter()-st,"maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=="__main__":
    extract(Path(sys.argv[1]),sys.argv[2])
