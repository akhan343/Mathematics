"""Independent arbitrary-precision replay of an orbit certificate, Python 3.10+."""
import json, sys
from pathlib import Path
from math import gcd

def require(x):
    if not x:
        raise ValueError('failed orbit certificate')

def check(r):
    d,k,D,E = (r[name] for name in ('d','k','D','E'))
    require(1 < d <= 512 and 0 < k <= 64 and D>0 and E>0)
    L=r['labels']
    def anchors(v):
        return [(r[v+'r'][x],r[v+'i'][x]) for x in L]
    a,b = map(anchors,'ab')
    A,B = ([r[v][x] for x in L] for v in 'AB')
    digits = [d,k,D,E]+sum((r[t] for t in ['labels','ar','ai','br','bi','unit','reIdx','imIdx','s']),[])
    require(all(type(x)==int for x in digits + sum(A+B,[])))
    require(all(type(x)==bool for x in r['im']))
    require(len(L)==d and min(L)>=0 and len(r['s'])==k)
    for i in range(d):
        u,v=a[i]
        require(a[-i]==(u,-v) and u*u+v*v==(D**2 if i else 0))
        u,v=b[i]
        require(u*u+v*v==D**2 and len(A[i])==len(B[i])==k)
        require(all(A[-i][l]==-x and abs(x)<=100*E for l,x in enumerate(A[i])))
        require(all(abs(x)<=100*E for x in B[i]))
        if i:
            f,g,w=(r[n][i] for n in ['reIdx','imIdx','unit'])
            require(0<=f<k and 0<=g<k and not r['im'][f] and r['im'][g])
            require(r['s'][f]==r['s'][g] and w*r['s'][f]%d in (i,d-i))
            require(gcd(w,d)==1 and all(L[j]==L[w*j%d] for j in range(d)))
    resid=err=0
    for i,s in enumerate(r['s']):
        im=r['im'][i]
        val=0
        J=[0]*k
        for x,X in [(a,A),(b,B)]:
            for j in range(d):
                y=(j+s)%d
                u,v=x[j]
                t,w=x[y]
                real,imag=u*t+v*w,v*t-u*w
                val+=imag if im else real
                for l in range(k):
                    J[l]+=2*(real if im else -imag)*(X[j][l]-X[y][l])
        J[i]-=D*D*E
        resid=max(resid,abs(val))
        err=max(err,*map(abs,J))
    require(resid*10**21<=D*D and err*10**4<=D*D*E)
    print(f'd={d} k={k} anchor_denominator_bits={D.bit_length()} residual_units_1e-27={(resid*10**27+D**2-1)//D**2} derivative_units_1e-12={(err*10**12+D**2*E-1)//(D**2*E)} integer checks passed')

if __name__=='__main__':
    for p in sys.argv[1:] or sorted(Path(__file__).parent.glob('*.json')):
        check(json.loads(Path(p).read_text()))
