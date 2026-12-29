"""Exact outward bounds for the real circulant search. Python integers only."""
import sys
from pathlib import Path
from fractions import Fraction

D,L,V=2**50,2**70,2**42


def require(test, tag):
    if not test:
        raise ArithmeticError(tag)


def check(file):
    data=[list(map(int,line.split())) for line in file.read_text().splitlines()]
    d,*codes=data[0]
    Z=data[1:]
    h=d//2
    require(file.stem==str(d) and d>=3 and d%2==1,'order')
    require(len(codes)==len(Z)==h and all(len(row)==h for row in Z),'shape')
    r=[0]*d
    for j,c in enumerate(codes,1):
        p,e=divmod(c,2)
        require(abs(p)<=D,'code')
        for side in (1,-1):
            z=(-1)**e*(D*D-p*p+side*2*D*p)
            r[side*j]=(-1 if z<0 else 1)*(abs(z)*L//(D*D+p*p))
            require(abs(r[side*j])<=2*L,'coordinate')
    F,J=[],[]
    for s in range(1,h+1):
        jac=[0]*h
        value=0
        for i in range(d):
            j=(i+s)%d
            value+=r[i]*r[j]
            # Differentiate each factor in the product at its own signed index.
            for t,u in [(i,j),(j,i)]:
                if t:
                    jac[min(t,d-t)-1]+=(2 if t<=h else -2)*r[-t]*r[u]
        F.append(value)
        J.append(jac)
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y,strict=True))
    scale=V*L*L
    kn=max(sum(map(abs,row)) for row in Z)
    a=Fraction(max(abs(dot(row,F)) for row in Z)+4*d*L*kn,scale)
    columns=list(zip(*J,strict=True))
    err=max(sum(abs((scale if i==j else 0)-dot(row,col))
                for j,col in enumerate(columns)) for i,row in enumerate(Z))
    b=Fraction(err+32*h*L*kn,scale)
    K=Fraction(kn,V)
    require(b<Fraction(1,2),'linear defect')
    rho=Fraction(1)
    while b+32*d*K*rho>Fraction(1,2):
        rho/=2
    require(a+b*rho+16*d*K*rho*rho<rho,'self-map')
    require(b+32*d*K*rho<1,'contraction')
    return [d,a,b,K,rho,b+32*d*K*rho]


if __name__=='__main__':
    files=[Path(f) for f in sys.argv[1:]] or [
        Path(__file__).parent/'records'/f'{d}.txt' for d in range(3,202,2)]
    print('d,a,b,K,radius,lipschitz')
    for path in files:
        print(*check(path),sep=',',flush=True)

