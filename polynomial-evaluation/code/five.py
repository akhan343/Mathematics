"""Replay the finite Laurent and division arithmetic in the MF-25 five-product proof.
Source: OpenProblemsInNLA, matrix-functions-and-stability/MF-25/README.md.
Uses formal series truncated after t^9 and ordinary Fraction arithmetic.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

def require(b):
    if not b:
        raise ArithmeticError("arithmetic replay failed")

def mul(x,y):
    z=[Q(0)]*(len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y):
            z[i+j]+=u*v
    return z

def inverse_root(w):
    # Solve (1+t^2+t^3+w t^4) * U(t)^2 = 1 successively.
    B=[1,0,1,1,w]
    U=[Q(1)]
    for k in range(1,10):
        U.append(-mul(B,mul(U,U))[k]/2)
    require(mul(B,mul(U,U))[:10]==[1]+[0]*9)
    return U

def divide(f,b):
    r=f.copy()
    q=[Q(0)]*(1+len(f)-len(b))
    for k in reversed(range(len(q))):
        q[k]=r[k+len(b)-1]/b[-1]
        for i,a in enumerate(b):
            r[k+i]-=a*q[k]
    require(not any(r[len(b)-1:]))
    return q,r[:len(b)-1]

def replay():
    # w occurs with weight 4 so at weight 9 the degree in w is at most 2.
    a,b,c=[inverse_root(Q(i))[9] for i in range(3)]
    require(c-2*b+a==0 and (a,b-a)==(Q(25,32),-Q(15,8)))
    w=-a/(b-a)
    U=inverse_root(w)
    require(w==Q(5,12) and U[9]==0)
    B=[w,1,1,0,1]
    p=[Q(0)]*20+[Q(1)]
    q=[Q(0)]+U[:8][::-1]
    den=divide(q,B)[1][3]
    j=divide(p,B)[1][3]/den
    require(den==Q(15,4) and j==-Q(2707,1620))
    T,R=divide([u-j*v for u,v in zip(p,q+[0]*12)],B)
    require(R[3]==0)
    L=[u-v for u,v in zip(mul(q,q),T)]
    require(L[7]==0 and not any(L[9:]))
    def z(i): return [L[i]-L[8]*q[i],q[i]]
    F=[a-b for a,b in zip(mul([0,2],z(3)),mul(z(6),z(5)))]
    require(F==[-Q(17015,3072),Q(523,48),Q(5,4)])
    print("w =",w,"denominator =",den,"j =",j)
    print("Q0 coefficients:",*q)
    print("F coefficients:",*F)
    print("F(0)<0 and leading coefficient positive.")
    # Overestimate cancellation by all lower missing pivots.
    states={frozenset({0,1})}
    for _ in range(5):
        new=states.copy()
        for D in states:
            for i,j in combinations_with_replacement(D-{0},2):
                new.update(D|{v} for v in (range(i+j) if i+j in D else [i+j]))
        states=new
    higher=sorted({v for D in states for v in D if v>20})
    require(higher==[24,32])
    print("Possible degrees above 20 after five steps:",higher)

if __name__=="__main__":
    replay()
