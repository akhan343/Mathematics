"""Exact interval proof of the two-level ternary phase bound.

Integer units for angles are 1/H degrees. Values are scaled by P.
All elementary transcendental bounds ultimately use rational arithmetic.
Run with Python 3.10 or later, no external packages.
"""
from fractions import Fraction as Q
from math import factorial, comb

H = 16
P = 10**14
A = 180 * H
D = 120 * H
RIGHT = 90 * H
# (minimum odds, cost product in hundredths, transfer factor in
# hundredths, twice the angular perturbation bound in degrees)
SCHEDULE = [(80, 310, 360, 14), (286, 293, 303, 4),
            (720, 292, 297, 2), (6000, 291, 292, Q(1, 4))]


def check(claim):
    if not claim:
        raise ArithmeticError('failed exact comparison')


def atan_bounds(q):
    terms = [Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(15)]
    return sum(terms[:-1]), sum(terms)


def cosine_table():
    a,b = atan_bounds(5)
    c,d = atan_bounds(239)
    # Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    pi = Q(314159265358979323,10**17)
    check(pi <= 16*a-4*d and 16*b-4*c < pi+Q(1,10**17))
    check(Q(2**24,factorial(24))+Q(1,10**17) < Q(1,P))
    first = []
    for j in range(RIGHT+1):
        x = j*pi/A
        approx = sum((-x*x)**k/factorial(2*k) for k in range(12))
        first.append(int(P*approx))
    out = first + [-x for x in reversed(first[:-1])]
    check(all(x > y for x,y in zip(out,out[1:])))
    return out


C = cosine_table()
# Every represented cosine lies within 2 of its table entry, in units of P.


def cpoint(i):
    i %= 2*A
    return C[min(i, 2*A-i)]


def crange(l,h):
    check(l<=h)
    u,v = cpoint(l),cpoint(h)
    return (-P if (l-A+2*A-1)//(2*A) <= (h-A)//(2*A) else min(u,v)-2,
            P if (l+2*A-1)//(2*A) <= h//(2*A) else max(u,v)+2)


def cost_bound(t):
    if t<=RIGHT:
        c = cpoint(t)-2
        return (7*P+2*c, 5*P+4*c)
    return (6*P-2*(cpoint(2*(t+D))-2)-2*(cpoint(2*t)-2),
            3*P-2*(cpoint(2*t)+2))


LIMIT = [cost_bound(t) for t in range(D+1)]
check(all(a*d <= b*c for (a,b),(c,d) in zip(LIMIT,LIMIT[1:])))


def threshold(x,y,grow):
    # 1+y/x is the upper bound at a child.
    if x<=0:
        return -1
    lo,hi = -1,D+1
    while lo+1<hi:
        t = (lo+hi)//2
        a,b = LIMIT[t]
        if 100*(x+y)*a <= grow*x*b:
            lo=t
        else:
            hi=t
    return lo


def sum_range(a,b,c,s,t):
    terms = (a if s>0 else (-a[1],-a[0]),
             b if s*t>0 else (-b[1],-b[0]),
             c if t>0 else (-c[1],-c[0]))
    return (3*P+2*sum(u for u,_ in terms),3*P+2*sum(v for _,v in terms))


def separation(X,Y,r):
    # Doubled output lines use twice the angle between the two sums.
    if X[0]<=0 or Y[0]<=0:
        return 0
    low = 0 if r[0]<=0<=r[1] else min(r[0]**2,r[1]**2)
    high = max(r[0]**2,r[1]**2)
    # cos(distance) = abs(2*Re(sum1*conj(sum2))^2/(X*Y)-1)
    m = max(P-2*P*low//(X[1]*Y[1]),
            (2*P*high+X[0]*Y[0]-1)//(X[0]*Y[0])-P)
    lo,hi=0,RIGHT+1
    while lo+1<hi:
        j=(lo+hi)//2
        if C[j]-2>=m:
            lo=j
        else:
            hi=j
    return lo


def test(a0,a1,b0,b1,grow,loss):
    if a0>b1 or a0+2*b0>A:
        return 0
    # 0 <= a <= b <= 180-a-b
    a1=min(a1,b1,A-2*b0)
    b0=max(a0,b0)
    b1=min(b1,(A-a0+1)//2)
    if a0>a1 or b0>b1:
        return 0
    def trig(shift):
        return (crange(a0+shift,a1+shift),crange(b0+shift,b1+shift),
                crange(a0+b0-shift,a1+b1-shift))
    normal,plus,minus=trig(0),trig(D),trig(-D)
    def candidate(s,t):
        X = sum_range(*normal,s,t)
        y = max(sum_range(*plus,s,t)[1],sum_range(*minus,s,t)[1])
        return X,threshold(X[0],y,grow)
    X,t1 = candidate(1,1)
    if t1==D:
        return 1
    if t1<RIGHT:
        return -1
    Y,t2 = candidate(1,-1)
    t2=min(t1,t2)
    if t1+t2<A:
        return -1
    a,b,c=normal
    d12 = max(0,separation(X,Y,(P+2*a[0],P+2*a[1]))-loss)
    if d12+2*t1+t2>=2*A:
        return 2
    Z,t3 = candidate(-1,-1)
    t3=min(t2,t3)
    if t1+t3<A:
        return -1
    d13 = max(0,separation(X,Z,(P+2*b[0],P+2*b[1]))-loss)
    d23 = max(0,separation(Y,Z,(P-2*c[1],P-2*c[0]))-loss)
    if d12+d13+d23-max(d12,d13,d23)+t1+2*t3>=2*A:
        return 3
    return -1


def angular_check(grow,loss):
    counts = [0]*4
    stack=[(0,A//3,0,RIGHT)]
    while stack:
        a,b,c,d=stack.pop()
        label=test(a,b,c,d,grow,loss)
        if label>=0:
            counts[label]+=1
            continue
        if b-a>=d-c and b-a>1:
            e=(a+b)//2
            stack.extend([(a,e,c,d),(e,b,c,d)])
        elif d-c>1:
            e=(c+d)//2
            stack.extend([(a,b,c,e),(a,b,e,d)])
        else:
            raise ArithmeticError(f'unproved cell {(a,b,c,d)}')
    print(f'Boxes outside domain {counts[0]}, using one, two, three choices {counts[1:]}')


def transfer(h,g,L):
    # Clear denominators in phi_h(k) phi_{h/k^2}(L/k) - g.
    def numerator(k):
        d=h*(h-1+2*k)**2
        n=d+(k-1)*(h+k)*(h-1)**2
        q=h*k*(h-k*k+2*L*k)**2
        p=q+(L-k)*(h+L*k)*(h-k*k)**2
        return n*p-g*d*q

    for side in range(2):
        # Newton forward interpolation of the polynomial of degree <= 8
        # on either half of [1,L], then conversion to the Bernstein basis.
        vals=[numerator(1+(L-1)*(side+i)/2) for i in range(9)]
        co=[Q(0)]*9
        poly=[Q(1)]
        for i in range(9):
            for j,c in enumerate(poly):
                co[j]+=vals[0]*c
            poly=[(x-i*y)/(i+1) for x,y in zip([Q(0)]+poly,poly+[Q(0)])]
            vals=[y-x for x,y in zip(vals,vals[1:])]
        b=[sum(co[j]*comb(i,j)/comb(8,j) for j in range(i+1)) for i in range(9)]
        check(min(b)>0)
        for i in range(9):
            x=Q(i,8)
            check(numerator(1+(L-1)*(side+x)/2) ==
                  sum(comb(8,j)*(1-x)**(8-j)*x**j*b[j] for j in range(9)))
    print('Two sets of nine strictly positive Bernstein coefficients')


def verify():
    print(f'Grid 1/{H} degree')
    for h,grow,mult,Ldeg in SCHEDULE:
        loss=int(H*Ldeg)
        check(loss==H*Ldeg and loss%2==0)
        g,L=Q(grow,100),Q(mult,100)
        check(h>L*L and 2*(h-L*L)**2 > (h+L*L)**2)
        check(g*(h-1)**2 > (g-1)*(h+1)**2)
        check(Q(C[RIGHT-loss//2]-2,P)**2 >
              (2*g-1)*Q(4*h,(h+1)**2)**2)
        print(f'h >= {h}, product <= {g}, transfer {L}, distance loss {Ldeg} degrees')
        angular_check(grow,loss)
        transfer(h,g,L)
    K=Q(226,100)
    check(6*K*K<=31 and (K-1)*(1+K/31) >= (1+2*K/30)**2)
    hs=[6,31,80,286]+[12*Q(73,25)**k for k in range(4,8)]
    for n,i in enumerate([0,1,2,2,3,3],start=2):
        h,_,mult,_=SCHEDULE[i]
        check(hs[n]>=h and hs[n]>=hs[n-2]*Q(mult,100)**2)
    check(1+12*Q(73,25)**41 < 4*3**41)
    print('Transfer schedule and depth-41 threshold verified')


if __name__=='__main__':
    verify()
