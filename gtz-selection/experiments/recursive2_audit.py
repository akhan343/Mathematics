"""Independent arithmetic audit for phase-twisted ternary trees.

No imports from the principal checker. Here the cosine table comes from
cos(36 degrees) and cos(40 degrees), then eight angle halvings. Direct
rectangular enclosures of signed complex sums bound the Fourier costs.
The transfer check uses interval subdivision instead of interpolation.
"""
from fractions import Fraction as Rat
from math import isqrt

N = 64
S = 10**28
Q = 90*N
P = 2*Q
Z = 120*N


def ensure(b):
    if not b:
        raise ArithmeticError('interval audit failed')


def root(t):
    l,r=t
    return isqrt(S*l), isqrt(S*r)+1


def half(t):
    return t[0]//2,(t[1]+1)//2


def mul(a,b):
    t=[x*y for x in a for y in b]
    return min(t)//S,-(-max(t)//S)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def neg(a):
    return -a[1],-a[0]


def complement(c):
    return root(add((S,S),neg(mul(c,c))))


def generate():
    # cos(40 degrees) lies between .75 and .8 since cos(3x)=-1/2
    # and the polynomial increases at cos(x)>1/2.
    f=lambda x: 8*x**3-6*x*S*S+S**3
    l=3*S//4
    r=4*S//5
    ensure(f(l)<0<f(r))
    while l+1<r:
        m=(l+r)//2
        if f(m)<=0:
            l=m
        else:
            r=m
    a=(l,r)
    b=half(half(add((S,S),root((5*S,5*S)))))
    c=add(mul(a,b),mul(complement(a),complement(b)))
    # cos(4 degrees) --> cos(1/64 degree)
    for _ in range(8):
        c=root(half(add((S,S),c)))
    s=complement(c)
    u,v=(S,S),(0,0)
    table=[]
    for _ in range(P+1):
        table.append(u)
        u,v=add(mul(u,c),neg(mul(v,s))),add(mul(u,s),mul(v,c))
    ensure(all(table[i][0]>table[i+1][1] for i in range(P)))
    ensure(table[Q][0]<=0<=table[Q][1] and table[P][0]<=-S<=table[P][1])
    return table


TAB = generate()


def cos(j):
    return TAB[abs((j+P)%(2*P)-P)]


def cos_span(a,b):
    lo,hi=cos(a),cos(b)
    if a//P==b//P:
        return min(lo[0],hi[0]),max(lo[1],hi[1])
    # Each queried interval is shorter than a half-circle.
    ensure(b-a<P)
    return ((min(lo[0],hi[0]),S) if b//P%2==0 else
            (-S,max(lo[1],hi[1])))


def signed_sum(a,b,shift,u,v):
    def part(k):
        ra=cos_span(a[0]+shift+k,a[1]+shift+k)
        rb=cos_span(b[0]-shift+k,b[1]-shift+k)
        origin=S if k==0 else 0
        return add((origin,origin),add(ra if u else neg(ra),rb if v else neg(rb)))
    return part(0),part(-Q)


def norm2(z):
    def square(a):
        low=0 if a[0]<=0<=a[1] else min(abs(x) for x in a)
        high=max(abs(x) for x in a)
        return low**2,high**2
    return add(square(z[0]),square(z[1]))


def distance(z,w,loss):
    # Unshifted projective axes have difference twice the argument
    # of z * conjugate(w), modulo 180 degrees.
    r=add(mul(z[0],w[0]),mul(z[1],w[1]))
    s=add(mul(z[1],w[0]),neg(mul(z[0],w[1])))
    # cos(distance)=|r^2-s^2|/(r^2+s^2)
    rr=norm2((r,(0,0)))
    ss=norm2((s,(0,0)))
    m=max(abs(rr[0]-ss[1]),abs(rr[1]-ss[0]))
    n=rr[0]+ss[0]
    lo,hi=0,Q
    if not n:
        return 0
    while lo+1<hi:
        k=(lo+hi)//2
        if cos(k)[0]*n>=m*S:
            lo=k
        else:
            hi=k
    return max(0,lo-loss)


def demand(t):
    # The largest ratio at width t occurs at one end of the
    # allowed angular range for the middle of the three arguments.
    # Evaluate the signed sums directly at that endpoint.
    k=max(0,2*t-P)
    def val(a):
        return norm2(signed_sum((k,k),(t,t),a,True,True))
    x=val(0)[0]
    return x+max(val(Z)[1],val(-Z)[1]),x


COST=[demand(t) for t in range(Z+1)]


def bin_width(x,y,budget):
    low,high=-1,Z+1
    while low+1<high:
        k=(low+high)//2
        a,b=COST[k]
        if x>0 and (x+y)*a*100<=x*b*budget:
            low=k
        else:
            high=k
    return low


def box(cell,loss,budget):
    l,h,m,n=cell
    if l>n or l+2*m>P:
        return True
    a=(l,h)
    ab=(l+m,h+n)
    axes=[]
    lim=Z
    for flags in ((True,True),(True,False),(False,False)):
        z=signed_sum(a,ab,0,*flags)
        y=max(norm2(signed_sum(a,ab,k,*flags))[1] for k in (Z,-Z))
        lim=min(lim,bin_width(norm2(z)[0],y,budget))
        if not axes:
            if lim==Z:
                return True
            if lim<Q:
                return False
            u=lim
        elif u+lim<P:
            return False
        elif len(axes)==1:
            v=distance(z,axes[0],loss)
            if 2*u+lim+v>=2*P:
                return True
        else:
            p,q,_=sorted([v,distance(z,axes[0],loss),distance(z,axes[1],loss)])
            return u+2*lim+p+q>=2*P
        axes.append(z)


def replay(h,g,L,loss):
    ensure(cos(Q-loss//2)[0]>0)
    ensure((cos(Q-loss//2)[0]*(h+1)**2)**2*100 > (4*h*S)**2*(2*g-100))
    ensure(2*(h-L*L)**2>(h+L*L)**2 and g*(h-1)**2 > (g-100)*(h+1)**2)
    count=0
    todo=[(0,60*N,0,Q)]
    while todo:
        cell=todo.pop()
        if box(cell,loss,g):
            count+=1
            continue
        a,b,c,d=cell
        x,y=(a+b)//2,(c+d)//2
        ensure(x>a or y>c)
        for u,v in ((a,x),(x,b)):
            for r,s in ((c,y),(y,d)):
                if u<v and r<s:
                    todo.append((u,v,r,s))
    # Uniform lower bounds on each factor in the product.
    steps=4096
    for j in range(steps):
        a=1+(L-1)*j/steps
        b=1+(L-1)*(j+1)/steps
        first=1+(a-1)*(1+a/h)/(1+2*b/(h-1))**2
        second=1+(L/b-1)*(1+L*a/h)/(1+2*L*b/(h-b*b))**2
        ensure(first*second*100>g)
    print(f'h >= {h}, verified {count} angular boxes and {steps} transfer intervals')


if __name__=='__main__':
    for args in [(80,310,Rat(18,5),14*N),(286,293,Rat(303,100),4*N),
                 (720,292,Rat(297,100),2*N),(6000,291,Rat(73,25),N//4)]:
        replay(*args)
