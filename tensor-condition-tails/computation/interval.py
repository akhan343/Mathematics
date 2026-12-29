"""Rational interval replay for the 3 x 3 x 3 example, no floating arithmetic."""
from fractions import Fraction as Q
from math import isqrt

class I:
    def __init__(self,a,b=None):
        self.lo=Q(a)
        self.hi=Q(a if b is None else b)
        if self.lo>self.hi: raise ValueError("empty interval")
    def __add__(self,y):
        y=box(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,y):
        return self+(-box(y))
    def __rsub__(self,y):
        return box(y)+(-self)
    def __mul__(self,y):
        y=box(y)
        p=[x*z for x in [self.lo,self.hi] for z in [y.lo,y.hi]]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=box(y)
        if y.lo<=0<=y.hi: raise ZeroDivisionError()
        return self*I(1/y.hi,1/y.lo)
    def __rtruediv__(self,y):
        return box(y)/self
    def __pow__(self,n):
        if type(n)!=int or n<0: raise ValueError("invalid exponent")
        ans=I(1)
        for _ in range(n): ans*=self
        return ans
    def sqrt(self):
        if self.lo<0: raise ValueError("negative lower endpoint")
        scale=2**96
        floor=lambda x:isqrt(x.numerator*scale**2//x.denominator)
        return I(Q(floor(self.lo),scale),Q(floor(self.hi)+1,scale))

def box(x):
    return x if isinstance(x,I) else I(x)

def bound(name,z,lo,hi):
    if not (lo<=z.lo and z.hi<=hi): raise ValueError((name,z.lo,z.hi))
    print(f'{name} in [{lo}, {hi}]')

def main():
    # Inputs are normalized polynomial expressions checked in symbolic.py.
    # Dividing out powers before evaluation makes the extension through t=0
    # harmless. Use rationalized differences to avoid catastrophic cancellation.
    t=I(0,Q(1,8))
    h=t*t
    a=16*(1-2*h+10*h**2-2*h**3+h**4)/(1+h)**6
    b=256/(1+h)**8
    bound("tr(H)/t^2",a,14,17)
    bound("det(H)/t^8",b,225,256)
    u=(a+(a*a-4*h*h*b).sqrt())/2
    v=b/u
    bound("lambda_max(H)/t^2",u,13,17)
    bound("lambda_min(H)/t^6",v,13,20)
    # Gram eigenvalues 1 - s_j of the small branches, with
    # s_j singular values of the cross Gram.
    cubic=v/(1+(1-v*h**3).sqrt())
    bound("sigma_min(T)^2/t^6",cubic,6,11)
    large=u/(1+(1-u*h).sqrt())
    bound("six linear singular values squared / t^2 (1 from H)",large,1,10)
    bound("six linear singular values squared / t^2 (2 from c)",2/(1+h),1,10)
    bound("six linear singular values squared / t^2 (3 from c^2)",4/(1+h)**2,1,10)
    if (cubic*h**2).hi>=1 or h.hi*10>=1: raise ValueError("overlapping bands")
    bound("Gram determinant/t^18",2**21*(1+h*h)**3/(1+h)**24,1400000,2200000)
    # For summands t^-1 F(t), -t^-1 F(-t), e2^3,
    # the sum has squared norm 13+4t^4. e^-x >= (1-x/16)^16
    # on 0 <= x <= 16, by raising 1-z <= e^-z to the 16th power.
    x=(13+4*h*h)/2
    if x.hi>=16: raise ValueError("exponential estimate")
    bound("lower surrogate for Gaussian weight", (1-x/16)**16, Q(1,5000),1)
    print("All bounds hold for 0 < t <= 1/8.")
if __name__=='__main__':
    main()
