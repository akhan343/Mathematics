"""Exact upper screens. All inequalities are necessary, never sufficient."""
from itertools import combinations_with_replacement
from functools import cache
import sys


def possible(m, R, improved=False, profile=False):
    @cache
    def rec(l, s, n):
        d = len(l)
        if max(l)*2**n < R or s+n*(2*d+n-4)+d <= R:
            return False
        if n == 0:
            return any(t >= R and t+1+sum(a>t for a in l) <= s+d for t in l)
        if rec(l,s,n-1):
            return True
        for x,y in combinations_with_replacement(sorted(l[1:],reverse=True), 2):
            a,b = y,x
            fa,fb = sum(0<i<a for i in l),sum(0<i<b for i in l)
            if s+fa+fb+(n-1)*(2*(d+1)+(n-1)-4)+d+1 <= R:
                continue
            if n == 1 and not improved:
                cap = s+fa+fb+d+1
                for r in range(R,cap):
                    if not (r in l or r==a+b or a+b in l and r<=a+b):
                        continue
                    if r+1+sum(i>r for i in l) > cap:
                        continue
                    if r+2+sum(i>r for i in set(l)|{a+j for j in l}) > s+fa+2*d:
                        continue
                    return True
                continue
            for z in ([a+b] if a+b not in l else sorted(set(range(1,a+b))-set(l),reverse=True)):
                if n==1 and max(z,max(l)) < R:
                    continue
                p = min(fa+fb,z-sum(i<z for i in l))
                if l == (0,1,2,4) and a==b==4 and z==8:
                    p=min(p,3)
                if improved:
                    # This supplementary search uses the subspace count
                    # from the proof of the dyadic loss.
                    for h,c in ((a,fa),(b,fb)):
                        shifted = sum(i>0 and h+i>z and h+i not in l for i in l)
                        p=min(p,c+d-2-shifted)
                    if l[-2]<z<l[-1] and 2*l[-3]<z and z-l[-2] not in l:
                        continue
                if p >= 0 and rec(tuple(sorted(l+(z,))),s+p,n-1):
                    return True
        return False
    result=rec((0,1),0,m)
    if profile:
        print(m,R,'refined' if improved else 'base',result,rec.cache_info().currsize,flush=True)
    rec.cache_clear()
    return result

if __name__=='__main__':
    if len(sys.argv)>1:
        possible(int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3,True)
    else:
        for m,U in [(4,12),(5,20),(6,32),(7,44),(8,58),(9,74)]:
            if possible(m,U+1,False,True):
                raise ArithmeticError("upper screen failed")
            possible(m,U,False,True)
        for m, U in [(8,57),(9,73),(10,92)]:
            print("additional upper test",m, U,flush=True)
            if possible(m,U+1,True,True):
                raise ArithmeticError("additional screen failed")
            possible(m,U,True,True)
