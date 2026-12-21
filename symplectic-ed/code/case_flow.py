"""Evaluate the capacity calculation by pole contraction, without a word traversal.

Python integers modulo P^(e+1). No primality is used. Every denominator
is inverted by the extended Euclidean algorithm. The step test uses
an independent, literal sum over orders for small lists.
"""
from functools import lru_cache
from itertools import combinations
from math import prod, gcd
import platform
import resource
from time import perf_counter

import joint

P = 2**32 + 15
W = (1, 4, 16, 64)


class Run:
    def __init__(self, r):
        self.r = r
        self.dim = r*(8-r) - r*(r-1)//2
        self.e = 2*self.dim + 1
        self.m = P**(self.e+1)
        self.t = [P**i for i in range(self.e+2)]
        self.inv = {i: pow(i, -1, self.m) for i in range(-256,257) if i}
        self.cross = {i: -P*pow(1+P*i, -1, self.m) % self.m for i in range(-256,257)}
        self.factor = {i: -i*self.cross[i] % self.m for i in range(-128,129)}

    def records(self):
        for w, chain, ordinary, _ in joint.planes(4,self.r,W):
            if not any(p for _,p in chain):
                continue
            c = self.dim - len(chain) - len(ordinary)
            assert c >= 0
            coeff = self.inv[chain[0][0]] * self.t[c]
            for a in ordinary:
                coeff = coeff * (P+self.inv[a]) % self.m
            radical = tuple(sorted(set(w).difference(x for _,p in chain for x in p)))
            yield (w,tuple(h for h,_ in chain),tuple(tuple(p) for _,p in chain),
                   radical,coeff)

    @lru_cache(None)
    def cell(self, p, q):
        """Compute the two factors from private coordinates, including atoms."""
        m = self.m
        left = right = 1
        for i,x in enumerate(p):
            for j,y in enumerate(q):
                a,b = len(p)-1-i,len(q)-1-j
                if (a,b) < (i,j):
                    continue
                v = -1-P*(x+y)
                if (i,j)==(a,b):
                    mass,den,rate = 1,2,2*v
                else:
                    u = -1-P*(p[a]+q[b])
                    den = pow(v,-1,m) + pow(u,-1,m)
                    mass,rate = 1+den,v+u
                left = left*(mass-den) % m
                right = right*(mass+den*pow(rate,-1,m)) % m
        assert left == pow(-1,len(p)*len(q),m)
        assert right == prod(self.factor[x+y] for x in p for y in q) % m
        return left,right

    @lru_cache(None)
    def placements(self, p, blocks):
        sides = [self.cell(p,q) for q in blocks]
        return tuple(prod(a[int(i<j)] for i,a in enumerate(sides)) % self.m
                     for j in range(len(blocks)+1))

    @lru_cache(None)
    def radical(self, p, q):
        return prod(self.factor[x+y] for x in p for y in q) % self.m

    def pair(self, left, right, check=False):
        x,ls,a,u,c = left
        y,rs,b,v,d = right
        m = self.m
        common = self.radical(u,y)*self.radical(tuple(h for h in x if h not in u),v) % m
        if not common:
            return 0
        k = rs[::-1]
        order = b[::-1]
        n = len(k)
        h = common*c*d % m
        for j in range(1,n):
            h = h*self.inv[k[j-1]-k[j]] % m
        # S stores cumulative residues ending at right node <= j.
        # T stores the still-uncontracted last left block in position j.
        s = [1]*(n+1)
        t = [0]*(n+1)
        for i,l in enumerate(ls):
            gap = self.inv[l-ls[i-1]] if i else 0
            row = self.placements(a[i],order)
            t = [weight*((old+gap*prev) % m) % m
                 for weight,old,prev in zip(row,s,t)]
            s[0] = 0
            for j,q in enumerate(k):
                s[j+1] = (s[j]+(t[j]-t[j+1])*self.cross[l+q]) % m
        ans = s[n]*h % m
        if check:
            assert ans == self.literal(left,right,c*d*common % m)
        return ans

    def literal(self, left, right, prefactor):
        _,ls,a,_,_ = left
        _,rs,b,_,_ = right
        count = len(ls)+len(rs)
        value = 0
        for pos in combinations(range(count),len(ls)):
            rev = tuple(i for i in range(count) if i not in pos)[::-1]
            labels = [None]*count
            weight = prefactor
            for i,x in enumerate(pos):
                labels[x] = (0,ls[i])
                for j,y in enumerate(rev):
                    weight *= self.cell(a[i],b[j])[int(x>y)]
            for j,y in enumerate(rev):
                labels[y] = (1,rs[j])
            for (i,x),(j,y) in zip(labels,labels[1:]):
                if i==j:
                    weight *= self.inv[(y-x) if not i else (x-y)]
                else:
                    weight *= self.cross[x+y]*(1 if not i else -1)
            value += weight
        return value % self.m

    def run(self):
        rows = list(self.records())
        start = perf_counter()
        checks = set()
        value = 0
        for i,left in enumerate(rows):
            for j in range(i+1):
                right = rows[j]
                key = tuple(tuple(map(len,a[2])) for a in (left,right))
                check = key not in checks
                v = self.pair(left,right,check)
                if check and v:
                    checks.add(key)
                value += (1 if i==j else 2)*v
        n = len(rows)
        digit,rem = divmod(value % self.m,self.t[self.e])
        assert rem == 0
        if digit > P//2:
            digit -= P
        print("r",self.r,"exponent",self.e,"records",n,"pairs",n*(n+1)//2,
              "nonzero shapes checked",len(checks),"lower digits",rem,"signed digit",digit,
              "seconds",round(perf_counter()-start,3),flush=True)
        return digit


if __name__=="__main__":
    print("python",platform.python_version(),platform.system(),platform.machine(),
          "weights",W,"radix",P,"exact integers, no randomness")
    assert P > 2**32 and all(gcd(P,k)==1 for k in range(1,257))
    start = perf_counter()
    a,b = Run(3).run(),Run(4).run()
    degree = (23184+4*a-b) % P
    print("degree residue",degree,"odd dimension",(degree-2176)//2)
    assert (a,b,degree)==(1056,-3984,31392)
    print("elapsed",round(perf_counter()-start,3),
          "ru_maxrss",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print("Arithmetic cross-check only. No root search or completeness test.")
