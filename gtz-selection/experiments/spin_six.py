"""Reproduce the optimal weighted budget for six icosahedral lines.

No imports outside the standard library. All matrix entries and comparisons
are exact in Q(sqrt(5)). Test each vertex certificate by principal minors,
and enumerate every triple at the sharp obstruction.
"""
from fractions import Fraction as Q
import argparse
from itertools import combinations, permutations
from dataclasses import dataclass


@dataclass(frozen=True)
class Field:
    a: Q
    b: Q = Q(0)

    def __add__(self, x):
        y = elt(x)
        return Field(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        y = elt(x)
        return Field(self.a*y.a + 5*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, x):
        y = elt(x)
        z = self * Field(y.a, -y.b)
        d = y.a*y.a - 5*y.b*y.b
        return Field(z.a / d, z.b / d)

    def sign(self):
        def sg(x):
            return int(x > 0) - int(x < 0)
        if self.a*self.b >= 0:
            return sg(self.a + self.b)
        return sg(self.a)*sg(self.a*self.a - 5*self.b*self.b)


def elt(x):
    return x if isinstance(x, Field) else Field(Q(x))


s = Field(Q(0), Q(1))
a = Q(1, 2)
c = s/10
d = a-c
lam = a+c
f = lam/2
g = 3*s/5-1
b = d/2
t = 13*s/20 - Q(1,4)
u = s-2
zero = elt(0)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def minors(weights, sign):
    x, y, z = (a-elt(v) for v in weights)
    k = c*c
    return [x, y, z, x*y-k, x*z-k, y*z-k, x*y*z-k*(x+y+z)+2*sign*k*c]


def positive(weights):
    return all(m.sign() >= 0 for m in minors(weights, 1))


def lower():
    require((t-4*d-Q(1,10)).sign() < 0, "large-coordinate tail")
    h = Q(7,11)-s/110-d
    require(positive([h, Q(1,10), Q(1,10)]), "large-coordinate threshold")
    require((2*h+2*d-t).sign() > 0, "large-coordinate sum")
    r = u*lam/(u+1)
    e = u*lam/(u+2)
    k = u*lam/(u+3)
    require(r == b and r.sign() > 0 and (d-r).sign() > 0, "plane crossing")
    vertices = [
        (r,0,0,g,f),
        (e,e,0,Q(4,5)-s/5,Q(4,5)-s/5),
        (k,k,k,a-s/15,a-s/15),
        (d,0,0,d,f),
        (d,d,0,d,d),
        (d,d,d,d,d)
    ]
    for j, (x,y,z,H,K) in enumerate(vertices):
        require((x+y+z+H+2*K-t).sign() >= 0, ("sum", j))
        require(positive([H,x,z]), ("first comparison", j))
        require(positive([K,y,z]), ("second comparison", j))
    print("Passed all six interpolated budget vertices and the large-coordinate case.")


def upper(search=False):
    # Dot products of normalized rows. Overall scalar normalization is 2*(1+phi^2).
    p = (1+s)/2
    rows = [(p,1,0),(p,-1,0),(0,p,1),(0,p,-1),(1,0,p),(-1,0,p)]
    def dot(x,y):
        return sum(elt(m)*n for m,n in zip(x,y))
    gram = [[dot(x,y)/(2*(1+p*p)) for y in rows] for x in rows]
    for i in range(6):
        for j in range(6):
            v = gram[i][j]
            require(v == elt(a) if i == j else v*v == elt(Q(1,20)), "Gram")
            require(sum(gram[i][k]*gram[k][j] for k in range(6)) == v, "projection")
    def triangle(i, j, k):
        return gram[i][j].sign()*gram[i][k].sign()*gram[j][k].sign()

    for i,j in combinations(range(6),2):
        require(sum(triangle(i,j,k) for k in range(6) if k not in (i,j)) == 0,
                ("positive completions",i,j))
    negative = 0
    for x,y,z,i,j,k in permutations(range(6)):
        if triangle(x,y,z) > 0:
            continue
        negative += 1
        top = (i,j,k)
        u, = [t for t in top if triangle(y,z,t) < 0]
        require(triangle(x,z,u) > 0, ("second pair",x,y,z,u))
    require(negative == 360, ("bottom sign count",negative))
    print("Checked the sign cases in all 720 weight orderings.")
    if search:
        # Recover the obstruction from a tagged bottom triangle. For two
        # specified diagonal costs the singular third cost follows by a
        # Schur complement. No approximation or assumed row ordering enters.
        def capacity(x,y,tau):
            x,y = a-elt(x),a-elt(y)
            return a-c*c*(x+y-2*tau*c)/(x*y-c*c)
        r = capacity(0,0,-1)
        small = capacity(r,0,+1)
        large = capacity(0,0,+1)
        require(r == b and small == g and large == f, "derived weights")
        found = set()
        for x,y,z in permutations(range(6),3):
            if triangle(x,y,z) > 0:
                continue
            trial = [large for _ in range(6)]
            trial[x],trial[y],trial[z] = r,elt(0),elt(0)
            for i in range(6):
                if i not in (x,y,z) and triangle(y,z,i) < 0:
                    trial[i] = small
            require(sum(trial) == t, "trial sum")
            for i,j,k in combinations(range(6),3):
                test = minors([trial[i],trial[j],trial[k]], triangle(i,j,k))
                require(min(m.sign() for m in test) <= 0, "unexpected trial success")
            found.add(tuple(trial))
        require(tuple(map(elt,[g,0,f,0,f,b])) in found, "canonical trial")
        print("Distinct exact sharp allocations reconstructed", len(found))
    weights = [g,0,f,0,f,b]
    require(sum(weights) == t, "budget")
    singular = []
    for i,j,k in combinations(range(6), 3):
        sign = (gram[i][j]*gram[i][k]*gram[j][k]).sign()
        base = minors([0,0,0], sign)
        require(all(x.sign() > 0 for x in base), "unshifted rank")
        test = minors([weights[i],weights[j],weights[k]], sign)
        if min(m.sign() for m in test) >= 0:
            require(test[-1].sign() == 0, ("unexpected slack",i,j,k))
            singular.append((i,j,k))
    require(len(singular) == 5, singular)
    print("All 20 shifted triples checked. Singular PSD triples", singular)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true",
                        help="derive extremal weights for all marked negative triangles")
    args = parser.parse_args()
    lower()
    upper(args.search)
