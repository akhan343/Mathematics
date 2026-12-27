"""Single-component ternary recursion for arbitrarily phased realifications.

Each orientation D on the complex unit circle is the doubled axis angle.
The signs of D represent the two perpendicular real components. Each node
returns a new orientation and two costs (extension of a null input, lift of
a dual null input). Floating tests only. No certificate is inferred.
"""
import math
from cmath import exp
from itertools import product
from random import Random

OMEGA = exp(2j*math.pi/3)


def options(children):
    (a, da, ea), (b0, db, eb), (c0, dc, ec) = children
    for b, c in product((b0,-b0),(c0,-c0)):
        s = a + b + c
        den = abs(s)**2
        if den < 1e-16:
            continue
        x, y, z = c*b.conjugate(), a*c.conjugate(), b*a.conjugate()
        d = 2*((1-(OMEGA*x).real)*da+(1-(OMEGA*y).real)*db+
               (1-(OMEGA*z).real)*dc)/den
        e = 2*((1-(OMEGA.conjugate()*x).real)*ea+(1-(OMEGA.conjugate()*y).real)*eb+
               (1-(OMEGA.conjugate()*z).real)*ec)/den
        yield a*b*c*s.conjugate()/s, d, e


def costs(vals):
    states = [(exp(1j*t),1.,1.) for t in vals]
    for _ in range(round(math.log(len(vals),3))):
        if len(states)==3:
            return list(options(states))
        branches = [list(options(states[i:i+3])) for i in range(0,len(states),3)]
        if len(branches)==3:
            return [ans for case in product(*branches) for ans in options(case)]
        states = [min(branch,key=lambda t:max(t[1:])) for branch in branches]


def random_test(n, seed):
    rng = Random(seed)
    best = 0
    for i in range(n):
        vals = [rng.random()*math.pi for _ in range(9)]
        result = min(costs(vals),key=lambda t:max(t[1:]))
        score = max(result[1:])
        if score>best:
            best=score
            print(round(best,9),result,[round(v*180/math.pi,3) for v in vals],flush=True)


if __name__=='__main__':
    random_test(10000, 0)
