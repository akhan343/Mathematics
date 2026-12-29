"""Small exact search within the complex-linear plus antilinear ansatz.

The search is not a proof. The shipped examples are checked separately.
"""

from itertools import product
from math import comb

from construct import real_matrix, zero, hermitian
from verify import minors, times
from collections import Counter


def four_energy(q):
    O = zero(2)
    U,V = [[0,1],[-1,0]], [[q,0],[0,q]]
    basis = list(hermitian(2)) + [
        real_matrix(2, O,O,U,V), real_matrix(2, O,O,[[-q,0],[0,-q]],U)]
    F = Counter()
    for _,_,p in minors(basis,4,3):
        F.update(times(p,p))
    return F


def search(bound):
    for q in range(1,bound+1):
        p = four_energy(q)
        # Extract cubic coefficients in P=x^2+y^2, Q=s^2+t^2 on z=0.
        a,b,c,d = [p[(0,)*(6-2*i)+(3,)*(2*i)] for i in range(4)]
        for eps in range(1,5):
            A,B,C,D = [v-comb(3,i)*eps for i,v in enumerate((a,b,c,d))]
            if A > 0 and 4*A*C-B*B >= 0 and D >= 0:
                print(f"q={q}, eps={eps}, 4AC-B^2={4*A*C-B*B}, D={D}")
                print("  candidate from z=0, requires full coefficient replay")
        dets = []
        for s in range(1,4):
            # Nonzero eigenvalues of S(w)-G by the two blocks in explicit.tex.
            eig = [-s]*(s-1) + ([-4]+[-(s+1)]*(2-s) if s < 3 else [])
            dets.append(s-q*q*eig[0]*eig[1])
        print(f"q={q}, six-dimensional plane determinants {dets}")


if __name__ == "__main__":
    search(4)
