"""Check the ternary proof from scratch. No generator or optimizer imports."""
from pathlib import Path
from verify import determinant, psd, require, subsets
from math import factorial
from functools import lru_cache
import json

def order(rank):
    # Lexicographic Lehmer decoding, independent of itertools.
    left=list(range(6))
    for k in (5,4,3,2,1,0):
        j,rank=divmod(rank,factorial(k))
        yield left.pop(j)

def run():
    path=Path(__file__).resolve().parents[1]/'certificates'/'ternary'/'flags.json'
    # Balanced ternary encodes one representative for each pair of opposite rows.
    rows=[tuple((q//d)%3-1 for d in (9,3,1)) for q in range(14,27)]
    triples=sorted(subsets(6,3))
    todo=set(subsets(13,6))
    dep=outside=inside=checks=0
    orders=[tuple(order(i)) for i in range(factorial(6))]
    require(len(set(orders))==720,'missing ordering')
    for support,h,codes in json.loads(path.read_text()):
        require(all(type(i) is int for i in support) and tuple(support) in todo,'unexpected support')
        todo.remove(tuple(support))
        A=[rows[i] for i in support]
        M=[[x*x,y*y,z*z,x*y,x*z,y*z] for x,y,z in A]
        if not determinant(M):
            require(h is None and not codes,'dependent design')
            dep+=1
            continue
        require(len(h)==7 and all(type(i) is int for i in h) and h[0]>0,'coefficients')
        level,a,b,c,d,e,f=h
        H=[[2*a,d,e],[d,2*b,f],[e,f,2*c]]
        def evaluate(v):
            return sum(x*y*H[i][j] for i,x in enumerate(v) for j,y in enumerate(v))
        require(all(evaluate(v)==2*level for v in A),'bad interpolant')
        if not psd(H) or not determinant(H):
            require(not codes,'unexpected chain data')
            outside+=1
            continue
        inside+=1
        require(len(codes)==720 and all('A'<=q<='T' for q in codes),'chain length or code')
        @lru_cache(None)
        def test(I,S):
            Z=[[sum((len(S)*int(i in I)-int(i in S))*v[j]*v[k] for i,v in enumerate(A))
                for k in range(3)] for j in range(3)]
            return psd(Z)
        for p,q in zip(orders,codes):
            choice=triples[ord(q)-65]
            for j in range(1,7):
                require(test(choice,tuple(sorted(p[:j]))),'prefix fails')
                checks+=1
    require(not todo,'missing support')
    require((dep,outside,inside,checks)==(414,1233,69,298080),'unexpected counts')
    print('all 1716 supports covered, dependent',dep,'without positive interpolant',outside,
          'positive',inside)
    print('verified',len(orders)*inside,'maximal chains and',checks,'prefix incidences')
def limitation():
    A=[[0,0,3],[0,3,0]]+[[1,y,z] for y in (-2,2) for z in (-2,2)]
    det=determinant([[x*x,y*y,z*z,x*y,x*z,y*z] for x,y,z in A])
    require(det!=0 and all(sum(x*x for x in a)==9 for a in A),'bad sphere')
    def choices(S):
        def good(I):
            return psd([[sum((len(S)*int(i in I)-int(i in S))*v[j]*v[k] for i,v in enumerate(A))
                         for k in range(3)] for j in range(3)])
        return set(I for I in subsets(6,3) if good(I))
    small=choices([0])
    big=choices([0,2,3,4,5])
    require(len(small)==10 and len(big)==6 and not small&big,'unexpected intersection')
    print('chain limitation, design determinant',det,'passing triples',len(small),len(big),
          'common triples',len(small&big))
if __name__=='__main__':
    run()
    limitation()
