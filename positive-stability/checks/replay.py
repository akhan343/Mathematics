from itertools import combinations, permutations, product
from collections import Counter
labels=range(4)
out=Counter()
for bits in product(range(2),repeat=4):
    W=set()
    for (i,j,k),b in zip(combinations(labels,3),bits):
        if b: j,k=k,j
        W.update([(i,j,k),(j,k,i),(k,i,j)])
    tuples=list(permutations(labels))
    neg={frozenset((i,j)) for i,j,k,l in tuples if (i,j,k) in W and (j,i,l) in W}
    star=any({(i,j,k),(i,k,l),(i,l,j)}<=W for i,j,k,l in tuples)
    same=any({(i,j,k),(i,j,l)}<=W and i<k and j<l and
        {frozenset((i,k)),frozenset((j,l))}<=neg for i,j,k,l in tuples)
    out[star,same]+=1
    assert star or same
print(out)
from fractions import Fraction as F
for left,right,s,B in [('0.025','0.07','0.14','0.0045'),('0.07','0.10','0.19','0.0115'),
                       ('0.1','0.28','0.32','0.037'),('0.28','0.5','0.44','8/75')]:
    left,right,s,B=map(F,[left,right,s,B])
    for a in [left,right]:
        R=2*a*s-B
        gap=R-a*a-3*(a-R)**2
        assert gap>=0
        print(s,a,gap)
assert 4*F('0.1582')+F('9.88')/27<=1
import re,itertools,sympy as s
text=open("lean/MF31/Examples.lean").read()
def read(key):
    src=text.split("def "+key+" :")[1].split("!![")[1].split("]")[0]
    return s.Matrix([[int(x) for x in r.split(",")] for r in src.split(";")])
def minors(A,k):
    return [A.extract(J,J).det(method="berkowitz") for J in itertools.combinations(range(A.rows),k)]
def hurwitz(A):
    c=(-A).charpoly().all_coeffs()
    T=s.Matrix(A.rows,A.rows,lambda i,j:c[1+2*j-i] if 0<=1+2*j-i<len(c) else 0)
    return c,[T[:k,:k].det(method="berkowitz") for k in range(1,A.rows+1)]
four,five,omit=map(read,["four","five","omitThird"])
assert five.extract([0,1,3,4],[0,1,3,4])==omit
for key in ["four","five","omitThird"]:
    A=read(key)
    assert A*A==read(key+"Sq")
    for T in (A,A*A):
        mins=[min(minors(T,k)) for k in range(1,T.rows+1)]
        print(key,mins)
        assert min(mins)>0
    assert min(hurwitz(A)[1])>0
    print("p, Delta",hurwitz(A))
for A in [s.diag(1,4,3,4000)*four,five[:3,:3]]:
    print("target",hurwitz(A))
    print("squared diagonal",(A*A).diagonal())
    x=s.Symbol("x")
    print("shifted",hurwitz(A+s.eye(A.rows))[1][-2])
for i in range(5):
    ids=[j for j in range(5) if j!=i]
    A=five.extract(ids,ids)
    assert min(hurwitz(A)[1])>0
    print(i, [min(minors(A*A,j)) for j in range(1,5)])
H=s.Matrix([[2,1,3],[-2,1,2],[0,1,3]])
for M,expected in [(H,[2,1,3,4,6,1,2]),(H*H,[2,1,11,38,56,3,4])]:
    values=sum((minors(M,k) for k in range(1,4)),[])
    assert values==expected
    print("Hessenberg illustration",values)
assert H[:2,:2]**2==s.Matrix([[2,3],[-6,-1]])
