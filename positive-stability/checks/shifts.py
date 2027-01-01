"""Independent integer verification of the failed shift property."""
from itertools import combinations
from sympy import Matrix, eye

def verify():
    A = Matrix([[10,3,0,1],[0,3,3,1],[-3,0,1,0],[-2,2,-3,1]])
    for B in (A,A*A):
        minors=[B.extract(J,J).det() for k in range(1,5) for J in combinations(range(4),k)]
        print(minors)
        assert min(minors)>0
    t=((A+eye(4))**2)[2:,2:].det()
    u=(A*A+A)[2:,2:].det()
    print("Last pair after shift and combination",t,u)
    assert (t,u)==(-2,-5)
if __name__=='__main__':
    verify()
