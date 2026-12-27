"""Check the nonredundancy example by integer determinants and Cramer's rule."""
from fractions import Fraction as Q
from verify import determinant, psd, require, subsets

def design(rows):
    return [[x*x,y*y,z*z,x*y,x*z,y*z] for x,y,z in rows]

def solve(M,t):
    d=determinant(M)
    require(d!=0,'nonunique')
    return [Q(determinant([row[:j]+[y]+row[j+1:] for row,y in zip(M,t)]),d)
            for j in range(len(M))]

def run():
    A=[[0,0,3],[0,3,0],[1,-2,-2],[1,2,2],[2,-1,-2],[2,1,2]]
    N=[[-4,-2,-6],[-4,-3,-5],[-3,-6,-6],[3,0,0],[0,3,0],[0,0,3]]
    w=[1,2,3,4,5,6]
    require(all(sum(x*y for x,y in zip(i,j))==0 for i in zip(*A) for j in zip(*N)),'kernel')
    require(all(determinant([B[i] for i in T]) for T in subsets(6,3) for B in [A,N]),'minor')
    require(solve(design(A),[1]*6)==[Q(1,9)]*3+[0]*3,'sphere')
    a,b,c,d,e,f=solve(design(N),[i*(21-i) for i in w])
    require(a+b-d<0,'negative direction')
    print('design determinants',determinant(design(A)),determinant(design(N)))
    print('coefficients for 441 K',*[str(x) for x in (a,b,c,d,e,f)])
    print('value of 441 K at (1,-1,0)',a+b-d)
    valid=[]
    for T in subsets(6,3):
        Z=[[sum((21*int(i in T)-w[i])*A[i][p]*A[i][q] for i in range(6))
            for p in range(3)] for q in range(3)]
        if psd(Z):
            valid.append(T)
    require(valid,'no selection')
    print('passing triples (zero-based)',valid)

if __name__=='__main__':
    run()
