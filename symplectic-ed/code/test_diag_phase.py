"""Exact arithmetic audit of a rank two leading line and the varying conic."""
import sympy as sy
import sys
import time
import resource

if not __debug__:
    raise ValueError("Please enable assertions")
start = time.perf_counter()
e, I, O = sy.I, sy.eye(2), sy.zeros(2)
j = sy.Matrix.vstack(sy.Matrix.hstack(sy.zeros(4),sy.eye(4)),sy.Matrix.hstack(-sy.eye(4),sy.zeros(4)))
K=sy.Matrix([[0,-1],[1,0]])
E=sy.Matrix([[1,0],[0,-1],[0,-e],[-e,0]])
V=E.conjugate()/2
s,t=sy.symbols('s t')
U=E+t*V*K
P=sy.diag(2,3,5,7)
Q=sy.diag(3,5,7,11)
a=(P-Q**2*P.inv())/2
b=(P+Q**2*P.inv())/2
D=sy.diag(a,b)
A=a*b
B=a*a+b*b
C=b*b-a*a
def clean(M):
    return M.applyfunc(lambda z:sy.cancel(z))
def eq(X,Y):
    assert clean(X-Y)==sy.zeros(*X.shape)
def bmat(*rows):
    return sy.Matrix.vstack(*(sy.Matrix.hstack(*row) for row in rows))
eq(C,Q**2)
eq(U.T*U,O)
eq(U.T*V,I)
eq(V.T*V,O)
F=U.T*A*U
T=U.T*B*U
H=U.T*A*V
h=sy.cancel(-2*sy.trace(F.inv()*T+F*T.inv()*H))
# Check the passage from the frame calculation to the binary forms.
blade = U*K*U.T
x,y = blade[0,1], blade[0,2]
def disc(M):
    a,b,c,d = M.diagonal()
    return (a-c)*(b-d)*x**2 + (a-b)*(c-d)*y**2
def mix(M,N):
    return disc(M+N)-disc(M)-disc(N)
assert sy.cancel(F.det()-disc(A)) == 0
assert sy.cancel(T.det()-disc(B)) == 0
assert sy.cancel(h+2*mix(A,B)/disc(A)+mix(B,A**2)/disc(B)) == 0
num,den=map(lambda z:sy.Poly(z,t,domain=sy.QQ),sy.fraction(h))
delta=sy.Poly(sy.expand(sy.trace(F.adjugate()*T)),t,domain=sy.QQ)
crit=num.diff()*den-num*den.diff()
assert den.degree()==8 and num.degree()==8
assert crit.degree()==13 and crit.eval(0)==0 and crit.diff().eval(0)!=0
assert sy.gcd(crit,crit.diff()*den*delta).degree()==0
print("Python",sys.version.split()[0],"SymPy",sy.__version__)
print("fixed rational datum a+b=(2,3,5,7), b-a=(9/2,25/3,49/5,121/7)")
print("mixed-determinant identity verified over the rational function field")
print("finite stationary roots",crit.degree(),"all simple and admissible, plus a simple infinity")
print("h''(0)",sy.cancel(h.diff(t,2).subs(t,0)))
eq(U.subs(t,0)*K*U.subs(t,0).T,sy.Matrix([[0,1,e,0],[-1,0,0,e],[-e,0,0,-1],[0,-e,1,0]]))
for point in [0,1]:
    N,F0,T0,H0=[clean(M.subs(t,point)) for M in [U,F,T,H]]
    n=Q.inv()*N
    v=Q.inv()*V
    M0=sy.Matrix.hstack(n,-A*n/2)
    M1=clean(e/2*M0.inv().T*bmat([O,I],[I,O]))
    L=bmat([M0,M1],[e*M0,-e*M1])
    r=lambda n:sy.Matrix.vstack(b*n,e*a*n)
    R=sy.Matrix.hstack(r(n),-j*r(n),-r(v),-j*r(v))
    JP=bmat([O,O,O,I],[O,O,I,O],[O,-I,O,O],[-I,O,O,O])
    LP=e*bmat([O,O,O,I],[O,O,I,O],[O,I,O,O],[I,O,O,O])
    RP=bmat([O,O,-I,O],[O,O,O,I],[-I,O,O,O],[O,I,O,O])
    eq(L.T*j*L,JP)
    eq(R.T*j*R,JP)
    eq(L.T*L,LP)
    eq(R.T*R,RP)
    M=clean(-JP*L.T*j*D*R)
    eq(M[:,0:2],sy.Matrix.vstack(O,-2*I,O,O))
    eq(M[6:8,:],sy.Matrix.hstack(O,O,O,I))
    m22,m23=e*F0.inv()*T0,2*F0.inv()*H0
    eq(M[2:6,2:6],bmat([m22,m23],[-F0/2,O]))
    S=clean(F0*T0.inv()*F0/(2*e))
    eq(S*m22,F0/2)
    x,y,z=sy.symbols('x y z')
    Z=sy.Matrix([[x,y],[y,z]])
    f=m22*Z+m23
    sols=sy.solve(list(f+f.T),[x,y,z],dict=True)
    assert len(sols)==1 and len(sols[0])==3
    Z=clean(Z.subs(sols[0]))
    Y=bmat([K/s,O,O,O],[O,Z,I,O],[O,S*Z-I,S,O],[O,O,O,s*K])
    eq(Y.T*JP*Y,JP)
    W=clean(L[:,0:2]*K*R[:,0:2].T)
    Mmid=bmat([Z,I],[S*Z-I,S])
    X=clean(L[:,2:6]*Mmid*R[:,2:6].T)
    tail=clean(L[:,6:8]*K*R[:,6:8].T)
    val=sy.cancel(sy.trace((X-D).T*(X-D))+2*sy.trace(W.T*tail)-sy.trace(D**2))
    assert sy.cancel(val-h.subs(t,point))==0
    # The angular g1 derivative along 72 physical frame generators.
    Uleft=clean(W*(X-D).T+X*W.T)
    Uright=clean((X-D).T*W+W.T*X)
    for R0 in [Uleft*j,j*Uright]:
        eq(R0+R0.T,sy.zeros(8))
    print("conic parameter",point,"all frame, Sylvester, value and derivative tests passed")
print("seconds",time.perf_counter()-start,"peak RSS (Darwin bytes, Linux KiB)",
      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
