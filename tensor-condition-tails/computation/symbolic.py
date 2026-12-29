"""Exact Segre-chart differentiation, normalized Gram and collision expansion."""
import sympy as S
from itertools import product
from math import prod

def chart(dims):
    factors = [[1,*S.symbols(f'x{i}_1:{d}')] for i,d in enumerate(dims)]
    x = [z for v in factors for z in v[1:]]
    y = S.Matrix([prod(entries) for entries in product(*factors)])
    return y, x

def verify_chart(dims):
    t = S.symbols('t')
    y,x = chart(dims)
    u = S.Matrix([int(j==1) for d in dims for j in range(1,d)])
    d = y.jacobian(x)
    F = y.subs(dict(zip(x,t*u)),simultaneous=True)
    L = d.subs(dict(zip(x,t*u)),simultaneous=True)
    origin = {z:0 for z in x}
    cross = (d*u).jacobian(x).subs(origin)
    dL = (L-L.subs(t,-t))/2
    residual = (F-F.subs(t,-t))/2-t*(L+L.subs(t,-t))*u/2
    C = F.applyfunc(lambda p:p.coeff(t,3))
    if not (dL.diff(t).subs(t,0)==cross and
            residual.subs(t,0).is_zero_matrix and
            residual.diff(t).subs(t,0).is_zero_matrix and
            residual.diff(t,2).subs(t,0).is_zero_matrix and
            residual.diff(t,3).subs(t,0)==-12*C):
        raise ValueError('incorrect jet')
    # The limiting full-jet minor has integer determinant via exact rational LU.
    special=F.subs(t,0).row_join(L.subs(t,0)).row_join(cross).row_join(C)
    rows=special.T.rref()[1]
    if len(rows)!=special.cols:
        raise ValueError('rank loss')
    print('format',dims,'shape',special.shape,'pivot rows',rows,
          'exact determinant',special[list(rows),:].det(method="bareiss"))
    print('nonzero residuals',sorted({str(S.factor(z)) for z in residual if z!=0}))

def gram():
    # Rank three in 3x3x3, with an orthogonal extra tangent at e2 tensor power 3.
    t=S.symbols('t',positive=True)
    c=(1-t*t)/(1+t*t)
    s=2*t/(1+t*t)
    # The inner-product matrix between orthonormal tangent frames. Direct
    # tensor factors use order (u,w,e2) with u=(1,t,0)/sqrt(1+t^2),
    # w=(-t,1,0)/sqrt(1+t^2). Each frame is the radial vector and six
    # changes of one factor. e2 tensor power 3 contributes a separate I7.
    one=S.Matrix([[c,s,0],[-s,c,0],[0,0,1]])
    basis=[(0,0,0)]+[tuple(j if i==h else 0 for i in range(3))
                      for j in (1,2) for h in range(3)]
    X=S.Matrix([[prod(one[i,j] for i,j in zip(x,y)) for y in basis] for x in basis])
    B=S.Matrix([[c**3,S.sqrt(3)*s*c**2],[-S.sqrt(3)*s*c**2,c-3*s**2*c]])
    P=S.diag(S.eye(1),S.Matrix([[1/S.sqrt(3),1/S.sqrt(2),1/S.sqrt(6)],
        [1/S.sqrt(3),-1/S.sqrt(2),1/S.sqrt(6)],[1/S.sqrt(3),0,-2/S.sqrt(6)]]),S.eye(3))
    if S.simplify(P.T*P-S.eye(7))!=S.zeros(7): raise ValueError('basis')
    block=S.diag(B,c,c,c**2,c**2,c**2)
    if (P.T*X*P-block).applyfunc(S.factor)!=S.zeros(7): raise ValueError('cross Gram')
    H=S.eye(2)-B.T*B
    tH=S.factor(H.trace())
    dH=S.factor(H.det())
    det=S.factor((1-c**2)**2*(1-c**4)**3*dH)
    if S.factor(tH-16*t**2*(1-2*t**2+10*t**4-2*t**6+t**8)/(1+t**2)**6)!=0: raise ValueError('trace')
    if S.factor(dH-256*t**8/(1+t*t)**8)!=0: raise ValueError('det H')
    if S.factor(det-2**21*t**18*(1+t**4)**3/(1+t**2)**24)!=0: raise ValueError('det Gram')
    print('tr(H) =',tH)
    print('det(H) =',dH)
    print('det(T^T T) =',det)
    print('lim J^2/t^18 =',S.limit(det/t**18,t,0))
    print('lim sigma_min^2/t^6 =',S.limit(dH/(2*tH*t**6),t,0))

if __name__=='__main__':
    for ds in [(2,2,2),(3,3,3),(2,3,4,2),(2,2,2,2,2)]:
        verify_chart(ds)
    gram()
