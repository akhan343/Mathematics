"""Check core losses against independent dense determinants and differences."""
import numpy as np
from search import fg,plane
from similarity import allmin
from basins import terms
from deletions import deletion,loss

rng=np.random.default_rng(7321)
def check(fun,x):
    f,g=fun(x)[:2]
    direction=rng.normal(size=x.shape)
    direction/=np.linalg.norm(direction)
    h=1.e-6
    fd=(fun(x+h*direction)[0]-fun(x-h*direction)[0])/(2*h)
    pred=(g*direction).sum()
    error=abs(fd-pred)/max(1,abs(pred))
    print('direction',fd,pred,error)
    if not error<2.e-5:raise ArithmeticError('gradient discrepancy')
for n in (5,6,9):
    A=np.eye(n)+.34*rng.normal(size=(n,n))
    m=allmin(A).reshape(2,-1)[0]
    cost,G,minimum=fg(A,.3)
    np.testing.assert_allclose(minimum,min(1,m.min()),atol=1e-9)
    np.testing.assert_allclose(cost,.5*np.sum(np.minimum(m-.3,0)**2),atol=1e-8)
    print('n',n,'min',minimum)
    check(lambda M: fg(M,.3),A)
    order=np.array([i.bit_count()/n for i in range(1<<n)])
    for j in range(3):check(lambda M:terms(M,order,.15,j),A)
    if n<=6:check(lambda M:loss(M,deletion(n),.1,.0001,.2),A)
    x=np.r_[A.ravel(),rng.uniform(-2,2,n),-.5,.86]
    def fun(x):
        M,pull=plane(x,n)
        y,g,_=fg(M,.2)
        z,h,_=fg(M@M,.2)
        return y+z,pull(g+h@M.T+M.T@h)
    check(fun,x)
