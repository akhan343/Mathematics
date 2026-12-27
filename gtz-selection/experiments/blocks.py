"""Look for a sufficient strict amplification criterion for scalar-input blocks."""
from itertools import combinations
import numpy as np
from scipy.optimize import minimize

def model(m,q):
    small = np.array(list(combinations(range(m),q)))
    big = np.array(list(combinations(range(m),q+1)))
    eye = np.eye(q+1)
    def evaluate(x):
        A=x[:-2].reshape(m,-1)
        a,B=A[:,0],A[:,1:]
        basis=B[small]
        c=np.linalg.solve(basis,-a[small,None])[:,:,0]
        c=np.column_stack([np.ones(len(c)),c])
        out=c@A.T
        single=(out*out).sum(1)
        correction=np.linalg.solve(basis.transpose(0,2,1),(out@B)[:,:,None])[:,:,0]
        out[np.arange(len(small))[:,None],small]-=correction
        grad1=2*out[:,:,None]*c[:,None,:]
        square=A[big]
        g=np.linalg.solve(square.transpose(0,2,1),eye[0])
        double=(g*g).sum(1)
        d=np.linalg.solve(square,g[:,:,None])[:,:,0]
        grad2=np.zeros((len(big),m,q+1))
        grad2[np.arange(len(big))[:,None],big]=-2*g[:,:,None]*d[:,None,:]
        val=np.r_[np.log(single)-x[-2],np.log(double)-x[-1]]
        jac=np.zeros((len(val),len(x)))
        jac[:len(small),:-2]=grad1.reshape(len(small),-1)/single[:,None]
        jac[len(small):,:-2]=grad2.reshape(len(big),-1)/double[:,None]
        jac[:len(small),-2]=-1
        jac[len(small):,-1]=-1
        return val,jac
    def score(A):
        a=A[:,0]
        B=A[:,1:]
        c=np.linalg.solve(B[small],-a[small,None])[:,:,0]
        H=np.column_stack([np.ones(len(c)),c])@A.T
        g=np.linalg.solve(A[big].transpose(0,2,1),eye[0])
        return np.min(np.sum(H**2,axis=1))*np.min(np.sum(g**2,axis=1))/m
    return evaluate,score

def run(m,q,starts):
    evaluate,score=model(m,q)
    results=[]
    for seed in range(starts):
        rng=np.random.default_rng(seed)
        A=np.linalg.qr(rng.normal(size=(m,q+1)))[0]
        x=np.r_[A.ravel(),0.,0.]
        if seed == 0:
            v=rng.normal(size=x.shape)
            fd=(evaluate(x+1.e-7*v)[0]-evaluate(x-1.e-7*v)[0])/(2.e-7)
            np.testing.assert_allclose(fd,evaluate(x)[1]@v,rtol=3.e-5,atol=3.e-5)
        try:
            res=minimize(lambda x: -x[-2:].sum(),x,method='SLSQP',
                         jac=lambda x:np.r_[np.zeros(len(x)-2),-1.,-1.],
                         bounds=[(-3,3)]*len(x),
                         constraints=[dict(type='ineq',fun=lambda x:evaluate(x)[0],
                                           jac=lambda x:evaluate(x)[1])],
                         options=dict(maxiter=150,ftol=1.e-10))
            A=res.x[:-2].reshape(m,-1)
            val=score(A)
            results.append((val,seed,res.success))
            if val>1.000001:
                np.savez(f'block-{m}-{q}-{seed}.npz',A=A)
        except np.linalg.LinAlgError:
            continue
    print(f'm={m} q={q} starts={starts} finite={len(results)} success={sum(t[2] for t in results)} '
          f'max={max(results)[0]:.11g} seed={max(results)[1]} median={np.median([t[0] for t in results]):.8g}',
          flush=True)

if __name__=='__main__':
    for m,q in [(3,1),(4,1),(5,2),(6,2),(7,2),(7,3),(8,3),(9,4)]:
        run(m,q,20)
