"""High-precision SVD diagnostics only, independent of symbolic and interval software."""
from itertools import product
from mpmath import mp

def outer(vectors):
    return [mp.fprod(p) for p in product(*vectors)]

def frame(bases):
    # In each mode, the first vector is the unit factor. The remaining
    # vectors are its orthonormal complement. Replace one mode at a time.
    u=[b[0] for b in bases]
    cols=[outer(u)]
    for j,b in enumerate(bases):
        for e in b[1:]:
            cols.append(outer(u[:j]+[e]+u[j+1:]))
    return cols

def terracini(summands):
    return mp.matrix([col for base in summands for col in frame(base)]).T

def frame3(t):
    z=1/mp.sqrt(1+t*t)
    return [[z,z*t,0],[-z*t,z,0],[0,0,1]]

def trial(t):
    rest=[[0,0,1],[1,0,0],[0,1,0]]
    T=terracini([[frame3(t)]*3,[frame3(-t)]*3,[rest]*3])
    m=6
    vals=list(mp.svd_r(T,compute_uv=False))
    jac=mp.sqrt(mp.det(T.T*T))
    det_formula=2**21*t**18*(1+t**4)**3/(1+t*t)**24
    if abs(jac**2/det_formula-1)>mp.mpf('1e-50'): raise ValueError('Gram mismatch')
    if abs(mp.fprod(vals)/jac-1)>mp.mpf('1e-50'): raise ValueError('singular product mismatch')
    linear=[s/t for s in vals[-1-m:-1]]
    big=vals[:-1-m]
    if min(big)<mp.mpf('.9999') or max(big)>mp.mpf('1.415'): raise ValueError('large band')
    if min(linear)<1 or max(linear)>mp.sqrt(10): raise ValueError('linear band')
    if not 6<(vals[-1]/t**3)**2<11: raise ValueError('small band')
    return [vals[-1]/t**3,jac/t**9,jac/(vals[-1]*t**6),
            mp.exp(-(13+4*t**4)/2),*linear,*big]

if __name__=='__main__':
    mp.dps=160
    print('t','sigma_min/t^3','J/t^9','kappa*J/t^6','weight',
          *['linear%d/t'%i for i in range(1,7)],*['large%d'%i for i in range(1,15)],sep='\t')
    for k in (1,2,4,6,8,10,14,16):
        t=mp.mpf(10)**(-k)
        print('1e-%d'%k,*[mp.nstr(x,21) for x in trial(t)],sep='\t',flush=True)
