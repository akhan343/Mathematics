"""Reduced-constant adaptive packed solver. Main program in check_adaptive.py."""
from fractions import Fraction as F
from random import Random

from kernels import moments, walsh
from lean_variant import Slots, Prepared, quantize, power, inverse_steps, solve


class Ledger(Slots):
    """Shared operation counter. Snapshots split costs by stage."""
    def __init__(self):
        super().__init__()
        self.bits = self.max_bits = 0
        self.pending = self.previous()
        self.stages = {}

    @property
    def ops(self):
        return self.field+self.tests+self.bits

    @ops.setter
    def ops(self, v):
        # Meter-compatible field-only additions inside kernels.moments.
        self.field += v-self.ops

    @property
    def cmp(self):
        return self.tests

    @cmp.setter
    def cmp(self, v):
        self.tests = v

    def record(self, v):
        # Diagnostic observation on integer moment registers only.
        self.max_bits = max(self.max_bits, int(v).bit_length())

    def previous(self):
        return self.field, self.tests, self.bits

    def finish(self, name):
        delta = [a-b for a,b in zip(self.previous(), self.pending)]
        self.pending = self.previous()
        self.stages[name] = [u+v for u,v in zip(self.stages.get(name,[0]*3), delta)]

    def report(self):
        assert self.previous() == tuple(map(sum,zip(*self.stages.values())))
        return dict(**self.result(), bits=self.bits, phases=self.stages,
                    max_moment_bits=self.max_bits)


def sp(m, coo, x, transpose=False):
    z = [0]*len(x)
    for i,j,a in coo:
        if transpose:
            i,j = j,i
        z[i] += a*x[j]
        m.field += 2
    return z


def peak(m, x):
    v = 0
    for a in x:
        v = max(max(a,-a),v)
        m.field += 1
        m.tests += 2
    return v


def norm2(m, x):
    m.field += 2*len(x)
    return sum(a*a for a in x)


def rounded_input(m, A, shift):
    inv = power(m,F(1,2),shift)
    B,C = [],[]
    for i,j,x in A:
        t = quantize(m,0,shift,x)
        m.tests += 1
        if t != 0:
            B.append((i,j,t))
            C.append((i,j,t*inv))
            m.field += 1
    return B,C


def sample(m, d, n, k, rng, count):
    signs = [1 if rng.getrandbits(1) else -1 for _ in range(d)]
    # Include each padded row with probability 1/2.
    pick = [i for i in range(d) if rng.getrandbits(1)]
    probes = [[1 if rng.getrandbits(1) else -1 for _ in range(n)] for _ in range(count)]
    m.bits += 2*d+n*count
    # One allocation test per sketch row, then the count cap.
    m.tests += d+1
    return signs[:n], pick, probes, len(pick) <= k+1


def core(m, h, ell, shift, pair):
    tau = F(1,power(m,2,2*shift)*h)
    m.field += 2
    u = 1
    for _ in range(2*ell):
        u *= tau
        m.field += 1
    v = u*tau
    r = len(pair[0])
    m.field += 1+5*r*r
    return [[h*(int(i == j)+u*pair[0][i][j]+v*pair[1][i][j])
             for j in range(r)] for i in range(r)]


class Implicit:
    def __init__(self, m, A, C, signs, pick, d, ell, h, D, U, bits):
        self.m, self.n, self.d = m, len(signs), d
        self.A, self.C = A, C
        self.ell, self.signs, self.pick = ell, signs, pick
        self.hinv = F(1,h)
        m.field += 1
        self.w = Prepared(m,D,U,bits,4)
        self.shift = 0
        self.observer = None

    def g(self, x):
        z = sp(self.m,self.A,sp(self.m,self.A,x),True)
        self.m.field += 2*self.n
        return [a+self.shift*b for a,b in zip(z,x)]

    def zpower(self, x):
        for _ in range(self.ell):
            z = sp(self.m,self.C,sp(self.m,self.C,x,True))
            x = [a*self.hinv for a in z]
            self.m.field += self.n
        return x

    def q(self, x):
        m = self.m
        top = peak(m,x)
        recip = F(1,top) if top else 0
        m.zero_peaks += (top == 0)
        m.tests += 1
        m.field += 1+self.n
        y = [a*recip for a in x]
        v = self.zpower(sp(m,self.C,y))
        t = walsh(m,[s*a for s,a in zip(self.signs,v)]+[0]*(self.d-self.n))
        w = self.w.act([t[j] for j in self.pick])
        u = [0]*self.d
        for j,a in zip(self.pick,w):
            u[j] = a
        z = [s*a for s,a in zip(self.signs,walsh(m,u))]
        correction = sp(m,self.C,self.zpower(z),True)
        m.field += 2*self.n+3*self.n
        ans = [top*(self.hinv*(a-b)) for a,b in zip(y,correction)]
        if self.observer is not None:
            self.observer(x,ans)
        return ans


def adaptive(n, raw, b, k, kappa, eps, seed, callback, *, depth=6, cap=8,
             count=1, steps=2, ell=1, p=12, U=16, bits=64, action_bits=32):
    """Sparse-coordinate input. No singular values enter the computation."""
    rng = Random(seed)
    m = Ledger()
    d = 1
    while d < n:
        d *= 2
    assert d <= 16 and 0 < k < n and len(b) == n
    amax, bmax = peak(m,[x for _,_,x in raw]), peak(m,b)
    aa, bb = F(1,amax), F(1,bmax)
    A = [(i,j,x*aa) for i,j,x in raw]
    c = [y*bb for y in b]
    tolerance = eps*eps*norm2(m,c)
    lo, hi = F(1,128*kappa*kappa), F(4)
    s = F(n*n)
    m.field += 2+len(raw)+n+2+3+1
    m.finish("initial")
    records = []
    trial_start = m.ops
    output = None
    status = "trial_limit"
    for j in range(cap):
        h = 64*kappa*kappa*s
        m.field += 3
        signs,pick,probes,ok = sample(m,d,n,k,rng,count)
        record = dict(j=j,s=str(s),h=str(h),signs=signs,selected=pick,probes=probes)
        records.append(record)
        m.finish("sample_shift")
        if not ok:
            status = record["status"] = "row_cap"
            record["slots"] = m.ops-trial_start
            break
        B,C = rounded_input(m,A,j+2)
        m.finish("input_round")
        # Integer exponents from dimensions and parameters, no data-dependent digit access.
        width = n.bit_length()+2*(2*ell+1)*(n.bit_length()+j+2)
        pair = moments(m,n,d,B,signs,pick,ell,width)
        m.finish("moments")
        K = core(m,h,ell,j+2,pair)
        m.finish("core")
        for D in inverse_steps(m,K,p,U,bits):
            pass
        m.finish("newton")
        op = Implicit(m,A,C,signs,pick,d,ell,h,D,U,action_bits)
        m.finish("prepare")
        # An independent observer verifies computed quantities and never selects the next trial.
        observer = callback(n,A,c,C,signs,pick,h,ell,K,D,s,U,action_bits,record)
        op.observer = observer.action
        op.shift = s
        passed = False
        for probe in probes:
            y = probe
            for _ in range(steps):
                y = [s*t for t in solve(op,lo,hi,depth,y)]
                m.field += n
            m.finish("shifted")
            den, num = norm2(m,y), norm2(m,sp(m,A,y))
            threshold = 4*s*den
            test = (den > 0) & (num <= threshold)
            m.field += 2
            m.tests += 2
            observer.certify(y,test)
            passed |= test
            m.finish("rayleigh")
        if passed:
            record["status"] = "advance"
            s *= F(1,4)
            m.field += 1
            m.finish("advance")
            record["slots"] = m.ops-trial_start
            trial_start = m.ops
            continue
        op.shift = 0
        z = solve(op,lo,hi,depth,sp(m,A,c,True))
        m.finish("physical")
        residual = [a-x for a,x in zip(sp(m,A,z),c)]
        m.field += n
        accepted = norm2(m,residual) <= tolerance
        m.tests += 1
        m.finish("residual")
        factor = bmax*aa
        candidate = [factor*a for a in z]
        m.field += 1+n
        m.finish("restore")
        observer.residual(candidate,accepted)
        if accepted:
            status = "accepted"
            output = candidate
        else:
            status = "residual_failure"
        record["status"] = status
        record["slots"] = m.ops-trial_start
        break
    return output, dict(status=status,trials=records,cost=m.report(),seed=seed,
                        n=n,nnz=len(raw),k=k,kappa=str(kappa),eps=str(eps),
                        depth=depth,cap=cap,probes=count,power_steps=steps,
                        ell=ell,p=p,U=U,bits=bits,action_bits=action_bits)
