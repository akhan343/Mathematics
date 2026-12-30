# Review of the exact-arithmetic packing argument

A separate GPT-6 Codex agent reviewed `packed.tex` on 29 December 2026. I also wrote `quadratic.tex` and worked on the Lean Walsh embedding. My comments on those two components are self-checks. This review concerns the conventional mathematical argument. It does not establish priority, confer human peer review or extend the scope of the Lean statements.

| File at review | SHA-256 |
|---|---|
| `packed.tex` | `ae8b74253e9fdb0e0f76e00331cf6e226646b7193b188f9dd0dc0dfb9c9739bd` |
| `quadratic.tex` | `d84753baafcb8361071d8b90cc1d3742f446c299db9fb85f4d0d9b3eb2e7c68b` |
| `filtered.tex` | `dfc6d1484e2e3ca7839eee7ed30fbfc998e65ff323c545e3a255f422976b7a3b` |
| `chain.tex` | `5dcf6700bfbe554b9a36d489d2d3f4f3813b67e25c02104cb19ff63d593d8888` |

## Verdict and computational model

I find the general arithmetic bound in the reviewed version justified under the direct-access, infinite-precision Real-RAM interpretation. The [canonical KE-01 statement](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md) counts exact arithmetic operations and permits direct access. [Amsel et al., Problem 2.5](https://arxiv.org/pdf/2602.05394#page=12) distinguish direct access from matrix-vector queries. Their [discussion of stability and finite precision](https://arxiv.org/pdf/2602.05394#page=14) explicitly places the preceding questions in the infinite-precision Real-RAM model. The solver uses ordered real registers, exact field operations, comparisons, independent bits and ordinary control on indices. It counts the comparisons as well. The large packed integers remain in real registers. No integer array is addressed by a data-dependent digit of such an integer.

The decisive convention is unit cost for an exact product even when an operand represents an integer with $\Theta(rp)$ bits. Bounded word length, bit complexity, branch-free circuits and matvec-only access impose different restrictions. The proof gives no such bounds in those settings. The packing device evaluates polynomials at a large radix, as in [Kronecker substitution](https://web.maths.unsw.edu.au/~davidharvey/talks/kronecker-talk.pdf). Here the packing axis and the choice of which coordinates to decode are essential.

The main argument needs the baseline, trial scale and sign-test facts, the finite Walsh embedding, a filter inequality and a small positive definite inverse. It does not require the multi-level sampling recurrences, terminal masks or the extra structural hypotheses of the other variants.

## Failure modes checked

**Signed digits and ties.** When $|d_i|\le 2^w$ and $\beta=2^{w+2}$, after removing higher digits the entire lower tail divided by $\beta^i$ has absolute value below $2^w/(\beta-1)\le1/3$. This holds even for coefficients alternating between the endpoints. The shifted quotient plus one half lies strictly between successive integers. Descending powers of two find the smaller integer by comparisons and additions, including at both endpoint digits. The grid truncation search likewise uses inclusive comparisons for exactly representable inputs. No bit extraction, floor, remainder or nonuniform lookup is required.

**Avoiding dense initialization.** $B$ is an integer matrix supported within the original support and $\|B\|\le n2^{j+2}$. Each column of $\Omega_0$ has norm $\sqrt n$. For $z\le20L+1$ the base-two logarithm of the moment entry bound is at most $L+(4L+4)(20L+1)<100L^2$. Place $\beta^i$ at the selected Walsh coordinates, pad the rest with zeros, then apply the unnormalized transform and signs to this single vector. After the sparse pairs apply the adjoint transform once. Decoding $r$ digits in each of the resulting $r$ coordinates suffices. There is no $nr$ scan. The factor $(d\pi)^{-1}(2^{-2j-4}/h)^z$ is applied after decoding. In particular the packed sparse powers never multiply by the possibly nondyadic $1/h$.

**Nonlinear inverse applications.** Store one scalar per column of $D_0$, with digits indexed by output row. Multiply each packed column by its individual scalar entry of $y_0$ and sum. The output is linear in the packed columns, with no convolution between digits. The coefficient bound $r2^{4p}\le2^{5p}$ follows from $r\le4n$. The post-setup dense work is $O((r+1)p)$ per call. Decoding at every intermediate dimension would spoil the cost.

**Scale and absence of a gap.** Separately scaling $A,b$ gives $1\le\|A\|\le n$ and $1\le\|b\|\le\sqrt n$. Undoing both scalings in the given order preserves the relative residual. Every advance requires an exact certificate, whence $a\le16s$ at the next trial even on bad paths. On the original right tail $\|A'x\|\le(4\kappa+1/4)\sqrt{s}\|x\|<\sqrt h\|x\|$ for nonzero $x$. Nonsingularity of $A'$ is unnecessary. The dimension bound for the left high eigenspace of $Z$ follows by equality of the nonzero singular spectra. Eigenvalues exactly one belong to the low space.

**Sampling and cancellation.** The frame is fixed before the fresh signs and row draws. Each transformed coordinate of a unit frame column has the stated exponential tail by multiplying $\cosh(tu_i)\le\exp(t^2u_i^2/2)$. Union over at most $dk$ coordinates bounds the squared row leverages by $C'_1 kL/d$. When $\pi<1$ the normalized summand and summed variance norms are at most $1/(1000L)$. [Matrix Bernstein, Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=4) applied with both signs gives failure at most $2k\exp(-3000L/28)$ at deviation one half. The count expectation is at most $4C'_2kL^2$ and Markov suffices for the stated cap. All three losses fit $10^{-8}L^{-6}$ with fixed constants. For a unit $x$ the high-space lower bound and global sketch norm give $\|Z^\ell x\|^2\le1+4\cdot2^{2L}+4\|F^\top x\|^2$ even if the two components cancel under $F^\top$. Jensen gives $Z\preceq2(I+FF^\top)$.

**Ordering and conditioning.** The difference $hI+A'^\top A'-P$ is positive semidefinite and bounded by $2hI$ by congruence and taking squared operator norms. Since $P\succeq hI$, this bounds the shifted truncated form between $P$ and $3P$. The perturbation $\|A-A'\|\le\sqrt s/4$ gives factor two between the shifted true and truncated forms. Therefore $G/6\preceq P\preceq2(1+64\kappa^2)G$ for $G=H+sI$, or for $G=H$ when $a\ge s$. Only the reference inverse is used in these matrix order statements. The identity $K=h(I+F^\top F)+Y^\top Y$ makes every small inverse safe. A count of zero is legal with the small correction absent.

**Iterate growth.** The bounds $\|K^{-1}\|\le2^{2L}$ and $\|Y\|\le2^{42L^2}$ hold even on a failed sketch. For $\|v\|\le2^{700L}$, $\|Y^\top v\|\le2^{112L^2}$, below the clip threshold. The two truncations together give $\|D'y'-Dy\|\le2^{-9000L^2}$. Multiplication by $\|Y\|/h$ leaves slack for the absolute bound $2^{-1000L}$. On a bad path the clip keeps every subsequent search bounded. The true sparse $G$ remains unrounded.

The reference matrix $T$ is self-adjoint in the $P$ inner product. Euclidean norm conversion loses at most $\sqrt{1+n^2/h}\le2^{3L}$. The hyperbolic parameter is at least $1/(24\kappa)$, so the search reaches $2^{500L}$ by $\lceil24\kappa(500L+1)\rceil\le2^{4L}$. At the first crossing the overshoot factor is below four. The exact state obeys $\|r_i\|\le2^{508L}$ on the stated inputs. Subtracting the exact recursion leaves a forced second-kind recurrence. Its response is at most $m^2 2^{3L}$ times the maximum local forcing. Before the first putative error above one, every operand is below $2^{700L}$ and the forcing is at most $2\cdot2^{-1000L}$. The resulting error is below one, closing the induction without assuming linearity of the rounded map.

**Scale decisions and success.** The exact comparison power $V=s(H+sI)^{-1}$ is a contraction. Over $10L$ steps the perturbation is at most $10L\,2^{2L-490L}\le2^{-480L}$. On the overlap event the ideal output has norm at least $2^{-10L-1}$ and Rayleigh quotient for $V^{-1}$ at most $3+6n(2/3)^{20L}$. The certificate slack for the computed vector follows since $\|A\|/\sqrt s\le2^{2L}$. The signs are fresh given the sketch. On a good stopping trial the input $A^\top b$ obeys the prescribed norm bound and $a\ge s$, so the additive error in the final solve implies the physical residual bound. Summing first failures over reached trials does not require independence between histories. Even on errors, advancement requires the exact test and every trial has fixed work caps.

## Quadratic corollary

On every path $\|Z\|\le4^j/(64\kappa^2)$ and $\|F\|\le2^{20L^2+10L}$. Thus $p=10^4L^2$ bounds both spectral exponents of $K$ with slack. The rounded Newton–Schulz recurrence controls the possibly nonsymmetric residual $I-X_iK_1$. Its exact pre-rounding recurrence is the square. The additive upper error $2^{1-18p}$ multiplied by $2^{4p+4}$ is below the initial slack $2^{-2p-2}$. Final rounding gives the required entrywise error. Each dyadic matrix product packs one operand once and uses one call per column of the other. The product count covers all $r^2$ decoded entries. Only field operations and comparisons are needed even for irrational $\kappa$.

## Independent finite checks

The standard-library Python program below ran with outputs `6561 114 114` and `9`. It checks the signed decoder, the two packed Walsh moments, repeated products and a small rounded inverse iteration. Direct matrix products and small exponents serve as diagnostics. Python integer division is used to implement an independent rounding oracle. The mathematical algorithm uses bounded comparison searches. These checks give no asymptotic or probability guarantee.

```python
from itertools import product
from random import Random

def pack(x, beta):
    a=0
    for t in x[::-1]:
        a=beta*a+t
    return a

def decode(v,d,width):
    B=2**width
    bound=2**(width-2)
    x=[]
    for j in reversed(range(d)):
        # Compare twice the shifted quotient after clearing the denominator.
        w=B**j
        t=0
        for i in reversed(range(width)):
            a=t+2**i
            if (2*a-2*bound-1)*w<=2*v:
                t=a
        digit=t-bound
        assert abs(digit)<=bound
        x.append(digit)
        v-=digit*w
    assert v==0
    return x[::-1]

def mv(A,x):
    return [sum(a*b for a,b in zip(row,x)) for row in A]
def tr(A):
    return [list(row) for row in zip(*A)]
def mm(A,B):
    return tr([mv(A,x) for x in tr(B)])

def fw(x):
    if len(x)==1:
        return x
    h=len(x)//2
    a,b=fw(x[:h]),fw(x[h:])
    return [u+v for u,v in zip(a,b)]+[u-v for u,v in zip(a,b)]

count=0
for v in product(range(-4,5),repeat=4):
    assert tuple(decode(pack(v,16),4,4))==v
    count+=1

rng=Random(435771)
checked=products=0
for n in range(1,20):
    d=1
    while d<n:
        d*=2
    for r in (1,max(1,d//2),d):
        idx=rng.sample(range(d),r)
        signs=[rng.choice([-1,1]) for _ in range(n)]
        A=[[rng.randint(-31,31) if rng.random()<.4 else 0 for _ in range(n)]
           for _ in range(n)]
        for i in range(n):
            A[i][i]=rng.choice([-31,31])
        ell=5
        width=2+(2*ell+1)*2*((n*31).bit_length())+n.bit_length()
        beta=2**width
        def pull(x):
            return [s*a for s,a in zip(signs,fw(x))]
        def push(x):
            y=fw([s*a for s,a in zip(signs,x)]+[0]*(d-n))
            return [y[j] for j in idx]
        def unit(j):
            return [int(i==j) for i in range(d)]
        O=tr([pull(unit(j)) for j in idx])
        x=[0]*d
        for i,j in enumerate(idx):
            x[j]=beta**i
        x=pull(x)
        P=O
        for t in range(1,2*ell+2):
            x=mv(A,mv(tr(A),x))
            P=mm(A,mm(tr(A),P))
            if t>=2*ell:
                H=mm(tr(O),P)
                assert [decode(z,r,width) for z in push(x)]==H
                checked+=1
                width2=width+r.bit_length()+16
                packed_cols=[pack(c,2**width2) for c in tr(H)]
                y=[rng.randint(-32768,32767) for _ in range(r)]
                assert decode(sum(a*b for a,b in zip(packed_cols,y)),r,width2)==mv(H,y)
                products+=1
print(count,checked,products)
from fractions import Fraction as F
def nearest(x,p):
    q=x*2**p
    return F((2*q.numerator+q.denominator)//(2*q.denominator),2**p)
def matRound(A,p):
    return [[nearest(x,p) for x in row] for row in A]
def packed_mm(A,B,p):
    a=[[int(x*2**(20*p)) for x in row] for row in A]
    b=[[int(x*2**(40*p)) for x in row] for row in B]
    d=len(A)
    width=80*p
    packed=[pack(v,2**width) for v in tr(a)]
    C=tr([decode(sum(x*y for x,y in zip(packed,v)),d,width) for v in tr(b)])
    C=[[F(x,2**(60*p)) for x in row] for row in C]
    assert C==mm(A,B)
    return C
trials=0
for p in (5,9,16):
    c,s=F(3,5),F(4,5)
    U=[[c,s],[-s,c]]
    for a,b in ((F(1,2**p),2**p),(F(1,7),F(1,5)),(F(1,2**p),F(1,2**p))):
        K=mm(tr(U),mm([[a,0],[0,b]],U))
        D=mm(tr(U),mm([[1/a,0],[0,F(1)/b]],U))
        E=matRound(K,20*p)
        X=[[F(i==j,2**(p+1)) for j in range(2)] for i in range(2)]
        for _ in range(4*p+4):
            Y=packed_mm(X,packed_mm(E,X,p),p)
            X=matRound([[2*x-y for x,y in zip(u,v)] for u,v in zip(X,Y)],20*p)
        for u,v in zip(X,D):
            for x,y in zip(u,v):
                assert abs(x-y)<=F(1,2**(4*p))
                assert abs(nearest(x,p)-y)<=F(1,2**p)
        trials+=1
print(trials)
```
