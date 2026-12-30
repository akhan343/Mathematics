# Review of the positive definite, support and deterministic extensions

A separate GPT-6 Codex agent checked these arguments on 29 December 2026. The review covers the conventional claims in `positive.tex`, the last subsection of `chain.tex`, and `deterministic.tex`. It takes the base randomized chain theorem as an input and checks how those extensions use it. This is an informal mathematical audit. It does not establish priority, certify compiled execution costs, or supply a full Lean proof of KE-01.

| Reviewed text | SHA-256 |
|---|---|
| `positive.tex` | `31b3bf393a9e9e9061942121779eb6253201bddec1a619f659d123b2eb243ef5` |
| `chain.tex` from the line containing “Adapting to a dense part of the support” through EOF | `81428077e3e719807c1bf61d6a951ff647b8ff9707e1ac34feb9446110817d3c` |
| `deterministic.tex` | `0297c0989f1904e955e0eb8f80608dcc0a776a3d035037d480d52e9518e7df5f` |

**Conclusion.** The three extensions support the stated partial theorems in exact arithmetic. I found no violation of the uniform cost or residual claims within their respective hypotheses. The positive definite extension needs symmetry. The support parameter can be large, and the deterministic estimate retains the repeated dense core cost. None of these arguments resolves arbitrary nonsymmetric KE-01 for every admissible multiplication exponent.

## Positive definite case

Write $s=n^2/4^j$, $t=\sqrt{s}$, $\lambda_0=16\kappa^2 s$ and $h^2=r\lambda_0$. All the square roots needed by the algorithm are known from powers of two, $\kappa$ and the trial index. The branch $1\le\kappa<k$ bounds the doublings to find $r$ by $O(\log n)$. The other branch uses Holden's baseline. Since $r$ divides $R$ and both are powers of four, the schedule with endpoint $R/r$ ends at $R\lambda_0$. The original tail has squared spectral norm at most $\lambda_0\le h^2$. The masked tail has squared spectral norm at most $4\lambda_0\le4h^2$, as allowed in the adjacent-edge estimates. The size argument therefore remains valid. The descent at the endpoint continues to use the old $R$ for the mask and Frobenius estimate. At $r=R$ there are no interior edges. One must still transfer the terminal estimate back to $A^2+h^2I$ using the mask comparison. The terminal construction already supplies this transfer. No symmetry of the mask is required.

Let $M=A^2+h^2I$, $J=A+hI$, and $E=Q-M^{-1}$. For symmetric $A\succ0$, simultaneous diagonalization gives

$$
1\le \frac{(\lambda+h)^2}{\lambda^2+h^2}\le 2,\qquad
J^{-1}\preceq M^{-1}J\preceq 2J^{-1}.
$$

The actual $Q$ need not commute with $A$. Symmetrization makes the quadratic error exactly $x^\top EJx$. The relative bound gives $\|M^{1/2} E M^{1/2}\|\le\theta$. If $z=M^{-1/2}x$, the error is at most $\theta\|z\|\|Jz\|\le\theta(\|J\|/h)z^\top Jz$. Here $\|J\|/h\le 1+2^j$ and $\theta=2^{-200L}$ with $L\ge10+j$. Thus the stated bounds $J^{-1}/2\preceq Z\preceq4J^{-1}$ hold with slack. Replacing $Z$ by the unsymmetrized product would leave the self-adjoint polynomial proof unjustified.

For either $G=A+tI$ on any good trial, or $G=A$ when $\lambda_{\min}(A)\ge t$, we have $G\preceq J\preceq(1+h/t)G$. Inversion and the previous bounds give $G^{-1}/[2(1+h/t)]\preceq Z\preceq4G^{-1}$. This is exactly the interval needed by the fixed polynomial. The degree is $O(L\sqrt{\kappa}r^{1/4})$. Every evaluation uses two applications of the existing $Q$ and two products with $J$ per call to $Z$. Construction of the dense inverse occurs once per terminal descent level, outside these calls.

On a trial with $\lambda_{\min}(A)\le t$, a top eigenvalue of $P=tQ_t$ is at least $(1-\theta)/2\ge0.49$. Conditional on a fixed successful chain, the sign overlap event has probability at least $1/12$. For $y=P^{10L}z$ it gives $\|y\|^2\ge0.49^{20L}/2$. Eigenvalues of $P$ below $2/5$ contribute at most $n(2/5)^{20L-1}$ to $y^\top P^{-1}y$. The remaining contribution is at most $5\|y\|^2/2$. The excess ratio is bounded by $5[2(40/49)^{20}]^L<1/4$ for $L\ge10$. Thus $(1+\theta)y^\top P^{-1}y<3\|y\|^2$, which after subtracting the $tI$ term implies the stated test. On every path, even if the sketches fail, exact acceptance implies $\sigma_n^2\le4s$. This is what bounds the number of successive trials. The modified test uses the same failure and repetition budgets.

For a good stopping trial, $\|A\|/\lambda_{\min}(A)\le n/t=2^j$. For the solution error $e$, the energy estimate implies

$$
\|Ae\|\le\sqrt{\|A\|}\,\|e\|_A
\le \theta\sqrt{\|A\|}\,\|A^{-1/2}b\|
\le\theta 2^{j/2}\|b\|.
$$

The last multiplier is below $\varepsilon$ by the trial budget. Without the stopping certificate this conversion would introduce a condition dependence requiring separate control.

The repeated sparse work fits $N\kappa$ up to logarithms because $r\le4\kappa^2$. The repeated core term for $r<R$ has multiplier $\sqrt\kappa r^{-1/4-\delta}\le1$ on $k^2R^{1/2+\delta}$. The weighted mean estimate for the base chain with $\kappa$ replaced by one applies to this expression. For $r=R$, using $R\le4\sqrt{N/k}$ gives a constant times

$$
(N\kappa)^{1/8}\big(\kappa^{3/7}k^{15/7}\big)^{7/8}
= k^{15/8}N^{1/8}\kappa^{1/2}.
$$

The claimed exponent threshold follows from $\kappa^{3/7}k^{15/7}\le k^{\omega_0}$ exactly when $\kappa\le k^{(7\omega_0-15)/3}$. For $\omega_0\ge18/7$ this covers the full nonbaseline branch. In using the smaller threshold, choose the slack $\eta$ strictly between zero and $\omega_0-7/3$.

## Adaptive support mask

The definition of $a_k$ uses every induced subgraph after deleting vertices. For $kd\ge n$ all columns can be removed. When $kd^2\ge N$, fewer than $kd$ columns can have degree greater than $d$, and removal of those columns suffices.

During the search with $d\ge a_k$, let $e$ be the initial edge count of a pass. Every surviving vertex had original pass degree greater than $8d$, even if its degree subsequently dropped. There are at most $e/(4d)$ such vertices. The subgraph on them, excluding the unknown witness set, has at most $e/4$ edges. Hence the degree sum of the greedy set is at least $f-e/4$ for the current $f$ edges. An edge contributes at most twice, so the remaining count is at most $f/2+e/8\le5e/8$. Dropping the factor of two here would be unsafe. Because $(5/8)^4<1/2$, the specified pass limit leaves fewer than one edge. The first successful candidate can be **below** $a_k$. Correctness only needs an exhausted graph and the explicit bound on the number of passes. At most $O(\log n)$ attempts are needed. Each pass can use $O(N+n\log(2n))$ work, so the stated logarithmic budget covers unsuccessful attempts as well.

Each low-degree block is a full rectangular restriction of the input at that time. Since all previous deletions were vertex deletions, no arbitrary entry mask is being applied to a singular-vector approximation. After orientation, the support projection argument charges every row of squared norm above $2\sigma^2$ more than $1/2$ of a total mass at most $8dk$. All these rows fit even when there are ties. Each of at most $2p$ remaining error rectangles has norm bounded by $4\sqrt d\,\sigma$. Restricting them further to avoid all global marks preserves these bounds, and summing gives $8p\sqrt d\,\sigma$. The $p$ high-degree choices and $2p$ row selections mark at most $(1+2\cdot16)pkd$ vertices. For $R\ge64p^2d$ this is at most $kR$, and the squared residual norm is at most $R\sigma^2$.

The final retained input is the union of complete marked columns and the marked rows on their complementary columns. Its leading part has rank at most $2k$. The two error pieces have operator norm at most $\sigma$ each and summed squared Frobenius norm at most $kR\sigma^2$. This verifies the terminal hypotheses. Taking the smaller of the new and original ratios requires using the corresponding mask in each branch. The original ratio also ensures $R\le4n$, and the search gives $R=O(a_k\log^2(2n))$.

## Deterministic solver and explicit charges

The low-degree peeling proof uses average degree at most $2a$ at every round. When $d\ge4a$, at least half of the vertices have degree at most $d$. Removing qualifying columns before rows also removes every row initially qualifying. Current opposite vertex sets define the required rectangles. Each original edge is charged once and all original zeros remain zero. The first sufficient doubled threshold, capped at $n$, is at most $8a$.

A rectangle of oriented column degree $d$ has at most $2dk$ rows above squared norm $2\sigma^2$ by the same support projection argument. If $m_i$ is the largest discarded squared row norm, Cauchy–Schwarz on each support gives squared operator norm at most $dm_i$ for the omitted block. Transposition leaves this unchanged. Squaring the sum of the norms gives the factor $\ell$ in $\beta=\ell d\sum_i m_i$. It follows that $\beta\le2\ell^2 d\sigma^2$. This computable shift may vanish only in the direct branch because $A=L$ would force $r\ge n$.

Each layer contributes either an insertion or a retained-row factor. Every ambient row of $F$ and $G^\top$ therefore has at most $w=\ell d$ entries. The Gram matrices take $O(nw^2+r^2)$ operations, including initialization. The nonsymmetric core $V=\beta I_r+(F^\top F)(GG^\top)$ can be inverted at the given square multiplication exponent by positive definite elimination on $V^\top V$. Its nonsingularity follows by the rectangular determinant identity and positivity of $P$. Direct multiplication gives $P^{-1}=\beta^{-1}(I-G^\top V^{-1}(F^\top F)G)$. These identities also hold for repeated or dependent retained rows. If $r=0$ the resulting map is scalar. If $r\ge n$, $n^{\omega_0}\le(2\ell dk)^{\omega_0}$ absorbs the direct solve.

The inequalities $A^\top A\preceq2P$ and $P\preceq2A^\top A+3\beta I$ imply the claimed factor $C$. The dual system has spectrum in $[1/C,2]$. Its initial energy is $b^\top D^{-1}b\le C\|b\|^2$. The final squared physical residual is bounded by twice the squared energy error. Combining these two facts with the CG factor of two in the energy norm gives $8C$ in the squared bound. The inequality $\log((z-1)/(z+1))\le-2/(z+1)$ for $z=\sqrt{2C}$ gives the stated horizon. The fixed-horizon rule at a zero denominator keeps the exact solution stationary in exact arithmetic. A sparse iteration uses $4N+4Z+2r^2+2n$ field operations for the dual product, $6n$ for three dot products, $6n$ for three vector updates, and two reserved divisions. Recovery uses $2N+4Z+2r^2+2n$. Thus $d^2k^2$ is genuinely charged on repeated applications. No dense $n$ by $k$ product is needed.

For the explicit cubic variant, replacing columns of the identity by columns of $M=V^\top V$ yields nonsingular partial matrices since $y^\top My$ must vanish for a kernel vector restricted to replaced columns. Each rank-one update charges $s$ subtractions, $2s^2$ for a dense multiplication by a vector, two scalar operations, $s$ scalings and $2s^2$ for the outer product and subtraction. The two dense products contribute $4s^3$. For $s=2dk$, $j=6+3m$ and $c=\lceil\kappa\rceil\le k$, the setup plus recovery are at most $88d^3k^3+12d^3N$. The iteration charge is at most $48d^2cjN+16d^3cjk^2$. Hence the stated looser factor 256 is sufficient before replacing $j$ and $c$ by $9(1+\log(n/\varepsilon))$ and $2\kappa$. The bound $8C\le64dn^2\le2^j\varepsilon^2$ uses $d\le n\le2^m\varepsilon$ on this branch. Computing the integer controls and sorting are separate from the displayed field-slot constant.

For the automatic graph solver, $2^m>2n$ gives enough peeling rounds and the selected $e\le2a$. The choice $D=(2m)^2\,4e$ satisfies $D\le128a(1+\log(n/\varepsilon))^2$. If $D>n$ the direct branch applies, so the iterative horizon never needs the assumption $D\le n$ in that case. Otherwise the shifted comparison factor is exactly $2+6D\kappa^2$. The two Grams, selection and diagonal arithmetic cost at most $7nD^2+3+s$ before the core products and inverse. The additional $4s^3$ and the same $I(s)$ are covered by the stated fourfold setup envelope, yielding the seventh logarithmic power. The operation count is for the specified field kernels. It should not be read as a low-level cost theorem for a general evaluator of Lean expressions.

## Reproducible stress checks

The following short Python 3 check ran independently of the project solvers. The nine support families put a matching union under dense row and column centers. They used 16 passes, nine with nonempty greedy choices. The exact integer ledger covered 36,570 parameter tuples, including oversized direct-branch thresholds. These finite checks supplement the inequalities above.

```python
from collections import Counter

for d in (1, 2, 4):
    n, k = 96*d, 24
    for r in (3, 4, 5):
        E = {(i,j) for i in range(n) for j in range(n)
             if (j-i)%n < d or (min(i,j)<12*d and (13*i+17*j)%5<r)}
        N, passes = len(E), 0
        while E:
            passes += 1
            assert passes <= 4*(2*N-1).bit_length()
            e = len(E)
            C = Counter(j for i,j in E)
            E = {(i,j) for i,j in E if C[j]>8*d}
            R = Counter(i for i,j in E)
            E = {(i,j) for i,j in E if R[i]>8*d}
            G = Counter(v for i,j in E for v in (i,n+j))
            S = {v for v,_ in G.most_common(k*d)}
            assert 4*sum(G[v] for v in S) >= 4*len(E)-e
            E = {(i,j) for i,j in E if i not in S and n+j not in S}
            assert 8*len(E)<=5*e

def I(s):
    return 4*s**3+s*(4*s*s+2*s+2)

def check(n,k,d,c,m,N):
    s, j = 2*d*k, 6+3*m
    v = 2*d*c*j*(4*N+4*n*d+2*s*s+14*n+2)
    w = 2*N+4*n*d+2*s*s+2*n
    b = 2*N+2+2*n*d*d+s+I(s)
    assert v <= 48*d*d*c*j*N+16*d**3*c*j*k*k
    assert b+w <= 88*d**3*k**3+12*d**3*N
    assert b+w+v <= 256*d**3*j*(k**3+N*c)
    if s>=n:
        assert I(n)+2*n*n <= b+w+v

for n in range(2,15):
    for k in range(1,n):
        for c in range(1,k+1):
            for q in (2,5,32):
                m = (n-1).bit_length()+q
                for d in range(1,n+1):
                    for N in (n,n*d):
                        check(n,k,d,c,m,N)
                for e in range((n-1).bit_length()+1):
                    check(n,k,(2*m)**2*4*2**e,c,m,n*n)
```
