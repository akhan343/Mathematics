# Supplementary experiments and exact replays

Run date 2026-12-29. All commands below start in the RA-17 project directory. These experiments are independent of the all-dimension formulas. The two negative size-seven tests at each rank exclude **only the stated candidates**. The size-four calculation refines a margin of the particular pencil in [four.json](../code/examples/four.json). It gives no impossibility result for other measurement systems.

## Reproduction

The exact replay needs the Python standard library only. We used CPython 3.15.2. The separate optional floating-point search used CPython 3.12.14 with NumPy 2.3.5. It reproduced both archived proposals byte for byte on the same machine, though SVD implementations can select different iterates elsewhere.

```sh
lake build RA17.Four
lake env lean lean/RA17/Four/Margin.lean
cd code/discovery
python3 -B verify.py
python3 -B eliminate.py
python3 -B test_discovery.py -v
python3 -B gram.py
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -B search.py --out /tmp/replay-ra17-search
```

The last command assumes a Python interpreter with the NumPy dependency. To test regenerated attempts, load each JSON file in Python and pass the document and the corresponding rank to `verify.check_rounded`. [Eight tests](../code/discovery/test_discovery.py) also exercise failures after a certificate is modified. All acceptance comparisons use rational or integer arithmetic. Decimal values in the console summarize the results.

## A Grassmannian search in size seven

Take $t=2r$, $c=7-t$ and $k=c^2+1$. We tried the first extra kernel dimension in each case. Let $Q$ be a $49$ by $k$ matrix with orthonormal columns. Its range represents the proposed subspace in row-major order. The inner problem minimizes over unit $x$ the squared Frobenius norm of the error in a best rank-$t$ approximation of $Qx$, with reshaping understood. The true minimum is positive exactly when the proposed kernel works, by compactness and closedness of the rank locus.

[search.py](../code/discovery/search.py) alternates projection onto the rank cone by truncated SVD and projection back onto the unit sphere of the proposed kernel. Each outer step retains the most adverse points and adds new random starts. For eight points with the smallest errors $E_i$, the code projects $\sum_i E_i x_i^T$ to the horizontal space by left multiplication by $I-QQ^T$, then adds a normalized step and retracts by QR. This is a heuristic ascent using a subset of sampled errors. The gradient motivation holds at a unique best approximation with frozen parameters. No convergence, saddle-point or global-minimum assertion is needed. For the manifold setting see [Edelman, Arias and Smith, 1998](https://doi.org/10.1137/S0895479895290954).

The run used NumPy's default generator with seed $17007+r$, batch 32 and 40 outer steps. The following table gives the minimum **among the sampled points** at the beginning and at the retained iterate. It also records the outcome of a separate exact check after rounding each entry of $128Q$ to a nearest integer.

| $r$ | $k$ | Initial | Largest sampled minimum | Iteration from 0 | Rounded integer space |
|---:|---:|---:|---:|---:|---|
| 1 | 26 | 0.00057973 | 0.00059003 | 29 | [A nonzero matrix of rank at most two](../code/discovery/attempt-1.json) |
| 2 | 10 | 0.00024678 | 0.00024678 | 0 | [A nonzero matrix of rank at most four](../code/discovery/attempt-2.json) |

Rounding changes the subspace. The check does not draw conclusions about the unrounded iterates. Both rounded proposals fail despite their positive sampled scores.

## Verifying a bad point by rational interval bounds

For the matrices $B_i$ in an attempt file, put $M(x)=\sum_i x_i B_i$. Exact elimination verifies independence. Fix the entry indexed by `pivot` to one and use the other $c^2$ entries as variables. The frame $Y$ is $7$ by $c$, with the rows indexed by `columns` filled by a free $t$ by $c$ matrix and the remaining rows filled by $I_c$ in increasing order. The indices in the name `columns` refer to the corresponding columns of $M$. The square quadratic system

$$
F(z)=M(x)Y=0,\qquad z\in\mathbb R^{c^2+tc}=\mathbb R^{7c},
$$

uses row-major coordinates, the variables of $x$ first. A root gives a nonzero matrix by independence and the pivot constraint. The identity submatrix of $Y$ guarantees nullity at least $c$. Any such matrix gives a low-rank collision by the difference-of-two-matrices lemma.

SVD supplies a starting chart. After double-precision Newton iterations the script refines a point with six 90-digit Decimal steps. This stage does not require verified Newton iterations. The JSON fields `point` and `inverse` encode a center $q$ and preconditioner $L$ by integers with common denominator $10^{40}$. The box has infinity radius $\rho=10^{-23}$. For the set $P$ of free rows of $Y$, let

$$
K=\max_i \sum_{l\ne\mathrm{pivot}}\sum_{j\in P}|(B_l)_{ij}|,\quad
\eta=\|LF(q)\|_\infty,\quad e=\|I-LJ(q)\|_\infty,
$$

where $J$ is the derivative of $F$ and the matrix norm is maximum absolute row sum. For any increment $h$ the only second-degree error is the product of the variable parts of $M$ and $Y$. Consequently
$\|F(q+h)-F(q)-J(q)h\|_\infty\le K\|h\|_\infty^2$.
Subtracting the two products at two points of the box bounds this remainder's Lipschitz constant by $2K\rho$.

[verify.py](../code/discovery/verify.py) checks both inequalities

$$
\eta+e\rho+\|L\|_\infty K\rho^2<\rho,\qquad
e+2\|L\|_\infty K\rho<1.
$$

For both files the first left side divided by $\rho$ is less than $5\cdot10^{-18}$ and the second left side is less than $3\cdot10^{-21}$. Thus $z\mapsto z-LF(z)$ maps the closed box into itself and contracts. Iterating gives a Cauchy sequence by the geometric-series bound, so continuity gives a fixed point. As $e<1$, $LJ(q)$ has zero kernel and both square factors are invertible. This fixed point is a root of $F$. All interval enclosures here are direct inclusions with rational radii. The JSON replay and the fixed-point argument are conventional checks outside Lean.

## Why adding the identity to the diagonal construction failed

Let $W_0$ be the kernel defined by vanishing power moments of orders $0,\ldots,2r-1$ on each antidiagonal in size seven. The row nodes are $1,2,\ldots,7$, and on short diagonals the first as many moments as entries suffice by Vandermonde independence. The identity is outside $W_0$ by the first antidiagonal. The enlarged space $W_0+\mathbb RI$ has the requested candidate dimension $c^2+1$.

For $r=1$ choose $M_{ij}=((-1)^i+(-1)^j)/2$ with zero-based indices. Its two parity blocks have constant entries of opposite signs, hence total rank two. The antidiagonal sums equal those of $I$, as seen by multiplying $\sum_{i=0}^6 z^i$ by $\sum_{j=0}^6 (-z)^j$. Symmetry then gives matching first moments. Thus $M-I\in W_0$.

For $r=2$, encode $M-2I$ by the bivariate coefficient matrix of
$(X-Y)^4(-2X^2-3XY-2Y^2)$. Applying $(X\partial_X+1)^j$ and setting $X=Y$ shows vanishing moments through order three. The $\{0,6\}$ and $\{2,4\}$ blocks of $M$ are both $\left(\begin{smallmatrix}2&-2\\-2&2\end{smallmatrix}\right)$, the $\{1,5\}$ block is $\left(\begin{smallmatrix}2&5\\5&2\end{smallmatrix}\right)$ and the remaining row and column vanish. The rank is four. Exact integer elimination and all moments are replayed by the same checker.

## Exact SDP and elimination for one fixed pencil

Here $F$ uses the 16 increasing minors of order three of the size-four pencil in [Four.lean](../lean/RA17/Four.lean). Its five coordinates are $x,y,z,s,t$ and $P=x^2+y^2+z^2$, $Q=s^2+t^2$, $N=P+Q$. Independent replay gives

$$
F=4P^3-20P^2Q+92PQ^2+180Q^3+64z^2QN.
$$

**Checking a polynomial identity.** The checker evaluates the minors directly on the 210 tuples of nonnegative integers summing to six. These evaluations, unlike generic sampling, determine every homogeneous sextic in five variables. Restrict to the affine hyperplane of sum six, eliminating the fifth variable. For four-variable polynomials of degree at most six, the products $\prod_i\binom{X_i}{k_i}$, $\sum k_i\le 6$, form a basis by their distinct leading monomials. Their evaluation matrix at the tuples of sum at most six is triangular with unit diagonal when the order refines total degree. Homogeneity then recovers equality on the dense complement of the hyperplane of sum zero, hence everywhere. The same argument applies to the Gram replay.

**Exact lower and upper values.** On $N=1$, the minimum for each $q=Q\in[0,1]$ occurs at $z=0$, giving $f(q)=4-32q+144q^2+64q^3$. Its derivative is $32(6q^2+9q-1)$. The positive root $a=(\sqrt{105}-9)/12$ is the unique minimum point on that interval. Hence the sharp normalized constant for this pencil is $82-70\sqrt{105}/9$, approximately $2.301494042536457$.

**Reduced SDP.** Maximize $\epsilon$ over two real symmetric positive semidefinite matrices $G,H$ of order two, constrained by coefficient matching in

$$
F-\epsilon N^3=P w^TGw + Q w^THw +64 z^2 Q N,\qquad w=(P,Q)^T.
$$

This is a Gram representation of a sextic as sums of squares, using the symmetry of the input. For the general method see [Chua, Plaumann, Sinn and Vinzant](https://arxiv.org/abs/1608.00234). The two blocks can be optimized exactly. For $a\le u\le 1$ put $v=(-u,1-u)^T$, $e=(1,1)^T$. The cubic Taylor identity gives feasible data

$$
G=(144+128u)vv^T,\qquad
H=(208+128u)vv^T+f'(u)ee^T,\qquad
\epsilon=f(u)-uf'(u).
$$

At $u=a$ the bound is attained, so the SDP is exact. The calculation for rational $u$ also avoids an algebraic-number solver. [gram.py](../code/discovery/gram.py) uses 96 bisection steps on the derivative, returning a dyadic upper endpoint. It stores the entries $\ell,d_1,d_2$ of the two $LDL^T$ factorizations with $L=\left(\begin{smallmatrix}1&0\\\ell&1\end{smallmatrix}\right)$ in [gram.json](../code/discovery/gram.json). The checker reads these as fractions and verifies nonnegative diagonal entries and both polynomial identities. The test vector $x^2=1-u$, $s^2=u$ with all other variables zero gives an upper bound within $10^{-27}$ of the stored positive rational $\epsilon$.

**Elimination and sign cells.** [eliminate.py](../code/discovery/eliminate.py) runs a rational Buchberger algorithm with $q>v$ in lexicographic order on $f(q)-v,f'(q)$. The reduced basis is

$$
q+3v/280-9/70,\qquad v^2-164v+10048/27.
$$

Together with $f(0)-v$ and $f(1)-v$ this gives the projection points $\alpha,4,\beta,180$, where $\alpha<\beta$ are the roots of the monic quadratic. The code isolates them by rational bisection and uses Sturm chains at rational sector samples. The roots in $0<q<1$ are simple and cannot cross either endpoint away from those projection points, so the order of these roots gives a cylindrical decomposition with constant signs on its sections and sectors. On the four projection sections, monotonicity on either side of $a$ determines the signs directly. The larger root $\beta$ comes from a critical point outside $[0,1]$. The script retains it. This is a specialized two-variable projection and lifting calculation for the reduced pencil. The eliminated predicate for $f(q)\ge v$ for every $q\in[0,1]$ is exactly $v\le82$ and $27v^2-4428v+10048\ge0$. For the algorithms see [Cox, Little and O’Shea](https://doi.org/10.1007/978-3-319-16721-3) and [Basu, Pollack and Roy](https://doi.org/10.1007/3-540-33099-2).

## Formal scope

[Margin.lean](../lean/RA17/Four/Margin.lean) imports the size-four proof and checks the sharp constant for **that pencil**, attainment by a unit input, the inequality for every real parameter vector, and the rational lower bound in the archived file. The theorem `RA17.Four.Margin.criterion` quantifies over every real proposed lower constant and every real parameter vector. The theorem `RA17.Four.Margin.rational` checks the same rational number entered literally and its distance to the optimum. [Compiler output](../logs/four-margin.log) lists only the three standard axioms. This supplementary file can be checked separately with the command above. The Lean proof expands the tangent identity directly and uses no search code, JSON parser or solver. No Lean claim is made for the numerical search, the two failed extensions, the contraction boxes or the implementation of Gröbner bases and CAD. No novelty claim is made for any of these methods.
