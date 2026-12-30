# Independent proof review of the two-sided sampling argument

Reviewed 29 December 2026 by a separate GPT-6 Codex agent. This is an informal adversarial review. It neither confers peer review nor certifies the randomized solver in Lean.

The initial source was `chain.tex` with SHA-256 `a1efabcb93e31930d1a2d7744b75c47c3f5b7197c0364d786c494f345e1b0255`. Locators below refer to its subsection titles. Later edits can change the file hash.

## Verdict and target

I find the claimed **partial** arithmetic bound justified for $1\le k<n$ by the argument in this version, subject to the elementary implementation conventions below. The residual and success criterion match [KE-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md) (GitHub blob `a21e08683b9a80ea2c719b513757c563e5a08347`) and the cost retains

$$
\kappa k^2\min\{n/k,\sqrt{N/k}\}^{1/2+\delta}
$$

inside the polylogarithmic bound. This term prevents a full conclusion. Exact CGLS covers $k=0$ and the early branch $\kappa\ge n$. There is no obstruction here to other algorithms.

I checked [Amsel et al., Problem 2.5](https://arxiv.org/pdf/2602.05394#page=12), [Dereziński and Sidford, Section 5 and Theorem 29](https://arxiv.org/pdf/2507.11724#page=23), and [Liu, Nguyen, Peng and Yang, Theorem 1.1 and Section 6](https://yangpliu.github.io/pdf/faster-solvers-sparse-spectral-outliers.pdf#page=3) for the model and antecedents. The first solver paper has a dense dimension term and the second considers a bit model with short rational inputs, bounded conditioning assumptions and a maximum row support. The proposed chain uses the primal and dual alternation and successive regularized sampling ideas. It derives its own dimension changes, arithmetic bounds, power test and scale selection. My checks do not validate the full earlier papers or certify priority.

## Scales and mask

After normalization the leading singular value lies between 1 and $n$. On every path entering trial $j>0$ the previous witness gives $a\le 4(4s)$ exactly. Thus $a\ge1/\kappa_2(A)^2$ implies the displayed logarithmic trial cap even if every sampled approximation fails. No accuracy guess for $\sigma_n$ is required. The change of scale preserves relative residual for every output. The inequality $p\le j$ on the initial shift search follows from $4^j\lambda_T\ge n^2$. All shifts needing a scalar square root equal a product of known squares, since $\kappa$ is positive, $s=n^2 4^{-j}$ and ridge multipliers are powers of four.

In the nontrivial mask branch $R^2\ge N/k$. There are at most $kR$ thick columns. Projecting a row of $A(I-P)$ onto the surviving top right singular span leaves an error of norm at most $\sigma$ because zeroing whole columns is a contraction. Each row above squared threshold $2\sigma^2$ captures more than half its squared norm in that span. Restricted Cauchy–Schwarz charges at least $1/2$ of the diagonal projection mass on its support. Every retained column can be charged at most $R$ times. There are fewer than $2kR$ such rows. Ties at the trimming budget are harmless. This step would fail for arbitrary entry masks without a separate error bound.

The discarded block then has squared norm at most $2R\sigma^2$. Both directional quadratic comparisons with the shift $u\ge R\lambda_0$ follow by the squared triangle inequality, with factor 5. The tail mask is a disjoint column piece and a row-restricted complementary column piece. Their operator norms are at most $\sigma$ each and their squared Frobenius norms sum to at most $3kR\sigma^2$. The leading piece has rank at most $2k$ by subadditivity. The unmasked branch follows from $n\le kR$.

## Ridge sampling and dependencies

Writing $G=JJ^\top$, the probe's coefficient vector has squared norm $\tau$. For independent signs its fourth moment is $3\tau^2-2\sum_i c_i^4$ where $c_i$ are those coefficients. The variance of the mean of 256 squared observations is at most $\tau^2/128$. Chebyshev at threshold $\tau/4$ gives $1/8$. The probability of a bad median is at most $2^{-m/2}$ per coordinate. There are at most $n$ sampled coordinates per call. At $m=100L+1$ and $n\le 2^L$, $L\ge13$, the union bound has the stated margin. Conjugation by $G^{1/2}$ gives a probe amplitude error at most $\theta\sqrt{4n\tau}$. On taking block root mean squares the bounds $(\sqrt{3/4}-1/20)^2>1/2$ and $(\sqrt{5/4}+1/20)^2<2$ suffice. The case $\tau=0$ gives the zero row.

Rounding up to the next power of $1/4$ costs at most a factor 4. Therefore $C_1=16$ is sufficient. Floors ensure $n^5$ bounds each row or column weight on all paths. Independent draws conditional on their **entire pre-draw history** allow both tails of [Tropp, Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=4). The normalized self-adjoint summands have norm at most $1/h$ and summed variance norm at most $1/h$. The exponent at $t=1/2$ is $3h/28$, and dimension at most $2n$ gives the two-sided prefactor $4n$. Independence of a row indicator and the later estimated conditional column probability is unnecessary.

For the size caps, expectations must be subprobability expectations, with a failed path contributing zero without renormalization. If $\xi$ is a Bernoulli draw with history-dependent probability $p>0$, its inverse-weighted moment is one just before that draw. Multiplication by any later survival indicator cannot increase the unnormalized expectation of $\xi/p$. The same argument bounds the first moment of $\xi$ by its pre-draw upper estimate on the surviving histories. This justifies both the two-block tail estimate and the use of the older row set in a new column sketch. The proof would be incorrect if these steps conditioned on future survival.

Use $C_3=128$ and $C_4=32$. For each side of an interior stack the leading term in the support charge is at most

$$
4096 h^2\left(9g_i g_t k^2 + g_i N/\rho_i + g_i N n^{-8}\right)
$$

by summing the two projection diagonals on the product of their index sets. The tail and floor add at most $256 h N/\rho_i +32 h Nn^{-8}$. Thus $C_5=4\cdot10^4$ is adequate. The extra dimensions are covered using $N\ge n$, $k\ge1$. In the terminal branch the sum of scores is at most the leading rank plus the squared residual Frobenius norm divided by $v$. This follows by taking the trace of the whitened Gram and splitting with the projection onto the leading range. Its projected part is bounded by the rank because the whitened Gram is at most the identity. Its orthogonal part is bounded by the residual energy divided by $v$. On the column side the weighted residual energy is bounded in expectation using the same survival argument. The cap constant $10^{30}$ gives more than enough margin for Markov's inequality, with $h=1000L$ and the displayed $L^{10}$ caps.

## Why the common column sample matters

For $P=[D_i\ \sqrt u I]$, the squared norm of the lifting map is the largest eigenvalue of the Gram of $(PP^\top)^{-1/2}D_i\Pi_i^\top$, at most $3/2$ by the upper joint sandwich. The lifted pair $(y,z)$ therefore has controlled length even when the column sampler has unbounded norm. At the last edge the raw row factors lie between $1/10$ and $15/2$ relative to $M(u)$. Ratio 75 suffices. Substituting the bound for $y,z$ yields the two coefficients in the paper. Squaring with Cauchy–Schwarz gives a constant below $10^5$. The dual comparison follows by taking diagonal blocks of both column-sketch inequalities at the common larger shift.

I attempted to discard the cross terms. Here is an exact failure of that simplification. Set $u=1$ and take

$$
 B=(L,1/4),\qquad F=(L,-1/4),\qquad
 A=2^{-1/2}[B;F],\qquad \Pi=\mathrm{diag}(1,2L)
$$

with $L\ge1$. Each raw row Gram plus the identity approximates $A^\top A+I$ to relative error below $1/4$ by normalizing the off-diagonal entries. The two separate sketched dual forms also individually lie within $[1/2,3/2]$ of their corresponding unsketched forms. Yet for $x=(1/2,1)^\top$ the ratio of the two sketched primal forms is $1+4L^2/5$. The joint upper comparison fails on the difference of the two row coordinates. The proposed proof uses the joint hypothesis and survives this test.

## Construction, stopping and work

The recurrence for $r_m$ follows by subtracting two Chebyshev recurrences and using $(w(0)-w(t))/t=2/(\beta-\alpha)$. For the suggested degree the residual bound is at most $2\exp(-400L)\le\theta$. No scalar division by a matrix eigenvalue occurs. For a Woodbury switch the relative perturbation is at most $\theta(1+4n^{20}4^j)<1/4$. An iteration count chosen in advance yields one symmetric linear inverse map on good histories. On bad histories the polynomial can still be evaluated with the same predetermined positive denominators. The only dense factorizations invert shifted Gram matrices.

The data dependencies are acyclic. At the next shift $v$ a solver for $M(v)$ already exists. A new weighted row sample uses that map. For $D_i^\top D_i+vI$, a lower bound follows by retaining one row block and the shift. An upper bound follows by summing both full shifted bounds. This resolves the apparent double counting of the identity. The dual Woodbury switch and refinement now implement the column probes. During terminal descent one first refines the $M(v)$ solver against $A'^\top A'+vI$. The previous terminal inverse can be discarded after constructing the next one.

For the power test, the top eigenvalue and sign overlap give squared denominator at least $0.49^{2m}/2$. The low eigenvalue numerator is at most $n(1/3)^{2m-1}$. The rest contributes at most three times the denominator. The comparison $M(s)\preceq(1+\theta)sP^{-1}$ has the correct direction and does not require commutation. Failure to advance on a good path implies $a\ge s$, so the final shift ratio is bounded by $1+16\kappa^2$. Relative normal energy error equals the requested physical relative residual, without an extra factor of $\kappa_2(A)$. The sign trial failure is at most $(11/12)^{1000L}$. The number of sketch levels and terminal shifts are both at most $L+1$, leaving ample room under $100L$ failure events per scale. The sum of their first-failure probabilities over the scale grid is below the stated 0.01.

I checked the recursion for applications separately from preprocessing. Only compressed matrices and compressed vectors enter a recursive application below the raw problem. On an edge one refinement costs $O(L)$ calls, the other costs $O(L\sqrt{\gamma_i})$, with two constant-cost switches apart from their matrix products. The product of square roots telescopes for every suffix. Terminal inversions use the fixed attained exponent through block Schur complements, with dense applications charged at quadratic cost. The sparse contribution exponent is $-i^2/2+6i+15/2\le25.5$. The other contribution is bounded by $k^2\sqrt R$ times a polynomial in $L$ and $B^{5T+7}$. The inequality $5\sqrt{\log R\log B}\le\delta\log R+25\log B/(4\delta)$ proves the claimed rate with an input-independent log exponent for each fixed $\delta$. To get the second display one may take $0<\delta<9\eta/(8+6\eta)$. This makes $t=1/4+\delta/2<1$ and $1+1/(1-t)\le7/3+\eta$.

## Edge conventions and remaining gap

* If a sample has zero rows or zero columns, regard the empty linear map as taking zero work up to control overhead. A shift on the remaining side is inverted by scalar scaling. This convention avoids calling a positive-size block inversion on an empty matrix.
* In the reviewed draft the text fills a fixed budget with arbitrary tie breaking. Lean's `keep` drops a whole tie group crossing that budget. Both retain every strictly heavy row. For literal correspondence use the whole-group rule in both places.
* Bounded $\kappa$ means an externally fixed numerical cap, or include an explicit bound such as $\kappa\le k^{\omega_0-7/3-\eta}$. The unrestricted quantifier remains open.
* For a scale test take integer $s\ge2$, $\omega_0=3$, $k=s^{20}$, $n=s^{31}$, $N=s^{42}$ and $\kappa=s^{16}$. Use $k$ diagonal blocks of size $d=s^{11}$, each a positive diagonal matrix with entries in $[1,\kappa]$ including two copies of each endpoint, plus $\alpha_i \mathbf 1\mathbf 1^\top/d$ with $\alpha_i=i s^{17}$. Each block retains endpoint eigenvectors supported on equal diagonal entries and has just one eigenvalue above $\kappa$ by rank-one interlacing. Global conditioning is polynomial in $s$. The target is of order $s^{60}$ up to logarithms. The new bound has a term of order $s^{61.5+11\delta}$ and the CGLS estimate has order $s^{62}$. This compares upper bounds only. These explicit blocks have an easy direct solution.

These checks address the written argument. Inspection of selected Lean statements confirms that the row trimming, mask and comparison lemmas have narrower scopes than the randomized theorem. Establishing the complete randomized recursion, concentration and end-to-end cost with a proof assistant would require additional work.

