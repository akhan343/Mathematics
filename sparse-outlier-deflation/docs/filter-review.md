# Independent review of the filtered, powered and block-structured solvers

Reviewed on 29 December 2026 by a separate GPT-6 Codex agent. This is a mathematical review of the manuscripts and a check of the proposed interface to the cubic formalization. I used the base chain's sampling, switching and scale lemmas and independently checked where the extensions change their hypotheses. I wrote the separate `FastEmbed` Lean modules, so this document should not count as an independent audit of that code.

| File at review | SHA-256 |
|---|---|
| `chain.tex` | `5dcf6700bfbe554b9a36d489d2d3f4f3813b67e25c02104cb19ff63d593d8888` |
| `filtered.tex` | `dfc6d1484e2e3ca7839eee7ed30fbfc998e65ff323c545e3a255f422976b7a3b` |
| `powergram.tex` | `6f15b250d91d0ca49553d626708026f5b8a0a194637323d686e850dd77cdc387` |
| `hidden.tex` | `2cbb0d671332cf837a5d4eeadd0e784ca897a5150a71aaff66d1dee088441314` |

## Conclusions

* I found the **classical-exponent** bound in `filtered.tex` justified in the exact arithmetic model. It covers every admissible input when the requested exponent is at least three. Its general lower-exponent bound still contains an additional polynomial term.
* The argument in `powergram.tex` works with its one-sided leverage hypothesis. Below I give explicit switch-accuracy bounds and an independent proof of the particular sparse embedding estimate needed there. The original entrywise pairing rule can exceed its cap by a polynomial factor without the leverage restriction.
* The argument in `hidden.tex` works under its spectral block-rank assumption. The merging test has an essential role even for rank-one blocks. The algorithm need not identify the true partition.
* The example at the start of `assessment.tex` in the reviewed workspace predates these extensions. It has exponent three and block rank one, so both the filter and the block method cover it. It remains a valid comparison of the base chain with the baseline alone. The last section below supplies a family outside the combined stated estimates at smaller exponents.
* These conclusions concern the mathematical bounds. They do not imply that the complete solver, probabilistic control flow, fast multiplication or data structures have been certified in Lean.

## Earlier terminal level and power filter

### Size, exceptional support and cost

Fix a trial and a terminal shift $u\ge R\lambda_0$. The unmasked tail has squared norm at most $\lambda_0$. Use the chain's upper estimates with $g=4$ and $\lambda_0/u\le1/R$. Floor terms of size $n^{-8}$ fit $O(1/R)$ since $R<4n$. All expectations below include survival up to the relevant point, with no renormalization.

Split each selected row analytically into first and second types using its history-dependent probability $p_r$. The first type has unconditional mass at most $C h\mu_r$, the second at most $C h/R$. Likewise a selected column's first type has mass at most $C h\nu_c$. For its second type one must first take expectation over the preceding row draw. The upper bound includes $C h\|S E Z e_c\|^2/u$, where $E$ is the tail and $Z$ the complementary right projection. The fresh inverse-probability weighting gives expectation at most $C h/R$. A subsequent good-history indicator can only decrease this bound. Dropping the opposite-side indicator when charging the original row width or column height is therefore valid. The sum of the two expected charges is $O(h N/R)$. Neither independence of the two selectors nor knowledge of either type is needed.

If some rectangle of the stipulated dimensions leaves at most $e$ exceptions, its excluded rows have at most $e$ entries, and so do its excluded columns. Taking the largest degrees separately minimizes these counts. Their union costs at most $2e$. This justifies the implementable cap. The argument also works for rectangular blocks with empty coordinates, tied degrees and exception thresholds below one. Test the dimensions of the whole sample separately. On a batch of $\widetilde O(k)$ vectors the input and output sizes cost $\widetilde O(k(k+n/R))$, covered by $k^{\omega_0}+Nk/R$ since $n\le N$. Square padding is applied only to the small rectangle. The sampled support outside it is visited by sparse loops. On a single vector the required bound is $\widetilde O(k^2+N/R)$, including the dense inverse application.

### Accuracy without a gap

On the original right tail the first ridge comparison gives $\|B_*x\|^2\le 2u\|x\|^2$. By the min–max characterization at most $k$ eigenvalues of $B_*B_*^\top$ exceed $2u$. The second ridge comparison on the complementary left space gives the bound $(3/2)(2u+u)-u=7u/2$. Hence the spectral space of $T_0=C_*C_*^\top/(16u)$ above one has dimension at most $k$, including with ties at one. The sample has at most $n$ rows, so the power-of-four signed Walsh construction has $d\le4n$. A union bound over at most $dk$ transformed entries, then the zero-shift concentration argument for an orthonormal frame, gives the claimed one-sided guarantee. Each retained coordinate has squared multiplier $1/p\le d$. The rank of the space need only be bounded above by the sketch budget.

Set $D=2^{10L}$. For a unit $x=y+z$ in the spectral splitting, invariance of the high space and the lower embedding bound give

$$
\|T_0^\ell y\|^2
\le 2\|\Omega^\top T_0^\ell y\|^2
\le 4\|F^\top x\|^2+4D.
$$

The orthogonal low contribution is at most one. Jensen's inequality for the convex power $2\ell$ and $(5D)^{1/(2\ell)}\le2$ at $\ell=10L$ yield $T_0\preceq2(I+FF^\top)$. Conjugating by $(I+FF^\top)^{-1/2}$ and using the equality of the two squared operator norms gives

$$
0\preceq C_*^\top C_*+uI-P
=C_*^\top(I+FF^\top)^{-1}C_*\preceq32uI.
$$

Thus $P\preceq C_*^\top C_*+uI\preceq33P$. This step handles cross-space cancellation and needs no angle or gap assumption.

The inverse formula has the required scalar placement. With $D_1=C_*^\top F$ and $G_1=I+F^\top F$, the small matrix is $uG_1+D_1^\top D_1$. Direct multiplication gives $P^{-1}=u^{-1}(I-D_1(uG_1+D_1^\top D_1)^{-1}D_1^\top)$. Both $G_1$ and the small matrix are positive definite on every sketch. Symmetry of $T_0$ permits computing $F^\top F$ and $F^\top C_*C_*^\top F$ from the two indicated moments, the second with multiplier $16u$. No product of two arbitrary tall dense arrays occurs. The powers can be huge. They occur inside an exactly evaluated linear map. The switches act on the sampled factors whose sizes and norms are bounded, never by subtracting an approximate inverse involving a high power from the identity.

A useful failure test for a shorter argument takes $T_0=\operatorname{diag}(M,1/16)$ and $\Omega^\top=(1,16M)$ with $M=2^L$. The high-space lower bound and global norm upper bound hold. For one power and $x=(1,-1)^\top/\sqrt 2$, $F^\top x=0$ while $x^\top T_0x=(M+1/16)/2$. A fixed comparison constant cannot be deduced from those two sketch inequalities with one power. This example only tests what follows from the two inequalities. It makes no probability claim about the stated random map.

### Recurrence and the alternative cubic initialization

The terminal application term can be enlarged by a fixed power of $L$ in the old recurrence. The sparse part of its propagated work is $\widetilde O_\delta(\kappa N R^{-1/2+\delta})$, absorbed for $0<\delta<1/2$. The dense part is $\widetilde O_\delta(\kappa k^2R^{1/2+\delta})$. Setup is outside that recurrence, including all of the $O(L)$ moment constructions in a trial. For $k>\kappa$ and $k/\kappa\le R<4k/\kappa$, the sparse batch term $Nk/R$ is at most $N\kappa$. The remaining term is at most a constant times $k^{5/2+\delta}\kappa^{1/2-\delta}\le k^3$. For $k\le\kappa$ the baseline suffices.

The proposed proof in Lean takes a different initialization path. The following is a sufficient mathematical interface for that path.

1. For the same scale $s$, use $\kappa'=\kappa\sqrt R$ to construct the prior chain **only through its raw inverse at** $u=16(\kappa')^2s$. Let $R'$ be that chain's actual terminal ratio. Its setup and polynomially many in $L$ raw calls have total cost $\widetilde O(N+k^3)$ at exponent three. Indeed $R'\le4\sqrt{N/k}$ and for a fixed $0<\delta<1/2$ one has $k^2(R')^{1/2+\delta}\lesssim k^{3/2}\sqrt N\le(N+k^3)/2$ up to an absolute constant. This uses the suffix bound **before** the final $\kappa'$ iterations. Calling a complete solver and applying its full-trial bound with $\kappa'$ would not give this estimate. If a lemma requires $\kappa'<k$, handle $\kappa\ge k/4$ by the original baseline. Otherwise $\kappa'<2\sqrt{k\kappa}<k$.
2. At shift $u$, take a fresh row sample $B_*=S A$ with probing ratio one. Use a fresh common column draw on $\big[B_*^\top\ (B'_0)^\top\big]^\top$, where $B'_0$ is the old chain's bottom row block. Both raw ridge comparisons hold at $u$. Column estimates follow by the usual switch, using the available raw solver. The old row weights obey the stopped second-moment estimate with the **original** tail bound $\|E\|^2\le\lambda_0=u/R$. The conditional column bound for this stack therefore has expected tail contribution $O(h/R)$. Charging the new row indicator against the leading term gives $O(h^2(k^2+N/R+1))$ expected nonzeros in $C_*=B_*\Pi^\top$. The new row and column counts are $O(h(k+n/R+1))$ in expectation. Enforce caps on these quantities. A cap derived solely from the relaxed promise $\|E\|^2\le u$ loses the factor $1/R$.
3. Keep $B_*,C_*$ and the single-block comparison inherited from the joint sample. Discard the auxiliary old chain after initialization. If an implementation retains the other compressed block in the active cost, its row probability bound has at most an extra factor $\gamma'_0\le B=\operatorname{poly}(L)$ and its entries can be bounded by the same argument with that factor. No old raw solver belongs inside later inverse applications.
4. The fresh filter draw is conditional on the already chosen $C_*$. The Lean variant uses an unnormalized signed Walsh transform, power-of-two padding, and unweighted selection. Its mean count $p d\ge1$ compensates the omitted normalization in the lower bound. Its deterministic squared norm is at most $2^L$ for $m\le2^L$. Consequently it supplies exactly the inequalities above even though its distribution differs from the paper's. The initialization and its cap losses must be included in each trial's first-failure sum. The two stages' survival laws should be composed by domination with no conditioning on future successes.

## Sampling the squared operator

### Mask and sparse high-row embedding

The counting argument changes at the new cutoff. From $N\le kD^3$ one gets at most $kD^2$ thick columns and at most $kD$ rows wider than $D^2$. The projection argument dropping the other rows uses column degree at most $D$ and discards a rectangular restriction $F$ with $\|F\|^2\le2D\sigma^2$. The remainder after projection onto the top $k$ left singular directions of $F$ has norm at most $\sigma$. Each restored column consumes more than $a_0$ in the projected squared energy, whose sum is at most $2kD\sigma^2$. Thus even the bound $2kD$ suffices. All restored columns are full original columns. The retained tail has squared Frobenius norm $O(kD^2a_0)$ by summing energies of the selected full columns and selected rows. Its norm is at most $2\sqrt{a_0}$ by the two-piece decomposition.

For $Z=I-VV^\top$, the three terms $AZe_c$, $F_0 e_c$ and $F_0VV^\top e_c$ have norms at most $\sqrt{a_0}$, $\sqrt{2a_0}$ and $\sqrt{2K a_0}$ respectively. This explains the need for a coordinate leverage bound in addition to the global norm estimate. After embedding the high rows, keeping their leading column space and these $n$ vectors suffices. The other error there has norm $O(\sqrt{D a_0})$. Comparison with a shift of precisely $u=D a_0$ absorbs this error in both directions. Removing the entire compressed high submatrix and the leading low submatrix costs rank $O(kL^8)$, while the sum of fourth powers of the remaining singular values is at most $O(kD^2a_0^2)$. This proves the effective-size estimate for the squared operator.

The group distribution has one signed nonzero per column per group. For a set of requested nonzero locations the joint probability is zero if two request the same column and group at distinct positions. Otherwise it is the product of the bucket probabilities. This matches the sparse embedding assumptions in [Nelson and Nguyễn, §1 and Theorem 9](https://arxiv.org/pdf/1211.1002#page=8). Each tested space has dimension at most $2k+1$, so constant distortion and failure $2^{-cL}$ fit the stated $O(L^3)$ groups and $O(kL^8)$ total rows. The occupancy check uses at most $kD$ input coordinates. With at least $k$ buckets per group the mean occupancy is at most $D$, and a union bound gives the asserted estimate in the hashing branch.

### Independent verification of the embedding estimate

The particular choice of logarithmic overhead permits a shorter proof from [Tropp's matrix Bernstein inequality, Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=4). Fix one tested space with orthonormal basis matrix $U$ of rank $r\le 2k+1$. In the genuine compression branch the output dimension is at most $n$. Take $b\ge r$ buckets and $s_0$ groups. The unscaled action of one independent hash group on $U$ is

$$
M=\sum_i \epsilon_i e_{h_i} U_{i,:}.
$$

The independent summands have mean zero and norm at most one. In the self-adjoint dilation the sum of expected squares is $\operatorname{diag}((r/b)I_b,I_r)$. Therefore $\Pr(\|M\|>t)\le(b+r)\exp(-t^2/(2+2t/3))$. We have $\mathbb E M^\top M=I$ and $\|M\|^2\le n$ deterministically by the bucket support bound. Set $t=C L$ and truncate $A=M^\top M$ to zero if $\|M\|>t$, only for the proof. Its expectation differs from the identity by at most $n\Pr(\|M\|>t)$, which can be kept below $1/16$. Also $0\preceq A\preceq t^2I$, and

$$
\mathbb E(A-\mathbb E A)^2
=\mathbb E A^2-(\mathbb E A)^2\preceq t^2 I.
$$

Applying Bernstein to the two signs of the centered sum of the $s_0$ independent groups gives deviation at most $1/4$ in the average except with probability $2r\exp(-c_0s_0/t^2)$ for an absolute $c_0>0$. Take a square $s_0=\Theta(L^3)$ with a sufficiently large fixed coefficient. The event that any truncation occurred costs at most $s_0\Pr(\|M\|>t)$. Both failure terms can be made at most $2^{-cL}$ for any requested fixed $c$ by choosing the constants jointly. Union bound over the spaces. On the resulting event the true group average preserves squared norms between $1/2$ and $2$. This proof uses the independent-hash version in the manuscript. It imposes no real-valued random generator or spectral oracle.

### Pair counts, roots and final transition

For each low row support $I$, the two-stage estimate uses $\mathbb E[\xi_c\xi_b/p_b]=p_c$ for $b\ne c$ and exactly one for $b=c$, conditional on the first probabilities. Multiplying any nonnegative upper bound by later survival indicators is safe. Summing the resulting bound gives $O(h^2 |I|^2/D^2+h|I|/D)$ since $\sum_c f_{cd}\le1/D$. The width bound $|I|\le D^2$ is critical. Row lists can be scanned first for the two retained counts, and their products summed before enumerating any pairs. The compressed high contribution has all three dimensions $\widetilde O(k)$. Its small dense expansion and square padding cost $\widetilde O(k^{\omega_0})$. The raw operators can use sparse factors, with the stored size of $X$ at most the original size times the number of groups.

The quarter-power approximation is a rational function. For eigenvalue $x\ge u^2$, terms with $t_i\le x$ sum to at most $\frac87 x^{-1/4}$ and terms with $t_i>x$ to at most $2x^{-1/4}$. The first $t_i\ge x$ gives at least $x^{-1/4}/17$. Hence $\|J\|\le4/\sqrt u$. The weights $t_i^{3/4}$ require only the already known $\sqrt u$. Congruence with $J$ and the inequalities for $G$ suffice for the dual comparison. The proof never interchanges $J$ and an arbitrary noncommuting Gram matrix. For the primal comparison use the ordered square roots of the sampled forms and then the singular values of $R_0$. In particular the scalar expression $x^2/\sqrt{x^2+u^2}+u$ lies between $\sqrt{x^2+u^2}$ and $2\sqrt{x^2+u^2}$.

The original chain's bound $2n^{11}$ on the norm of a switched matrix does not literally apply to the squared operator or to $J R_0$. The same $\theta=2^{-200L}$ nevertheless suffices. On every path passing the occupancy check,

$$
\|Y\|\le4Dn^2,\quad \|R_0\|\le4Dn^7,\quad
\|W\|\le4Dn^{12},\quad u\ge16D n^2 4^{-j}.
$$

Thus at $w\ge u^2$, $\|W\|^2/w\le n^{20}2^{4j}/16$, which also bounds the corresponding ratios for $Y$ and $R_0$. Further $\operatorname{tr}(G)/u^2\le n(1+n^{20}2^{4j}/16)$ at the final shift. This bounds the doubling count even on failed sketches. In the first-power recursion $\|B_T\|\le 16D n^7/\sqrt u$ and $\|F_{T-1}\|\le 16D n^{12}/\sqrt u$. For the latter at shift $u$ the squared ratio is at most $n^{20}2^{4j}$. The raw stack has one more block of norm at most $n^6$. Even using the lower shift $u/D$ costs at most an additional factor $D\le4n$ in the ratio. Since $j\le L$ and $n\le2^L$, the relative Woodbury perturbations stay below $1/4$. This derivation supplies the extra norm estimates needed when reusing the chain argument.

The terminal bridge yields $\mathbb E\|B_T Z e_c\|^2=O_K(a_0)$ conditional on a fixed successful construction of $X$. On the upper spectral component, the bridge gives an energy bound by $Y+uI$ and $uP_+\preceq Y$. On the lower component use the deterministic norm bound on $J$ before taking the expectation of the inverse-probability row weights. This order matters because $J$ itself depends on those weights. The bound holds uniformly in the fixed good $X$, so it can be multiplied by that matrix's support counts. The same argument for the fresh adjacent row block gives the marginal final column probability $O_K(L/\rho_{T-1})$. Thus the last two sparse factors can be charged by their respective marginal probabilities. The common-column comparison must still be taken on both raw blocks. The dense $J^2$ preconditions the compressed dual directly, and high accuracy is obtained by evaluations on that compressed dual. Iterating on the raw terminal block inside every suffix call would reintroduce ambient work.

### Failure of unrestricted low-row pair enumeration

Let $D$ run through large powers of four, $k=D^2$, $n=D^5-D^4+D^2$, $\kappa=1$. Use a block diagonal matrix with first block $D(I+\mathbf1\mathbf1^\top/k)$ of size $k$ and remaining block $I$. Then $N=D^5=kD^3$. The algorithm's cutoff is exactly $D$. All entries in the first block survive the mask since the columns are thick. Its rows have width exactly $D^2$, so they are in the low set. Both leading leverage profiles are one on that block.

After normalization let $a$ be the squared smallest singular value. At any reached trial with $a/16\le s<a$, $u=16Ds\le16Da$. The minimum eigenvalue of $Y$ on that entire block is $D^2a$. At the last squared shift and probe shift $4u^2$, each of its row scores is at least $D^2/(D^2+1024)$. On good estimates all these rows are selected with unit probability. The same applies to the columns because the block has been retained unchanged. The number of ordered products is at least $kD^4=ND$, exceeding even a fixed polylogarithmic multiple of $N$ and, for $\omega_0<3$, of $N+k^{\omega_0}$. Earlier failure of the pair cap would only make this procedure stop sooner. This example identifies a limitation of that enumeration rule. Dense multiplication on this particular block or direct inversion of its rank-one perturbation avoids the obstruction.

## Unknown low-rank spectral blocks

The margins of the grid tests are simultaneous in all trials because each ideal row of $(H_*/\lambda^2)^\ell$ changes only by a positive multiplier. Fixing all but a largest coordinate leaves an interval containing at most $1+K\gamma\sqrt n$ grid values. The signs from distinct hidden blocks are independent for a fixed test because their ideal rows have disjoint supports. After excluding small margins, an active row's norm is at least $(T-\sqrt n)/\sqrt n$ and its ideal tests all exceed the additive $\sqrt n$ perturbation. Thus strict sign patterns suffice, and the arrangement bound applies within each nonzero block. The number of these blocks is at most $k$. The inactive-row error uses the Frobenius bound and is uniform over the trials.

For the second sketch the stated moment estimate gives a two-sided exponent $ah^2/512$ by taking $t=h/256$ in the centered exponential bound. With $h=\delta/2$, the net radius $1/4$ loses a factor two and the net sizes multiply the failure bound by at most $n^2 9^{2d}$. The coefficient $2^{40}/(2048\cdot10^6)>500$ leaves the required slack. Testing all pairs of original hidden spaces simultaneously permits adaptive merges inside these spaces.

The score equals $\|U_C U_{D'}^\top\|_F^2$. The two additive replacements of $U$ by $VR$ cost at most $2e+e^2$ in Frobenius norm. The embedding error on the common span costs at most $4\sqrt d\,\delta$, using rank at most $d$ after the multiplications. The sum is below $1/(100d)$, smaller than the square root of the merge threshold. This rules out inter-block merges by induction. Taking the same group twice and conjugating gives the local $0.99,1.01$ comparison. For distinct surviving groups, the normalized cross norm is at most $(0.1+0.01)/(0.99d)<0.12/d$.

There can be at most $d$ groups with norm exceeding $K$ in any one hidden block. Any $d+1$ associated top right singular vectors would have unit diagonal Gram and off-diagonal absolute values below $0.24/d$. Strict diagonal dominance contradicts their common dimension. Discarding the other groups costs at most $\sqrt n K$ in operator norm. Increasing the regularizer decreases the cross norm, so the remaining block interactions contribute at most $0.12(d-1)/d$ times the diagonal quadratic form. The factor six before taking the fractional power is sufficient. The positive integral in the manuscript proves order preservation, and the scalar bounds yield the factor eight. Block restriction is positive and fixes the block diagonal reference matrix, hence comparing with the actual diagonal blocks costs a second factor eight.

Within a final group the kernel of $Z_C^\top$ has powered energy at most $9K^2$. Jensen's inequality yields the claimed $2\lambda$ bound on the missing left directions. The two triangle inequalities with the shift give factor nine, and $9\cdot64<1024$. Elimination on the selected basis is well defined since each row restriction of $X$ has independent rows. The small Gram can be assembled one touched group-column pair at a time. There are at most $N$ such pairs, and the total number of initial and recomputed cross scores is $O(m^2)$. Obsolete queue entries are removed at most once. The group cap must precede the quadratic scoring stage even on a bad orientation.

The extra condition multiplier $\kappa_2(A)$ in the physical error for the left orientation is controlled by $2^j$ on a good stopping trial. Reusing both fixed sketches leaves the fresh power-test signs independent of each trial history. Invalid orientations must be abandoned locally, with the other orientation still attempted if no verified answer was found. Finally $2^{b_0}<4n$ and $2(p+9)2^{-p}\le1-2/\omega_0$ give the exact weighted-mean estimate $k^2 n^{1-2/\omega_0}\le (2/\omega_0)k^{\omega_0}+(1-2/\omega_0)n$.

To see why sign grouping alone is insufficient, take $H=I+Mvv^\top$ with $v=(1,-1)^\top/\sqrt2$, $\kappa=1$, and $X=H^{1/2}$. At a good late scale in original units $\lambda^2=O(1)$. For large $M$, the two active rows have opposite ideal sign strings. Keeping those two singleton groups without the merge would yield diagonal form $(1+\lambda^2+M/2)I$. On the vector perpendicular to $v$ the true shifted form is only $1+\lambda^2$. This ratio diverges in a single hidden block of rank one. The manuscript's regularized cross test addresses precisely this cancellation.

## A remaining parameter range

Fix any attained $2<\omega_0<3$. Choose $\omega_0-1<\alpha<2$ and $\omega_0-2<\beta<1$. Let $k$ grow, $n=\lceil k^\alpha\rceil$, $\kappa=k^\beta$, and use

$$
A=\operatorname{diag}\big(k^3(3I_k+S_k),\,D_0\big),
$$

where $S_k$ is the upper unit shift and $D_0$ is a positive diagonal tail in $[1,\kappa]$ containing both endpoints. Here $N=n+k-1$, the leading singular values lie between $2k^3$ and $4k^3$, and the tail promise is exact. The condition number is polynomial in $k$. Both top singular subspaces are the first coordinate block, so both maximum leverages are one and $(N/k)^{1/3}$ grows. Both large spectral parts have a connected tridiagonal support of rank $k$ on that block, so a permutation cannot produce the required small-rank blocks.

The target exponent in $k$ is $\max(\omega_0,\alpha+\beta)$. It is strictly below $2+\beta$. Even a constant support parameter in the stated base-chain and repeated dense-core estimates retains $\kappa k^2$. The filtered estimate has exponent $2+\beta+(1-\beta)(1/2+\delta)$. The baseline exponent $1+\alpha$ also exceeds the target. The matrix is nonsymmetric. This family therefore separates the stated sufficient regimes even after accounting for polynomial logarithmic factors. It has a simple triangular direct solve and gives no lower bound for the original problem.
