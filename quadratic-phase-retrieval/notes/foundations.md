# Matrix foundations, small dimensions and sharp stability

The definitions and proofs in this note use the standard unrestricted Hermitian model. Stability introduces an **additional** requirement. Its sharp measurement count is a separate theorem and cannot serve as a lower bound for ordinary retrieval. The main Lean declarations below are in the `FR11` namespace except where indicated. From the project directory run `lake build FR11.GeneralAudit`. The module imports all the components listed here and prints axiom reports for the principal statements. All arguments are for every input, including zero.

## Core statements

* [Basic.lean](../lean/FR11/Basic.lean) defines `quad`, `Phase`, `Retrieves`, `Feasible`, and the natural infimum `minimum`. Self-adjointness is required by `Feasible`. The `quad` values remain in the scalar field, and `quad_selfAdjoint` proves that conjugation fixes them. The spaces are finite coordinate spaces over a Mathlib `RCLike` field. `lift_eq_iff_phase` says that $xx^*=yy^*$ exactly when $y$ is a phase multiple of $x$. Indeed equality of diagonal entries gives $|x_i|=|y_i|$. If $x\ne0$, choose $x_i\ne0$ and use column $i$ to find the common unit multiplier. The zero case follows from the diagonal. The converse uses $|\omega|^2=1$.
* For $L(X)_j=\operatorname{tr}(A_jX)$, one has $L(xx^*)_j=x^*A_jx$. Subtraction and the preceding equivalence give `retrieves_iff_kernel`, namely $\ker L\cap\{xx^*-yy^*\}=\{0\}$. [General.lean](../lean/FR11/General.lean) proves Hermitian symmetry and the rank bound two for this exact cone. Rank two with both nonzero eigenvalues positive or both negative is excluded.
* For real symmetric $A_j$, writing $B_j(u,v)=u^TA_jv$, one has $B_j(x+y,x-y)=q_j(x)-q_j(y)$ and $q_j(u+v)-q_j(u-v)=4B_j(u,v)$. These identities prove `retrieves_iff_nonsingular` in both directions, since real phases are $\pm1$. For any symmetric bilinear $B$, `matrices B` evaluates $B$ on every ordered pair of coordinate vectors. `matrices_apply` verifies its bilinear forms, and `feasible_of_bilinear` converts a proof of nonsingularity to feasibility.
* A concrete $d^2$-row family has rows $(1+i)E_{ji}+(1-i)E_{ij}$ for all $i,j$, with $i$ in the coefficients denoting the imaginary unit, interpreted as zero over the reals. Its trace pairings recover each Hermitian entry by combining the two orders of each pair. Thus the infimum is attained. Padding by zeros gives `feasible_iff`. Real linearization at a basis vector, restricting the first coordinate of the increment to be real, is injective by polarization and phase equivalence. Rank-nullity gives `lower_real` and `lower_complex`, respectively $d$ and $2d-1$. [GeneralOdd.lean](../lean/FR11/GeneralOdd.lean) improves the real bound to $d+1$ in odd dimensions $d>1$. If exactly $d$ forms worked, the determinant of $v\mapsto B(u,v)$ would give a nonvanishing odd function on a path from a basis vector to its negative avoiding zero.

## Small dimensions and explicit upper bounds

[GeneralSmall.lean](../lean/FR11/GeneralSmall.lean) gives `real_upper` ($2d-1$) and `real_even_upper` ($2d-2$ for even $d$). Use coefficient vectors of real polynomials of degree below $d$, or in the even case pair the two halves of a vector as complex coefficients of a polynomial of degree below $d/2$. Multiply the two polynomials. Reading the entire product, separating real and imaginary parts if necessary, is a symmetric nonsingular real bilinear map because polynomial rings over fields have no zero divisors. This is the familiar multiplication construction. The exact Lean results here are `real_one`, `complex_one`, `real_two` and `real_three`.

[GeneralPauli.lean](../lean/FR11/GeneralPauli.lean) gives the complex constructions. For a pair $(a,b)$ write
$$
 P(a,b)=(|a|^2-|b|^2,2\Re(a\bar b),2\Im(a\bar b)).
$$
In two dimensions take $P(a,b)$. In three dimensions append $|c|^2$ and the real and imaginary parts of $2a\bar c,2b\bar c$. In four dimensions take $P(a,b),P(c,d)$ and both real coordinates of each of
$$
 2(a\bar c-\bar b d),\qquad 2(a\bar d+\bar b c).
$$
All rows use entries in $\mathbb Z[i]$. For $H=xx^*-yy^*$, its principal $2\times2$ minors are $-|x_i y_j-x_j y_i|^2$. Equality of $P$ outputs makes the corresponding diagonal block scalar, forcing it to vanish. In dimension four both such blocks vanish. The cross block has determinant zero, since each within-pair alternating product vanishes. Its remaining equations make it of the form $\left(\begin{smallmatrix}z&w\\-\bar w&\bar z\end{smallmatrix}\right)$, so it also vanishes. The lower bound $2d-1$ is sharp in dimension two, yielding `Pauli.complex_two`.

[GeneralThree.lean](../lean/FR11/GeneralThree.lean) proves the lower bounds five over the reals and eight over the complexes by a continuous odd detector on Hermitian $3\times3$ matrices. Put $\sigma_2=((\operatorname{tr}H)^2-\operatorname{tr}(H^2))/2$. The detector is
$$
 \det H-(\operatorname{tr}H)\max(0,\sigma_2).
$$
If $\sigma_2>0$ its vanishing would force a pair of real eigenvalues to sum to zero by factoring the expression as the negative product of the three pair sums, which implies $\sigma_2\le0$. In the remaining case one eigenvalue is zero and the product of the other two is nonpositive. The spectral theorem then exhibits $H$ in the difference cone. A real kernel of dimension at least two would force a nonzero zero of the detector by connectedness of the punctured kernel. The real dimensions of the two Hermitian spaces are six and nine. The results are `Three.real_three_lower`, `Three.complex_three_lower` and `Three.complex_three`.

The four-dimensional lower bound uses the separate obstruction in [Four.lean](../lean/FR11/Four.lean). The reduction `Cart.frame_of_retrieves` in [GeneralFrame.lean](../lean/FR11/GeneralFrame.lean) starts from **any** nine Hermitian rows with retrieval. For $x=(z,0)$, $z\in\mathbb C^3\setminus\{0\}$, the real-linear map
$$
 y\longmapsto ((\Re(x^*A_jy))_{j=1}^9,\Im(x^* y))
$$
is injective. Indeed the first nine zero equations imply equal measurements on $x+y,x-y$, forcing $y$ to be a purely imaginary multiple of $x$. The last equation forces the multiple to vanish. The eight real columns depend smoothly on $z$ with the common phase action rotating the four coordinate pairs. [GeneralBoundary.lean](../lean/FR11/GeneralBoundary.lean) differentiates the normal orthogonality equations after completion. [GeneralChart.lean](../lean/FR11/GeneralChart.lean) supplies the periodic parameters and verifies all boundary conditions. These steps use no implicit topological nonembedding axiom.

The characterization and classical upper and lower bounds are standard results. See [Wang and Xu](https://arxiv.org/abs/1605.08034) and [Xu's review](https://arxiv.org/abs/1707.01205). No claim of priority for these measurement numbers is intended.

## Exact measurement complexity for a prescribed stability target

This theorem concerns the **complex** field. On the real Hilbert space of Hermitian $d\times d$ matrices use $\langle X,Y\rangle=\operatorname{tr}(XY)$, $\|X\|_F^2=\operatorname{tr}(X^2)$. Require the measurement operator $L$ to satisfy
$$
 \|LX\|_2^2\le\|X\|_F^2\quad(X=X^*),\qquad
 \|LH\|_2^2\ge c\|H\|_F^2\quad(H=xx^*-yy^*).
$$
Write $\nu_2(d)$ for the largest $k$ with $2^k\mid d$. For $d\ge3$ and $c=1-2/d$, the minimum number of rows under these two inequalities is
$$
 s(d)=
 \begin{cases}
 d^2-1,&d\text{ odd},\\
 d^2-2\nu_2(d)-2,&d\text{ even}.
 \end{cases}
$$
A realizing family has trace-orthonormal rows. This is `FR11.Stability.stable_retrieval_iff` and `saturated_ortho` in [GeneralSharp.lean](../lean/FR11/GeneralSharp.lean). The target is positive for $d\ge3$, so it implies unrestricted retrieval. For $d=2$ it is zero and the count without requiring retrieval is zero. In particular $s(4)=10$, and the ten tests in [GeneralPauli.lean](../lean/FR11/GeneralPauli.lean) after normalization attain both the unrestricted measurement count and the optimal gain among all ten-row contractions.

**Proof of the upper limit on gain and the rigidity statement.** If $m+1<d^2$, rank-nullity yields a nonzero traceless Hermitian $X\in\ker L$. Write its largest and smallest eigenvalues as $a>0>b$, and let $H$ keep just one copy each of $a,b$ in their eigendirections. Then $H$ is a difference of rank-one lifts and $\operatorname{tr}(XH)=\operatorname{tr}(H^2)=a^2+b^2$. For any $t\in\mathbb R$,
$$
 t^2c(a^2+b^2)\le \|L(X-tH)\|_2^2
 \le\|X\|_F^2+(t^2-2t)(a^2+b^2).
$$
Writing $\lambda_j$ for the eigenvalues, tracelessness gives
$$
 \frac d2(a^2+b^2)-\|X\|_F^2
 =\frac d2(a+b)^2+\sum_j(a-\lambda_j)(\lambda_j-b)\ge0.
$$
Set $t=d/2$. The result is $c\le 1-2/d$. At the target every summand on the right vanishes, so $X^2=a^2I$ for **every** nonzero traceless Hermitian kernel element. This argument is [GeneralOptimal.lean](../lean/FR11/GeneralOptimal.lean), theorems `universal_bound` and `scalar_square`.

**Divisibility and cardinality.** Let $r$ be the real dimension of that traceless kernel. Polarize the scalar-square identity. Choosing a trace-orthogonal basis and rescaling gives Hermitian matrices $G_i$ satisfying $G_i^2=I$ and $G_iG_j=-G_jG_i$ whenever $i\ne j$. Indeed $G_iG_j+G_jG_i$ is scalar and has trace zero. One such traceless involution forces $d$ even, since $(I+G_i)/2$ is idempotent of trace $d/2$. Thus $r=0$ in odd dimensions.

For $2k\le r$, the products $J_j=iG_{2j-1}G_{2j}$ are commuting involutions. Put $P_0=I$ and $P_j=(I+J_j)P_{j-1}/2$. These are idempotents. Conjugation by $G_{2j-1}$ commutes with $P_{j-1}$ and changes the sign of $J_j$, so $\operatorname{tr}(J_jP_{j-1})=0$. Hence $\operatorname{tr}P_k=d/2^k$ is an integer, proving $r\le 2\nu_2(d)+1$ for even $d$. Now $d^2\le m+1+r$ gives the claimed count. See [GeneralClifford.lean](../lean/FR11/GeneralClifford.lean) and [GeneralRigidity.lean](../lean/FR11/GeneralRigidity.lean), theorems `Involutions.divisor` and `Saturated.count`. This uses the standard divisibility phenomenon for complex Clifford modules. The proof here derives it directly by elementary trace operations.

**Matching construction.** For odd $d$ take an empty family of $G_i$. For even $d=2^k q$ with $q$ odd, start with the one-element family $I_q$ and repeat the following dimension doubling $k$ times. Replace the current family by
$$
 \begin{pmatrix}I&0\\0&-I\end{pmatrix},\quad
 \begin{pmatrix}0&I\\I&0\end{pmatrix},\quad
 \left(\begin{pmatrix}0&-iG_j\\ iG_j&0\end{pmatrix}\right)_j .
$$
Direct block multiplication proves the involution relations and Hermitian symmetry. The final $2k+1$ generator matrices are traceless. With $I$, they are pairwise trace orthogonal and each has squared norm $d$. Use any orthonormal basis of their orthogonal complement as the measurement rows. These constructions are [GeneralSpin.lean](../lean/FR11/GeneralSpin.lean) and [GeneralOrthogonal.lean](../lean/FR11/GeneralOrthogonal.lean). The latter proves a real Hilbert coordinate isometry $X\mapsto(\Re X_{ij}+\Im X_{ij})_{ij}$ and uses orthonormal basis extension. A deterministic implementation can project the ordered coordinate vectors onto the complement and apply Gram–Schmidt, skipping zeros.

For $H=xx^*-yy^*$ set $g_i=\operatorname{tr}(G_i H)$, $B=\sum_i g_i G_i$. Anticommutation gives $B^2=(\sum_i g_i^2)I=\operatorname{tr}(BH)I$. Set $K=xx^*+yy^*$, $D=2H-\operatorname{tr}(H)I$. Since $(xx^*)^2=\operatorname{tr}(xx^*)xx^*$ and similarly for $y$, one gets $DK+KD=2\operatorname{tr}(K)H$. Therefore
$$
 \begin{aligned}
 0&\le \|(D-B)x\|^2+\|(D-B)y\|^2\\
 &=\operatorname{tr}((D-B)^2K)\\
 &=\operatorname{tr}(K)\left(2\operatorname{tr}(H^2)-
 (\operatorname{tr}H)^2-\sum_i g_i^2\right).
 \end{aligned}
$$
The last equality follows by cyclicity of trace, applying the anticommutator identity with $D$ and $B$. For $(x,y)\ne(0,0)$ divide by the positive $\operatorname{tr}K$. Otherwise the desired bound holds directly. Thus the discarded squared energy $((\operatorname{tr}H)^2+\sum_i g_i^2)/d$ is at most $2\|H\|_F^2/d$. Parseval proves the two required inequalities. This sum-of-squares argument is [GeneralSOS.lean](../lean/FR11/GeneralSOS.lean) and the final assembly is [GeneralSharp.lean](../lean/FR11/GeneralSharp.lean). The proof of the result uses no external spectral computation or classification.

**Explicit dimension-four gain.** Divide the first six Pauli tests by $\sqrt2$ and the last four by two. The resulting rows are trace-orthonormal. For coordinates indexed from one, direct expansion gives
$$
 \|L(xx^*-yy^*)\|_2^2
 =\tfrac12\|xx^*-yy^*\|_F^2+
 |x_1y_2-x_2y_1+x_3y_4-x_4y_3|^2.
$$
The proof expands the difference from half the Frobenius energy into the negative of the two principal block minors and minus twice the real part of the cross-block determinant. Each minor factors into two alternating products. This is `normalized_identity` in [GeneralStability.lean](../lean/FR11/GeneralStability.lean), with optimality `normalized_optimal` in [GeneralOptimal.lean](../lean/FR11/GeneralOptimal.lean). It yields an inverse Lipschitz bound $\sqrt2$ from the measurements to the lifted matrix. The theorem concerns this Frobenius metric. A globally Lipschitz estimate for ordinary signal distance would conflict with quadratic scaling near zero.

## Inertia and scalable integer constructions

[GeneralInertia.lean](../lean/FR11/GeneralInertia.lean) proves `differenceCone_iff_inertia` over both fields. For a Hermitian $H$, its eigenvalues have at most one strictly positive and at most one strictly negative entry precisely when $H=xx^*-yy^*$. To prove necessity, transform to an eigenbasis and use the principal-minor identity given earlier. Distinct diagonal entries have nonpositive product. For sufficiency take the square roots of the positive and negative parts of the diagonal separately. Each of the resulting vectors is supported at most once, giving zero off-diagonal terms. Transform back by the eigenvector unitary. The resulting `retrieves_iff_inertia` puts the characterization directly into the kernel test.

[GeneralHankel.lean](../lean/FR11/GeneralHankel.lean) and [GeneralBlocks.lean](../lean/FR11/GeneralBlocks.lean) give Gaussian integer rows in arbitrary dimension $d\ge2$, with $4d-4$ measurements, and even dimension $d\ge4$, with $4d-6$ measurements. Their precise formulas and proofs are in [the anti-diagonal section](../sections/blocks.tex). The first construction sums anti-diagonals with weights $1$ and $\mathrm i(i-j)$, using the second only away from the endpoints. The lowest nonempty anti-diagonal of a nonzero kernel matrix would need three entries. Their rows and columns give an invertible triangular minor. In the second construction the pivot is a two-coordinate block, and a mixed $2\times2$ block has determinant zero once the pivot signals agree up to phase. The additional equations force this mixed block to have determinant $|z|^2+|w|^2$, so the mixed block vanishes. Induction on the block anti-diagonal propagates this to the entire lifted difference.

## Full gain profiles in the proved range

Complete proofs are in [the stability section](../sections/stability.tex). The formulas concern the squared gain, with the ambient contraction imposed. Write $N_{\mathbb R}=d(d+1)/2$, $N_{\mathbb C}=d^2$ and $k=\nu_2(d)$. Put $r_{\mathbb F}(d)=0$ for odd $d$. For even $d$ put $r_{\mathbb C}(d)=2k+1$ and
$$
 r_{\mathbb R}(d)=
 \begin{cases}
 2k+1,& k\equiv0\pmod4,\\
 2k,& k\equiv1\pmod4,\\
 2k-1,& k\equiv2,3\pmod4.
 \end{cases}
$$
The real analogue of `stable_retrieval_iff` is in [GeneralRealSharp.lean](../lean/FR11/GeneralRealSharp.lean), giving $N_{\mathbb R}-r_{\mathbb R}(d)-1$ at gain $1-2/d$ for $d\ge3$. The real divisibility correction comes from [GeneralRealPeriod.lean](../lean/FR11/GeneralRealPeriod.lean). In the complex argument for the idempotent $P_k$, conjugation followed by the product of the odd-indexed generators preserves its image. A real intertwiner $T$ with $T^2=-I$ would induce on that image a matrix $M$ satisfying $M\overline M=-I$, impossible in odd rank by determinants. The product of $k$ anticommuting generators has square $(-1)^{k(k-1)/2}I$. The case $k\equiv1\pmod4$ uses one additional generator. This gives the displayed real upper bound on the number of generators. [GeneralRealWords.lean](../lean/FR11/GeneralRealWords.lean) and [GeneralRealSystems.lean](../lean/FR11/GeneralRealSystems.lean) give explicit tensor words up to order sixteen, followed by a period-four recursion on the exponent. The classical matrix-space problem is discussed by [Adams, Lax and Phillips](https://doi.org/10.1090/S0002-9939-1965-0179183-6).

For either field let $p=\lfloor d/2\rfloor$ and $q=2p$, and suppose $d\ge2$. The largest squared gain on differences of lifts is
$$
 \begin{cases}
 1,&m\ge N_{\mathbb F},\\
 1-1/d,&m=N_{\mathbb F}-1,\\
 1-1/p,&N_{\mathbb F}-r_{\mathbb F}(q)-1\le m\le N_{\mathbb F}-2.
 \end{cases}
$$
The last expression bounds the gain from above also for fewer rows. A single lost direction gives the second bound by retaining a largest eigenvalue in absolute value. With two or more lost directions, connectedness of the punctured kernel yields a nonzero element with both strict sign counts at most $p$. Indeed the two corresponding closed sets cover the kernel, negation exchanges them and each meets the punctured kernel. Closedness uses the characteristic polynomial and a compact cube of normalized roots. Keeping one extreme eigenvalue of each sign, allowing a zero, controls at least $1/p$ of this element's Frobenius energy. The upper bound follows by testing $X-pH$ as in the earlier proof. For attainment discard the identity and generators in dimension $q$, extended by zeros to dimension $d$, and measure in their orthogonal complement. The leading block of a lifted difference is such a difference with no larger Frobenius norm. In dimension $d$ discarding the identity alone attains the second line by $(\operatorname{tr}H)^2\le\|H\|_F^2$ on the cone. The first line uses a complete orthonormal basis and zero padding.

The complex profile is `Stability.profile_optimal` in [GeneralTradeoff.lean](../lean/FR11/GeneralTradeoff.lean) and the real one is `RealStability.Lifted.profile_optimal` in [GeneralRealTradeoff.lean](../lean/FR11/GeneralRealTradeoff.lean). The two median arguments are [GeneralMedian.lean](../lean/FR11/GeneralMedian.lean) and [GeneralRealMedian.lean](../lean/FR11/GeneralRealMedian.lean). In the latter, complexifying a real symmetric matrix preserves its real eigenvalue counts by mapping the characteristic polynomial.

### Compactness and positivity for complex lifts

In [GeneralComplexCompact.lean](../lean/FR11/GeneralComplexCompact.lean), `Stability.stable_iff_retrieves` says that every retrieving family in any positive complex dimension has a positive squared gain. Intersect the Hermitian condition and the two closed inertia conditions with one eigenvalue of either strict sign allowed. This proves that the exact difference cone is closed. On its compact unit Frobenius section the continuous measurement energy attains a minimum, positive exactly when the kernel has trivial intersection with the cone. Positive real scalings preserve this cone. [GeneralComplexMaximum.lean](../lean/FR11/GeneralComplexMaximum.lean) proves `Stability.minimax`. The largest normalized squared gain exists for every measurement count, and is positive exactly when the count is feasible. The compact search over rows uses the same normalization argument as for real bilinear margins below.

## The real normalized minimax problem

For a symmetric ambient contraction set
$$
 \gamma(A)=\min_{\|u\|=\|v\|=1}\sum_j(u^\top A_jv)^2.
$$
In [GeneralCompact.lean](../lean/FR11/GeneralCompact.lean), `positive_margin` shows that every nonsingular family has a positive minimum, without any normalization hypothesis. The minimum exists by compactness and continuity. A zero minimum would yield a nonzero annihilating pair. Conversely any positive minimum proves nonsingularity by homogeneity. In [GeneralMaximum.lean](../lean/FR11/GeneralMaximum.lean), `RealStability.minimax` proves existence of the outer maximum and equivalence of its positivity with unrestricted feasibility. Contractivity implies each row has Frobenius norm at most one by testing the row itself. Joint constraints on rows and a claimed margin $0\le g\le1$ are closed, giving a compact parameter set with a zero witness. Rescale any family by $1/(1+\sum_j\|A_j\|_F^2)$ to satisfy the contraction without changing nonsingularity.

Polarization at $u=x+y,v=x-y$ converts the denominator $\|u\|^2\|v\|^2$ to $2\|H\|_F^2-(\operatorname{tr}H)^2$ for $H=xx^\top-yy^\top$. [GeneralBilinear.lean](../lean/FR11/GeneralBilinear.lean) proves that attaining margin $(1-2/d)/2$ requires exactly $N_{\mathbb R}-r_{\mathbb R}(d)-1$ rows for $d\ge3$. This is a count under an extra constraint. The maximum margin is $1/2$ once $m\ge N_{\mathbb R}-1$. For even $d$, throughout the remainder of the range $N_{\mathbb R}-r_{\mathbb R}(d)-1\le m\le N_{\mathbb R}-2$, the maximum equals $(1-2/d)/2$.

For odd $d\ge3$, [GeneralRealCompression.lean](../lean/FR11/GeneralRealCompression.lean) proves `RealStability.Middle.profile_optimal`. At $m=N_{\mathbb R}-2$ the maximum is $1/2-1/(d-1/(d-2))$. For $N_{\mathbb R}-r_{\mathbb R}(d-1)-1\le m\le N_{\mathbb R}-3$ it is $1/2-1/(d-1)$. The proof uses the continuous odd detector $\operatorname{tr}X-\lambda_{\max}(X)-\lambda_{\min}(X)$ on the punctured kernel or on its traceless part. At a zero, the middle $d-2$ eigenvalues have zero sum. Bounding their positive mass using the integer counts of the two signs yields the sharper odd-dimensional variance inequality. [GeneralOddMargin.lean](../lean/FR11/GeneralOddMargin.lean) tests a suitable weighted difference of the two extreme eigenlines. [GeneralOddOptimal.lean](../lean/FR11/GeneralOddOptimal.lean) proves attainment at two discarded dimensions by discarding the two diagonal block traces on blocks of sizes $(d+1)/2,(d-1)/2$. The gain proof uses an exact completed square. At three or more discarded dimensions in the stated interval the lifted construction suffices.

For $m\le N_{\mathbb R}-2$ and $d\ge3$, [GeneralDeficit.lean](../lean/FR11/GeneralDeficit.lean) proves
$$
 \gamma(A)\le\frac{m}{(d-1)(d+2)+4/(d-2)}.
$$
The unweighted average in [GeneralAverage.lean](../lean/FR11/GeneralAverage.lean) gives the denominator $(d-1)(d+2)$ by testing coordinate vectors and pairwise sums and differences. To sharpen it, diagonalize a traceless unit kernel element with eigenvalues $f_i$. The nonnegative excesses $E_{ij}=\sum_k((A_k)_{ii}-(A_k)_{jj})^2-4\gamma(A)$ for $i\ne j$ satisfy $\sum_{i\ne j}f_i f_j E_{ij}=4\gamma(A)$. Indeed both the trace and all row pairings with the kernel element vanish. Since $4f_i f_j\le(f_i+f_j)^2\le 2-4/d$ by Cauchy–Schwarz with the centered vector $e_i+e_j-(2/d)\mathbf1$, the total excess is at least $8d\gamma(A)/(d-2)$. This gives the displayed denominator. The respective upper bounds on the squared margin at $(d,m)=(7,11),(7,12),(8,12)$ are $55/274,30/137,9/53$. These bounds do not decide availability of a positive margin at eleven real rows in dimension seven.

## Exploratory computation in complex dimension eight

This was a separate, unsuccessful search for a 24-row construction. It does not affect any theorem or imply a lower bound. Let $J_a$ be complex skew-symmetric matrices. Consider the self-adjoint real-linear map on Hermitian matrices
$$
 T(H)=\sum_a J_a H^\top J_a^*.
$$
The transpose in this formula acts complex-linearly on all complex matrices, and the map preserves the Hermitian subspace. Indeed on matrix units its coefficients are $T_{ij,ba}=\sum_\ell(J_\ell)_{ia}\overline{(J_\ell)_{jb}}$, giving a Hermitian coefficient matrix by skew symmetry. Hermitian matrices form a real subspace whose complexification is the full space, so these complex eigenvalues coincide, with multiplicity, with those on the Hermitian subspace. For the exact difference cone, direct expansion and $x^*J_\ell\bar x=0$ give
$$
 \langle H,T(H)\rangle=-2\sum_\ell |x^*J_\ell\overline y|^2\le0
 \qquad(H=xx^*-yy^*).
$$
Thus, if the 25th eigenvalue in increasing order were strictly positive, measuring on the first 24 eigendirections would suffice. This sufficient condition only guided the experiment. No numerical candidate was used as a proof or accepted as a certificate.

The first program uses L-BFGS-B on the coefficients $X$ of the skew matrices in an orthonormal skew basis. It minimizes a logarithmic smooth approximation to the negative minimum of the last 40 eigenvalues after trace normalization of $XX^*$. The optional regularizer measures the squared Frobenius deviation of $\sum J_\ell J_\ell^*/\|X\|_F^2$ from $I/8$. The eigenvalue cut can be nonsmooth when the 24th and 25th eigenvalues coincide, and near-zero eigenvalues are sensitive to floating-point errors. The second program instead enumerates subsets of real skew tensor words at equal weights. Index tensor words by pairs of bit strings $v=(a,b)$ through $X^{a_i} Z^{b_i}$ on each factor, with $X$ the coordinate swap and $Z=\operatorname{diag}(1,-1)$. Write $q(v)=a\cdot b\bmod2$. Each word with $q(v)=1$ is skew. On the matrix word indexed by $w$ its summand in $T$ has eigenvalue $2q(v+w)-1$ by commutation and transpose. The enumeration always includes the first skew word and is restricted to the listed cardinalities.

The recorded environment used Python 3.15.2, NumPy 2.5.5 and SciPy 1.18.1. Copy the two Python blocks into `search_complex.py` and `search_words.py` respectively. From the project directory, the following commands also extract them automatically into a temporary directory.

```sh
out=$(mktemp -d)
python3 - "$out" <<'PYTHON'
import pathlib, sys
s = pathlib.Path('notes/foundations.md').read_text()
fence = chr(96) * 3
for name, text in zip(('search_complex.py','search_words.py'),s.split(fence+'python\n')[1:]):
    pathlib.Path(sys.argv[1],name).write_text(text.split(fence)[0])
PYTHON
export VECLIB_MAXIMUM_THREADS=1
python3 "$out/search_complex.py" --plain --steps 100 --rounds 24
python3 "$out/search_complex.py" --steps 80 --rounds 48
python3 "$out/search_complex.py" --real --steps 100 --rounds 48
python3 "$out/search_words.py" 3
```

The best 25th eigenvalue was approximately $-5.39\cdot10^{-17}$ in the unregularized run, $-5.35\cdot10^{-17}$ in the regularized run and $-1.71\cdot10^{-16}$ with real skew matrices. Such values are indistinguishable from zero at this precision. The best observed nonpositive counts over the discrete subsets were as follows.

| Subset size | Smallest observed nonpositive count | One subset of zero-based skew-word indices |
| --- | --- | --- |
| 3 | 36 | 0, 1, 2 |
| 5 | 38 | 0, 1, 2, 4, 13 |
| 7 | 38 | 0, 1, 2, 4, 5, 12, 21 |
| 9 | 41 | 0, 1, 2, 3, 4, 5, 12, 13, 20 |
| 11 | 41 | 0, 1, 2, 3, 4, 5, 6, 12, 13, 20, 21 |

### Spectral search

```python
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
import argparse

def basis(d):
    i,j=np.triu_indices(d,1)
    v=np.zeros((len(i),d,d))
    v[np.arange(len(i)),i,j]=1/np.sqrt(2)
    v[np.arange(len(i)),j,i]=-1/np.sqrt(2)
    return v.reshape(len(i),-1)

class Problem:
    def __init__(self,d,m,real=False):
        self.d,self.m,self.real=d,m,real
        self.V=basis(d)
        self.n=len(self.V)

    def curvature(self,X):
        B=self.V.T@X
        C=B@B.T.conj()
        return C.reshape((self.d,)*4).transpose(1,3,2,0).reshape(C.shape)
    def adjoint(self,P):
        C=P.reshape((self.d,)*4).transpose(3,0,2,1).reshape(P.shape)
        return self.V@C@self.V.T
    def obj(self,x,tau,gamma):
        X=x.reshape(self.n,-1) if self.real else x.reshape(-1,2).view(np.complex128).reshape(self.n,-1)
        tr=np.vdot(X,X).real
        t,e=np.linalg.eigh(self.curvature(X)/tr)
        tw=t[self.m:]
        ew=e[:,self.m:]
        f=logsumexp(-tw/tau)
        w=np.exp(-tw/tau-f)
        J=self.adjoint((ew*w)@ew.T.conj())
        g=(2/tr)*((w@tw)*X-J@X)
        if gamma==0:
            return tau*f,g.ravel().view(np.float64)
        d=self.d
        B=(self.V.T@X).reshape(d,-1)
        R=(B@B.T.conj()/tr)-np.eye(d)/d
        l=np.vdot(R,R).real
        g+=4*gamma/tr*(self.V@(R@B).reshape(d*d,-1)-l*X)
        return tau*f+gamma*l,g.ravel().view(np.float64)

    def search(self,X,steps=100,gm=1.0):
        x=X.ravel().view(np.float64)
        for tau in [0.01,0.003,0.0006,0.0001,0.00002,0.000003]:
            opt=minimize(self.obj,x,args=(tau,gm),jac=True,method='L-BFGS-B',
                        options=dict(maxiter=steps,maxls=30,ftol=1e-14,gtol=1e-10))
            x=opt.x/np.linalg.norm(opt.x)
        return x.reshape(X.shape) if self.real else x.view(np.complex128).reshape(X.shape)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--d',type=int,default=8)
    p.add_argument('--m',type=int,default=24)
    p.add_argument('--seed',type=int,default=3271)
    p.add_argument('--steps',type=int,default=120)
    p.add_argument('--rounds',type=int,default=12)
    p.add_argument('--out')
    p.add_argument('--real',action='store_true')
    p.add_argument('--plain',action='store_true')
    args=p.parse_args()
    prob=Problem(args.d,args.m,args.real)
    rng=np.random.default_rng(args.seed)
    best=-np.inf
    print(args)
    for i in range(args.rounds):
        rank=[2,3,4,5,6,7,8,10,12,15,20,prob.n][i%12]
        X=rng.normal(size=(prob.n,rank))
        if not args.real:
            X=X+1j*rng.normal(size=X.shape)
        gm=0.0 if args.plain else [0.3,3.,30.,0.03][(i//12)%4]
        X=prob.search(X,args.steps,gm)
        t=np.linalg.eigvalsh(prob.curvature(X))
        print(i,rank,t[args.m],t[args.m-2:args.m+2],flush=True)
        if t[args.m]>best:
            best=t[args.m]
            print('best',np.round(t,7),flush=True)
            if args.out: np.save(args.out,X)
    print('best',best)
if __name__=='__main__': main()

```

### Pauli word search

```python
import numpy as np
import itertools,sys

n=int(sys.argv[1])
d=1<<n
q=np.array([((i& (i>>n))&(d-1)).bit_count()%2 for i in range(d*d)])
V,=np.where(q==1)
B=np.array([[2*q[v^w]-1 for v in V] for w in range(d*d)])
N=len(V);M=d*d
print(n,d,N,M,flush=True)
# fixed subset equal-weight first
for k in [3,5,7,9,11]:
 best=M;bestV=[]
 for i in itertools.combinations(range(1,N),k-1):
    ii=[0]+list(i)
    vals=B[:,ii].sum(axis=1)
    c=np.sum(vals<=0)
    if c<best:
        best=c;bestV=ii
        if c<=24: print('found',ii,V[ii],vals,flush=True);sys.exit(0)
 print('k',k,'best',best,bestV,flush=True)

```

## Scope and AI assistance

The numerical appendix documents an exploratory search. Theorems in the preceding sections are checked by Lean. The sharp stability and minimax results refer to the normalization stated in this note. The ordinary FR-11 problem in all dimensions remains open. These proofs and this note were produced with GPT-6 through OpenAI Codex. The work claims no priority for the classical constructions, the standard equivalences or the classical Clifford divisibility facts.
