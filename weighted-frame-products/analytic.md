# Scope of the analytic verification

The file [FR09/Contraction.lean](FR09/Contraction.lean) works over real Euclidean spaces and complex scalars. Run `lake build FR09.Contraction` from this project. The namespace is FR09.Cert.

## What the kernel checks

* **norm_q**, **q_neg**, **q_secant** prove the Cayley identities and a global first-order remainder estimate by algebraic differences.
* **phase_admissible**, **phase_corr**, **corr_reflection** and **corr_zero** link the combined list of phases to the complementary autocorrelations. **frame_of_residual_zero** uses the equivalence from [Circulant.lean](FR09/Circulant.lean).
* **R_secant** and **system_secant** prove a dimension-independent bound for one complex shift and a bound for all packed equations. The linear part is an explicit finite sum.
* **zero_of_secant**, **zero_of_scaled_secant** and **zero_of_right_inverse** prove a complete-space contraction and its rescaled right-inverse specialization. **frame_of_right_inverse** applies the estimates directly to the frame problem.
* **grid_lower**, **jacobian_lower** and **right_inverse** derive a bounded right inverse from the residual of an approximate Gram factorization and a Frobenius error bound. **frame_of_gram_certificate** gives the ETF conclusion. **frame_of_grid** replaces the Frobenius test with an entrywise bound and grid size.
* **patch_exists**, **patch_distortion** and **patch_of_gram_certificate** give a bi-Lipschitz family of zeros in the free real parameters. Uniqueness in each specified slice follows by setting both kernel parameters equal in the distortion inequality.
* **cyclic_grid** specializes the implication to the canonical cyclic variables. **CheckTwo.grid_two** and **CheckThree.grid_three** instantiate this theorem with the two records from [base.txt](computation/data/base.txt). They check explicit rational anchors and the actual rounded Jacobian and triangular-factor entries against the exact inequalities. The proofs do not invoke the external code. The second record is a genuine contraction example with an approximate anchor.

## Semantics of the certificate

For a finite abelian group of size $d$, a Layout is a real linear expansion $E$ of the free increments into the two sequences. It is odd in the first sequence under negating the index and obeys $\|E\|\le\sqrt2$. A Readout selects shifts and real linear functionals of norm at most one. Its separation condition requires vanishing of those components to imply vanishing of all nonzero shifts of any conjugate-symmetric correlation. The number $n$ of components is at most $d$. These conditions are proved for the cyclic specialization. It uses $G=\mathbb Z/d\mathbb Z$ with $d>0$. The output index $j\ne0$ selects the real part if $j\le -j$ in residue order and otherwise the imaginary part at $-j$. The free variables are the strict representatives for $a$, followed by the nonzero indices for $b$. The phases at fixed positions stay at the supplied admissible anchor.

Let $s=\sqrt d$. Write $F$ for the packed correlations after the Cayley perturbation and $J$ for their linear term. A summand is
$$
 z_j\overline{z_{j+t}}\,q(X_j)q(-X_{j+t}),\qquad
 q(x)=\frac{1+ix}{1-ix}.
$$
The linear term of the last two factors is $2i(X_j-X_{j+t})$. Exact subtraction gives
$$
 |q(x)-q(u)-2i(x-u)|\le 2|x-u|(|x|+|u|).
$$
For two factors split the difference as $(a-c)b+(b-d)c$. The first error after subtracting the linear term is bounded by $2|x-u|(|x|+|u|+2|y|)$ for $a=q(x),c=q(u),b=q(-y)$. The other term has the corresponding bound with the roles exchanged and $u$ in place of $y$. Summing and applying Cauchy–Schwarz costs $8(\|X\|+\|Y\|)\|X-Y\|$ on the combined lists. Expansion contributes a factor of two and packing at most $d$ components contributes $s$. Thus
$$
 \|F(x)-F(y)-J(x-y)\|\le16s(\|x\|+\|y\|)\|x-y\|.
$$

The Gram test with real matrices $C,T$ requires
$$
 \left\|CC^\top-\tfrac{5d}{16}I-TT^\top\right\|_\infty\le d/32,\qquad
 \|C-J\|_F^2\le d/4096.
$$
The infinity norm is the maximum absolute row sum. Symmetry gives $\|C^\top y\|^2\ge(9d/32)\|y\|^2$ by applying $2|y_i y_j|\le y_i^2+y_j^2$. The kernel proof weakens $\sqrt{9/32}$ to $33/64$, then deducts $1/64$ using the Frobenius test. The result $\|J^\top y\|\ge(s/2)\|y\|$ yields a right inverse $P$ with $\|P\|\le2/s$ and range orthogonal to $\ker J$. It suffices to have entrywise error $1/S$ and $4096nm\le dS^2$ for $m$ free variables. The checker divides both integer matrices by $S=65536$ in this interpretation.

With $\|F(0)\|_\infty\le1/1024$, the map $x\mapsto x-F(Px)$ contracts the ball of radius $s/256$. For the family theorem take $z\in\ker J$ of norm at most $1/256$. On the smaller ball of radius $s/512$ the map $x\mapsto x-F(z+Px)$ is a self-map with Lipschitz bound $1/2$. Write $u=z+Px$ and $v=w+Py$ for two resulting zeros. The secant bound gives $\|x-y\|\le(s/4)\|u-v\|$. Thus $\|P(x-y)\|\le\|u-v\|/2$. Orthogonality sharpens the distortion estimate to
$$
 \|z-w\|\le\|u-v\|\le\sqrt{4/3}\,\|z-w\|.
$$

## Boundary of the check

The per-dimension verification beyond the two small rows above remains external to this Lean file. The integer program, ingestion of files, outward error analysis for rounding and implementation-level overflow bounds are documented in [computation/README.md](computation/README.md). The kernel takes exact inequalities on real matrices as inputs to the general theorem and checks concrete base rows by rational arithmetic. The proof does not assert existence of passing anchors in every dimension. Smooth parametrization, counting generating-pair dimensions after Fourier synthesis and the earlier square-coordinate certificates are outside this formalization.

The two-circulant formulation and numerical proof program are due to [Iverson, Jasper and Mixon](https://arxiv.org/abs/2410.17379). The signed chart uses the Cayley map from [Colbrook’s certificates](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/conference-proof.md). The fixed point argument uses Mathlib’s ContractingWith.exists_fixedPoint'.

## Further formal checks

The preceding description concerns the original contraction module. Additional results in the final project have the following scope.

* [Square](FR09/Square.lean) and [SquareCyclic](FR09/SquareCyclic.lean) prove the square contraction criterion, with $a+b\rho+16dK\rho^2<\rho$ and $b+32dK\rho<1$. Each free phase is fixed or takes one coordinate. The defect is stated pointwise on all vectors, which follows from the induced matrix norm bound. Injectivity of $MJ$ and finite dimensionality yield surjectivity of $M$ and then injectivity of $M$. The four historical input files are still external.
* [Orbit](orbits/README.md), [the skew-core product](pairs/README.md) and [the general odd-field product](cross/README.md) use deformations in a small number of real coordinates. Their $8+71+556$ concrete integer witnesses and the corresponding analytic implications are checked in Lean.
* [Reduced](FR09/Reduced.lean) changes the upper bound on the expansion norm to $\sqrt{2d}$. It requires the readings to separate zeros only along the indicated family of deformations. For $k>0$ readings the secant coefficient becomes $16d\sqrt{k}$, and the Gram scale becomes $h^2$ for an arbitrary $h>0$. This gives a solution within $h/(128d\sqrt{k})$. The general criterion is kernel-checked. The file-level application and optional free directions in [the arithmetic analysis](reduced/arithmetic.md) are conventional arguments.
* [Obstruction](FR09/Obstruction.lean) excludes just the simultaneous invariance under $1+d/p$ at an odd repeated prime. This is the reason to choose the smaller subgroup in the reduced search.

