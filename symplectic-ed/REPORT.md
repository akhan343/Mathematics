# Proposed SP-03 update for OpenProblemsInNLA

**Proposed status — solution claimed for the displayed conjecture, pending review.** The general problem of finding a simple closed formula remains open. This document has not been sent to the repository.

The [Lean proof](lean/SP03/SymExact.lean) gives $D_4=31\,392$ for the
ordinary bilinear Frobenius form and the standard symplectic group.
The proposed formula gives $2^{16}+2^7=65\,664$. The first four
generic degrees are $4,24,544,31\,392$.

The [paper](symplectic.pdf) combines a [diagonal lower bound](symplectic.pdf#page=173)
with an [upper bound](symplectic.pdf#page=181) from a symmetric family
with ten independent parameters. Its critical algebra
has length $2176+8j$, where $j$ is the dimension of a joint eigenspace.
A [marked affine certificate](SYM_RANK.md) bounds the corresponding
dimension over $\mathbb F_{1009}$ by $3423+220+9=3652$. The
[trace law](SYM_TRACE.md) and [projective exclusion](SYM_POWER.md)
transfer the bound. Equality follows from the lower bound of 30,976
regular diagonal points and 416 poles on one deformation.

The [formal statement](lean/SP03/SymExact.lean) uses a nonempty
principal open in the full space of complex eight-by-eight matrices.
The proof also gives $q_3=14\,608$ and equation (14.6). The
[axiom audit](logs/axioms.txt) checks the dependencies. Finiteness
of the full diagonal fiber is a separate issue. Independent review
of the statement and proof is welcome.

## Independent lower bound by diagonal specialization

The [simultaneous branch calculation](symplectic.pdf#page=144) constructs at least 416 escaping critical matrices on one ray. The [additional free-orbit certificate](logs/diagonal-free.txt) raises the regular diagonal count to at least 30,976. These contributions give $D_4\ge31{,}392$ without assuming finiteness of the diagonal fiber. A [deformation through a prescribed point](symplectic.pdf#page=155) would add a bounded solution if that point were singular. Hence equality would require a finite, reduced fiber with loss 416 and joint character dimension 750. [Section 22](symplectic.pdf#page=157) now supplies the global upper bound and concludes [case thirteen](CASES.md).

[Section 24](symplectic.pdf#page=173) gives the formal lower-bound proof. The [deformation theorem](lean/SP03/JetDeformation.lean) allows any higher coefficients when the first perturbation and diagonal are jointly independent. Under the two numerical case equations [Lean forces index 13](logs/equation14.txt#L2766). An upper bound of 31,393 would prove the exact generic degree and (14.6) by parity. For the full diagonal statement this proof also needs finiteness, since a deformation through a specified singular point may have a constrained first coefficient.

[Theorem 24.4](symplectic.pdf#page=177) replaces the finiteness input by a [projective condition](lean/SP03/ConeCriterion.lean). The conditional transfer of the whole multiset of pole orders has a Lean proof. [Proposition 24.5](symplectic.pdf#page=179) gives the conventional [graded calculation and lifting argument](CONE.md) for that condition. Its [rank verification](logs/cone-ranks.txt) is external to Lean. The [symmetric calculation](lean/SP03/SymExact.lean) supplies the generic upper estimate.

For the degree lower bound alone, [Theorem 23.8](symplectic.pdf#page=171) reduces the 160 simultaneous leading terms to seven individual examples. The diagonal is fixed. The velocity for each test may be chosen independently over the stated field. One moving intersection suffices because [a field automorphism interchanges the two roots](lean/SP03/FlowRayAux.lean). The [partial sum theorem](lean/SP03/FlowRayPartial.lean) assigns 48 poles per mark, 64 per ordinary stationary test, 128 for trace zero and 16 for the moving test. [Theorem 23.9](symplectic.pdf#page=172) excludes truncation below degree 12 in the scaled series. These statements have Lean proofs. The new proof uses the marked and moving examples and counts the other two families by their distinct chart coordinates. The independent [residue calculation](logs/jet-angles.txt) checks all four types.

## Case thirteen

[Section 23](symplectic.pdf#page=165) independently verifies 30,976 regular diagonal points and excludes indices 14 through 16. Section 24 excludes the first twelve. The [new algebraic criterion](lean/SP03/FlowModuli.lean) replaces a full regular list by one point of the generic Stein equations modulo a degree-31,392 polynomial. Another version uses one point each for the two compressed central systems with weighted modulus degree 29,232. These are exact equivalences. We do not yet have the required residues.

[Theorem 22.1](symplectic.pdf#page=157) uses scalar localization and the Newton polyhedron of the original quadratic form. A capacity calculation gives the two bundle values 1056 and −3984. The signed extension formula then gives the central counts 6816 and 15600. This proves the generic count in the written argument without a diagonal finiteness hypothesis. Equality exhausts the regular and escaping branches, and the singular-point test forces the full quotient length 30,976. The joint character dimension is 750 and the loss is 416.

Lean checks the [abstract contraction rule](lean/SP03/CaseFlowSum.lean) and the consequences [from explicit inputs](lean/SP03/CaseFlowThirteen.lean). The comparisons between the global geometric indices and the leading coefficients are still hypotheses. The [independent arithmetic](logs/case-flow.txt) and [small cone tests](logs/case-cones.txt) are separate checks. The proposed resolution awaits independent review.

## Mathematical claim

Write $S_{m,r}$ for the rank $r$ matrices with both row and column spaces isotropic for the alternating form, and $Q$ for the fixed Frobenius isotropic quadric. For every positive $m$ the proposed degree identity is

$$
 D_m = 2^m +(-1)^{m-1}
 \chi_c(\mathbb P S_{m,m}\setminus(Q\cup H))
$$

for a general hyperplane $H$. The proof first specializes the family $s\,\mathrm{Sp}_{2m}$, keeping the data independent. A radial tangent approximation in the valuation ring and differentiation in the data exclude poles. At a rank $r$ point a local product chart leaves $s\,\mathrm{Sp}_{2(m-r)}$ transverse to the stratum. Its limiting linear functional produces $2^{m-r}$ simple lifts. The Euler obstruction formula for projective Euclidean distance degree then gives a binomial cancellation. These arguments establish completeness in the written proof.

For every $m\ge 2$, Section 11 evaluates the rank-two intersection by summing the mixed charts and projecting the weights with Lagrange interpolation. The resulting formula for the number of rank-two limits is $2m(m-1)(8m^2-20m+17)/3$. The [symbolic calculation](code/two.py) uses exact rational identities. A [second test](logs/two.txt) evaluates the individual signed planes for ambient ranks two through eight.

## An algebraic reduction checked in Lean

[Theorem 9.16](symplectic.pdf#page=41) gives separate ordinary quotient algebras over the rational function field in the data. On the rank-$r$ stratum the variables are two $r$ by $r$ matrices and one reciprocal. A $4mr$ by $4mr$ linear system recovers the rectangular factors. A determinant calculation on the central incidence justifies the solve at every generic point. The [dual-number argument](lean/SP03/GaugeJet.lean) rules out infinitesimal roots with fixed data. The [symbolic quotient](lean/SP03/GaugePrimitive.lean) is a field generated by a quadratic polynomial in the matrix variables.

[Corollary 12.14](lean/SP03/PlaneConsequences.lean) proves that the nine-variable quotient has dimension **520** by the exact two-plane degree. The two missing rank-four dimensions concern square systems in **19 and 33 variables**. [Corollary 9.17](lean/SP03/GaugeCertificate.lean) gives a modular test for a complete count. The lower-dimensional presentation still has high-degree equations. We have no verified dimensions for the last two systems. The [integer replay](logs/frames.txt) verifies each construction on individual examples. [Corollary 9.18](lean/SP03/GaugeTail.lean) shows that the contribution of any fixed finite set of limiting ranks, divided by $D_m$, tends to zero.

## A verified count on four coordinate pairs

[Theorems 12.1 and 12.2](symplectic.pdf#page=61) give separate unconditional bounds. At independent full data a rank-$r$ central matrix has exactly $2^r r!$ normalized frame representations. The [formal count and elimination bound](lean/SP03/SliceCount.lean) give $2^r r! E_{m,r}\le (8mr)^{r^2}$.

At independent diagonal data consider $Z=AB^\top$ with $A^\top A=I_2$, $B^\top B$ diagonal with distinct nonzero entries, and a nonzero row of $Z$ in at least four different coordinate pairs. The [exact count of this class](lean/SP03/FourCentres.lean) is $128\binom m4$. The proof checks all 64 normalized solutions for each orientation and rules out extra solutions on that support. [Theorem 12.4](lean/SP03/PlaneBound.lean) adds two more families. A second normalization admits repeated Gram eigenvalues at specialization. The kernel checks [12 and 80 modular points](certificates/planes.json) over $\mathbb F_{103^2}$, including all 2,848 Jacobian preimages. Lifting on each support, extending by zero and perturbing the three lists simultaneously gives

$$
12\binom m2+80\binom m3+128\binom m4\ \le E_{m,2}\ \le8192m^4.
$$

The bound $E_{4,2}\ge520$ is sharp by Theorem 12.13 below. The block inequality at $3+1$ gives $E_{4,3}\ge D_3-32\ge512$. The [resulting lower bound](lean/SP03/PacketBound.lean) for the discriminant order is 7,952. The [independent replay](logs/planes.txt) checks the finite tables separately. These results and the root archive leave the proposed generic rank-four total open in Lean.

## Exact two-plane contribution in Lean

The [diagonal decomposition](lean/SP03/PlaneDecomposition.lean) removes the spectral restriction in the four-pair count. At an independent diagonal the entire rank-two fiber consists of 12 matrices per two-pair support, one copy per three-pair support of a fixed set $\mathcal T$ on six coordinates, and $128\binom m4$ matrices using at least four pairs. The argument allows arbitrary Gram matrices, including singular ones. The kernel checks a bijection even before $\mathcal T$ is known to be finite.

The [local count](lean/SP03/PlaneCount.lean) is exact in disjoint neighborhoods of the listed points for every sufficiently close datum. A [closed condition on the residual](lean/SP03/PlaneDiagonal.lean) excludes finite limits of smaller rank. At $m=4$, `last_triple` proves $E_{4,2}=520$ if and only if $\#\mathcal T=80$ and there is a single compact set containing all rank-two centers for arbitrarily close independent full data. [Theorem 12.11](lean/SP03/PlaneProper.lean) proves the compactness assertion in **all** ambient ranks. For a formal branch tending to a diagonal datum, an unbounded rank-two matrix would have a rank-two leading term with zero Gram matrices, involving at least four pairs. A homogeneous minor relation recovers two symmetric parameters whose product is scalar. The four-pair cofactor calculation contradicts this. [Descent and Cauchy bounds](lean/SP03/PlaneTransfer.lean) then give the compact set for a full family of independent data.

Consequently the [kernel-checked equivalence](lean/SP03/PlaneProper.lean) is $E_{4,2}=520\iff E_{3,2}=116\iff\#\mathcal T=80$. The same reduction holds for equality in the two-plane bound in every ambient rank at least three. The proof of the upper bound of 80 follows below.

[Theorem 12.12](lean/SP03/PlaneFinite.lean) proves that the entire rank-at-most-two diagonal fiber is finite. If one coordinate took infinitely many values, the [sequence argument](lean/SP03/PlaneFibre.lean) would yield a central matrix with a coordinate transcendental over the diagonal entries. Sending that coordinate to a pole while keeping the datum constant contradicts Theorem 12.11. Thus the count at the rank-four diagonal for limiting rank two is exactly $200+4\#\mathcal T$ and $\#\mathcal T\ge80$. The theorem counts distinct matrices, with no assumption on their multiplicities.

[Theorem 12.13](symplectic.pdf#page=74) completes the count. With distinct eigenvalues, a [cell identity](lean/SP03/TrioDefect.lean) forces $s^2=uvt^2$. Factoring the three determinants yields a signed linear system. The remaining squared amplitudes solve a Vandermonde system. There are at most 512 ordered frames with eight per matrix. The [classification](lean/SP03/TrioSplit.lean) excludes every singular case and forces the Gram product to be scalar at a repeated eigenvalue. In this case the [three row norms](lean/SP03/TrioMass.lean) and a [triangle identity](lean/SP03/TrioTriangle.lean) bound the number of aligned frames by 32 with at least two per matrix. Both bounds are attained because the total was already at least 80. Thus the exact split is [64 and 16](lean/SP03/TrioUpper.lean).

Lean proves the [generic degree and the principal-open statement](lean/SP03/PlaneDegree.lean) in every ambient rank. The rank-four two-plane contribution is exactly $4\cdot520=2080$. The [verified bounds](lean/SP03/PacketBound.lean) are now $E_{4,3}\ge512$ and $E_{4,4}\ge560$. The two remaining contributions require separate proofs.

The theorem [weak_four](lean/SP03/PlaneConsequences.lean) gives a test with reduced requirements. Two solutions over the symbolic data field modulo polynomials of degrees 6,816 and 15,600 would imply the upper bound 31,392. A proper divisor of either degree would lower that bound to at most 24,576. Therefore a lower bound above 24,576 would suffice for equality given the residue solutions. The external archive clears that lower threshold. No such symbolic solutions have been produced, and the archive is not checked in Lean.

## An exact sparse specialization

[Theorem 13.1](symplectic.pdf#page=78) gives a second route to completeness. The [Lean proof](lean/SP03/SparseDegree.lean) permits setting 48 of the 64 rank-four data entries to zero simultaneously. Keep the diagonal and the two full pair blocks $(4,1),(4,2)$ with independent coefficients. The generic degree equals the vector space dimension of the resulting square quadratic quotient over a rational function field in 16 parameters. This identity counts multiplicity even if specialized roots merge. At rank three the analogous theorem needs only six diagonal parameters.

The [finite tests](lean/SP03/SparseRanks.lean) distinguish an upper bound from exactness by the degrees of the multiples used to justify the relations. An upper bound below 65,664 would suffice for a counterexample. The [exported systems and rational checks](logs/sparse.txt) do not yet give such an upper bound. The [rank-two calculation](code/check_sparse.py) checks a concrete multiplication table and its spanning set at the diagonal $(1,2,3,4)$ outside Lean.

[Propositions 13.5 and 13.6](symplectic.pdf#page=81) reduce the rank-four calculation to 32 variables while retaining all 64 equations. The [algebra isomorphism](lean/SP03/OrbitLength.lean) and the [rank and recycling tests](lean/SP03/OrbitScores.lean) are proved in Lean. [Proposition 13.8](symplectic.pdf#page=83) uses two external programs to bound the dimensions represented through degrees four and five by 15,195 and 48,028. The [verified transfer rule](lean/SP03/OrbitMinor.lean) still requires two lifted minor certificates. The numerical inputs to this rule have only been checked [externally](logs/filtered.txt). The earlier root lower certificate rules out spanning by quartics. The dimension left over after degree five remains unknown.

### Reducing the parameter count further

[Theorem 13.9](symplectic.pdf#page=84) gives a [fourteen-parameter quotient](lean/SP03/ThinDegree.lean) via local constraints in paired coordinates. [Theorem 13.10](symplectic.pdf#page=86) reduces the number to **ten**. The retained positions are the diagonal and the first two entries of the fourth row in ordinary one-based matrix indices. Lean proves [the exact generic length identity](lean/SP03/CutVerified.lean) with no assumptions on the boundary or on a solver. The quotient still uses 64 quadrics in 32 variables. The [rank criterion](lean/SP03/CutScores.lean) gives the specific missing arithmetic for the proposed generic count.

The [kernel-checked certificate](lean/SP03/MarkIdeal.lean) proves fourth-power membership in a homogeneous ideal modulo 1009. The [transfer](lean/SP03/CutTransfer.lean) excludes escaping directions for this specialization. The diagonal matrix used in the certificate is a boundary witness. No numerical affine count at that matrix is used. The [two external computations](logs/projective.txt) and [kernel replay](logs/mark-replay.txt) are reproducible.

### A rank test after separating the fixed matrices

[Theorem 13.12](symplectic.pdf#page=91) proves exactly 2,176 regular fixed points on the ten-entry family, under the simultaneous sign change on the third coordinate pair. The [Lean theorem](lean/SP03/OddDegree.lean) gives $D_4=2176+2q_3$ with multiplicities off the fixed locus. The number $q_3$ is the dimension of the odd eigenspace of the critical algebra. [Theorem 13.13](symplectic.pdf#page=92) gives a [terminating rank test](lean/SP03/OddFour.lean) for this number. The proposed counterexample requires 14,608, compared with 31,744 for the conjecture. Neither number is certified by this test. At the second multiplier cutoff, the [symbolic calculation](logs/odd-scores.txt) and [second verification](code/odd_syzygy.py) both give rank 62,714 for 67,224 equation multiples. The [transfer implication](lean/SP03/OddTransfer.lean) is verified in Lean with the numerical ranks as hypotheses. This is a truncated rank, which does not give the total degree.

[Theorem 13.14](symplectic.pdf#page=95) extends this to a [recurrence in all ranks](lean/SP03/OddAll.lean) using two full independent data blocks of symplectic ranks $1,n$. The correction in $D_{n+1}=4D_n+2q_n$ is the analogous odd dimension. The proposed pattern holds exactly when $q_n=2^{n^2+1}(2^{2n-1}-1)$ for all $n\ge1$. Its first two values are 4 and 224.

## The rank-four odd dimension

[Theorem 14.3](symplectic.pdf#page=101) gives a geometric derivation of **14,608**. [Proposition 14.1](symplectic.pdf#page=96) counts the fixed pairs of extended planes in each clean zero locus of a logarithmic differential. The resulting signed counts are $I_3=E_{4,3}-5760$ and $I_4=2E_{4,3}-E_{4,4}-2016$. [Lean proves](lean/SP03/FlagMeasure.lean) the identity $2q_3=21{,}008+4I_3-I_4$ for the fixed subspaces.

[Lemma 14.2](symplectic.pdf#page=99) combines the interleavings by partial fractions. [Theorem 14.4](symplectic.pdf#page=102) has a [Lean proof](lean/SP03/PackLimits.lean) of both complex limits, $1{,}056$ and $-3{,}984$. The kernel checks 664 grids with coefficient bounds and proves cancellation of all possible poles. The limit of the difference is $8{,}208$. A [rational series implementation](code/check_merges.py) gives the same result. See the [integer](logs/packed-limits.txt) and [rational](logs/merges.txt) runs.

[Equation (14.6)](symplectic.pdf#page=101) identifies this limit with $4I_3-I_4$. The written proof uses the logarithmic top Chern number and the integrated class of (5.3) to compare the two counts. Lean checks the [simple zeros on each extension locus](lean/SP03/FlagZeros.lean) and the [determinant-ratio formula](lean/SP03/FlagCotangent.lean) of [Proposition 14.5](symplectic.pdf#page=103) in arbitrary rank. The global comparison remains a hypothesis `Integral v` in [MergeJoint.lean](lean/SP03/MergeJoint.lean). With algebraically independent data it is [equivalent](lean/SP03/PackComparison.lean) to $D_4=31{,}392$, or $q_3=14{,}608$. Independent review should focus on the class calculation and its identification with the path sum.

## Local comparison and diagonal specialization

[Section 18](symplectic.pdf#page=120) analyzes both sides of the remaining verification problem. On the geometric side Lean now checks the [kernel and cokernel](lean/SP03/GeoBridgeExcess.lean) of the projective logarithmic Hessian, its [nullity](lean/SP03/GeoBridgeNullity.lean) and the [sign of a perturbation](lean/SP03/GeoBridgePerturb.lean). This is a local calculation at each zero. Identifying the resulting sum with the global integral in (14.6) remains outside the formal proof.

On the algebraic side, let $A$ be the critical algebra at a rank-four independent diagonal. The [unconditional count](lean/SP03/FourSplitCount.lean) on the union of all proper paired cuts is 7,360 simple points. [Theorem 18.7](symplectic.pdf#page=126) holds whenever the diagonal fiber is finite. If $c$ is the dimension in the product character of the paired signs and the negative transpose eigenspace, then

$$
 \dim A=6976+16c,\qquad q_3=2400+8c+\tfrac12(D_4-\dim A).
$$

The [Lean proof](lean/SP03/FourSplitSixteen.lean) retains the nonnegative even loss under specialization. [Theorem 20.1](symplectic.pdf#page=137) disproves the no-escape condition at independent diagonal data in rank four. Lean rules out [signed-transpose invariant leading terms](lean/SP03/JointBridgeEscape.lean) but also exhibits [eight conics](lean/SP03/AlgBridgeProjective.lean) of candidate leading terms in the eigenvalue cases.

The [signed-transpose experiment](logs/joint-affine.txt) proves length 2,784 for the symmetric sector at the test diagonal over the algebraic closure of $\mathbb F_{1009}$ by matching a spanning bound with [exact separated residue points](certificates/joint_affine.json). The [independent verifier](code/check_joint_affine.py) tests the full ambient Jacobian. The lifting and incidence argument in [Proposition 18.5](symplectic.pdf#page=124) gives at least 17,344 distinct regular points in the signed-transpose union at independent complex diagonal data. This is an external calculation for a restricted locus and does not improve the larger lower bound from the separate balls.

A separate [certificate of nonsplit regular points](certificates/diagonal-orbits.npz) at an exactly specified dyadic diagonal gives 12,448 points outside all signed fixed sets and all proper cuts. The [exact checker](code/check_diagonal_orbits.py) uses coordinate separation under signs and transposition. At an independent diagonal, transport across stabilizer classes raises this term to 12,512. Combining the disjoint sets gives **at least 30,880 regular points** at every independent diagonal, as explained in [Proposition 18.8](symplectic.pdf#page=127). This result is external to Lean. It implies $c\ge1494$ if the full diagonal fiber is finite.

## A refinement by the mirror and by transposition

At the independent diagonal the order-32 action gives two distinct ways to measure the missing contribution. The [joint eigenspace argument](lean/SP03/FourSplitThirtyTwo.lean) proves $c=2b_*$ under the same finite-fiber hypothesis as Theorem 18.7. Here $b_*$ is the dimension with the paired product character and negative transpose and mirror eigenvalues. Thus (14.6) is equivalent to $32b_*+\lambda=24416$. The [explicit quadratic deformation](lean/SP03/DiagPoleEscape.lean) disproves that integrality. With no extra finiteness hypothesis, [the verified bound](lean/SP03/DiagPoleLoss.lean) shows that $b_*\ge763$ would force $D_4\ge31\,394$.

For finite diagonal fiber, [Theorem 20.2](symplectic.pdf#page=139) identifies the full quotient length with the number of bounded lifts at independent Hahn data. Any pole can be preserved in an independent perturbation. Hence $\lambda\ge2$ and the proposed degree requires $b_*+k=763$ with $\lambda=32k$ and $k\ge1$. The [multiplicity calculation](lean/SP03/DiagSectorCorrection.lean) gives $D_4-R=32r+\lambda$, where $32r$ is the full dimension of the kernel of evaluation at regular points. Together with the four external orbit bounds, the target requires $747+r\le b_*\le762$ and $1\le k\le16$. Neither the exact correction nor finiteness has been established.

[Theorem 20.7](symplectic.pdf#page=142) realizes all sixteen one-mark eigenlines with separately chosen perturbations. Counting them together would require a shared deformation. The [ray theorem](lean/SP03/DiagLossInitial.lean) gives an exact test using a single straight perturbation independent of the diagonal.

The [regular point formula](lean/SP03/FourSplitFullCensus.lean) needs no hypothesis on the rest of the fiber. With $U,V,W,Z$ the four orbit counts of [Proposition 19.4](symplectic.pdf#page=131) and $\delta=D_4-R$, the relation for this count is

$$
\delta+32\bigl(16(U-8)+8(V-27)+4(W-20)+(Z-311)\bigr)=512.
$$

The Lean theorem takes the four lower bounds as inputs. The [independent prime-field calculation](logs/mirror-route.txt) gives a second proof of $W\ge20$ by lifting. [MirrorRouteFlip](lean/SP03/MirrorRouteFlip.lean) proves finiteness and equicardinality for all eight opposite-sign fixed sets. In [Proposition 19.5](symplectic.pdf#page=133) the graded tests require a boundary lower bound of 1,297 in degree eight for the mirror sector and 1,656 in degree seven for the symmetric sector. The [exact computations](logs/hilbert-boundary.txt) give upper bounds. The [symmetric count and comparison](lean/SP03/SymExact.lean) give $(U,V,W,Z)=(8,27,20,314)$ and $\delta=416$, so $\delta+32(Z-311)=512$.

At a moving datum $D+s^pV+\cdots$ with jointly independent diagonal and perturbation, the [pole test](lean/SP03/BoundaryRouteContact.lean) cuts the eight conics in 16 candidate directions for exponent $-p$. It does not count the branches above them. The [geometric calculation](lean/SP03/GlobalRoute.lean) now constructs the actual differential on compatible presentations and verifies its local determinant sign at a field zero. The symmetric proof verifies the signed integral comparison independently.

## A scalar parameter and a fixed distance level

[Theorem 15.1](symplectic.pdf#page=104) proves that the entire punctured line $zU$ in an independent direction has [finite critical scheme length $D_m$](lean/SP03/RayFiber.lean). The critical-value polynomial is polynomial in $z^2$ with its highest homogeneous part determined by the initial polynomial at infinity. For an independent intercept $t$, [Theorem 15.4](symplectic.pdf#page=106) counts exactly $2D_m$ pairs $(z,X)$ with $X$ critical at $zU$ and $q(X-zU)=t$. Replacing the level by $t+q(U-Z)z^2$ for a rank-$r$ center $Z$ [lowers the count](lean/SP03/RayComplex.lean) by $2^{m-r}$ when $r<m$ and by two when $r=m$.

Eliminating $z$ at the zero center gives the [rational objective](lean/SP03/RayRatio.lean) $\ell_U(X)/(q(X)-t)$. Its critical count is $2D_m-2^m$. The [rank-four comparison](lean/SP03/RayComparison.lean) makes (14.6) equivalent to 62,768 such matrices, with the level and the data entries jointly independent over $\mathbb Q$. The verified equivalence and the [exact degree](lean/SP03/SymExact.lean) imply this count.

## A prescribed Stein coordinate

[Theorem 2.1](symplectic.pdf#page=5) and [Corollary 2.2](symplectic.pdf#page=7) are checked in Lean. Over normalized independent $b,c,d$, the Stein equations reduce to $m^2$ numerator equations and one reciprocal equation. The quotient over $\mathbb Q(b,c,d)$ is a field of dimension $D_m$. Equivalently $D_m$ is the [field index](lean/SP03/SteinDegree.lean) of the substitution $d=\Psi_{b,c}(C)$. Every fixed diagonal entry $C_{ii}$ [separates the fiber](lean/SP03/SteinSeparate.lean). Its [minimal polynomial](lean/SP03/SteinPrimitive.lean) therefore has degree precisely $D_m$.

At rank four this gives a single certificate target with 17 coordinates over 48 independent parameters. The [modular test](lean/SP03/SteinCertificate.lean) would disprove the prediction using a degree-31,392 modulus and one solution. A coordinate equal to the residue class of $t$ would also prove equality with 31,392. Neither witness has been obtained in rank four. The [exact rank-two test](logs/diagonal.txt) verifies 24 simple points at a fixed rational split datum by separate polynomial arithmetic.

## Computation

Two evaluators of the intersection formula in Section 6 give the rank-four bundle characteristics $8,-280,1056,-3984$. Inverting the extension multiplicities gives $C_{4,4}=-31376$. The primary code works modulo three primes of product greater than $2^{64}$, an upper bound from the original 64 quadrics. It reduces rational fixed-point summands with invertible denominators. A second implementation uses a fourth prime and a different chart construction. Theorem 6.2 gives a finite combinatorial expression in every rank, with [rational reference code](code/general.py). Its inverse coefficients have exponential series in the squared factorial basis given by $1/(\sum_{j\ge0}4^jt^j/(j!)^2)$.

At zero data, [Theorem 15.6](symplectic.pdf#page=108) and [its formal proof](lean/SP03/SmallCensus.lean) count bounded branches by a stationary system over $\mathbb C$. In rank four each extreme gives 16, and rank-one poles are excluded. With $b_j$ counting finite branches of level $8-4j$ and $p_r$ counting poles of leading rank $r$, Lean [reduces (14.6)](lean/SP03/SmallHalf.lean) to $b_1+(b_2+p_2+p_3+p_4)/2=15680$. The [projective test](lean/SP03/SmallChart.lean) gives uniqueness above certain lines and the [local period theorem](lean/SP03/SmallPeriod.lean) bounds ramification. The remaining counts are unevaluated in Lean.

The separate [root replay](logs/roots.txt) checked all 31,183 supplied rank-four centers from [Holden’s September continuation](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-sp-continuations-2026-09-14/SP-03/submitted). The [expanded list](certificates/expanded.npz) adds 92, including the first three. The [joint separation test](logs/expanded.txt) verifies 31,275 simple points. The [cumulative list](certificates/returned.npz) includes 43 additional centers recovered by returning from approximate bounded limits. The [combined check](logs/returned.txt) gives 31,318 disjoint balls. Persistence and the odd-part identity imply **$D_4\ge31\,318$ and $q_3\ge14\,571$** independently of the intersection argument. The [Lean calculation](lean/SP03/BallFour.lean) checks the scalar inequalities and separation. Its numerical lower bound assumes [matrix norm bounds and first coordinates](lean/SP03/BallTapeSound.lean) checked by [external exact arithmetic](logs/return-scalars.txt). The new [pole exclusion](lean/SP03/PolarSpectrum.lean) rules out a class of nonzero homogeneous directions. Neither argument proves completeness or (14.6).

[Theorem 16.3](symplectic.pdf#page=115) reduces the affine length to nine parameters, using the diagonal and $(4,1)$. At the integer witness the earlier condition that every homogeneous direction vanish fails. The [univariate representation](certificates/nine.json) and [independent check](logs/nine.txt) give 32 projective directions over the algebraic closure at 1009. All are excluded as leading pole coefficients by the chart argument. [PolarLines](lean/SP03/PolarLines.lean) proves the implication from the finite certificate conditions. The exact projective calculations are external. The proof of (14.6) uses the ten-parameter family instead.

## Review requested

1. Check the valuation proof, especially the differentiation of algebraic coefficient functions and the simultaneous genericity of the transverse data.
2. Check the logarithmic conormal line on the compactified graph, the Gysin factor for the radical, and the degeneration of the blockwise diagonal graph.
3. Compare the first construction with [flags.py](code/flags.py) and the joint blowup in Proposition 6.1 with [joint.py](code/joint.py). Check in particular the pushforward to the smooth comparison fans in Section 6.3. The [rational checks](code/check_flags.py) test each construction on one plane at a time.
4. Reproduce the [primary](logs/degree.txt) and [secondary](logs/direct.txt) finite sums using the [instructions](README.md).

The [Lean development](lean/SP03/Main.lean) proves $D_1=4$, [the exact generic count $D_2=24$](lean/SP03/RankTwo.lean), generic finiteness and regularity, equivalence to the saturated quartic system, parity, supermultiplicativity and $24^{\lfloor m/2\rfloor}4^{m\bmod 2}\le D_m\le 2^{2m^2}$. The rank-two upper bound comes from a kernel-checked computation modulo 3 and eight projective boundary points over independent data. The [transverse theorem](lean/SP03/LinearIntegral.lean) proves the generic count $2^m$ and simplicity for a **linear** objective in every rank, together with an integrality and specialization result for valuation subrings with complex residues.

The [formal scalar degeneration](lean/SP03/WeightedDegree.lean) counts the entire generic fiber over rational-exponent Hahn series. At every algebraically independent datum the scaled solutions are power series, each determined by its first two coefficients. Every rank-$r$ central matrix has exactly $2^{m-r}$ lifts. The [generic theorem](lean/SP03/CentreOpen.lean) identifies $D_m$ with the weighted sum of central counts on a common nonempty principal open. Lean defines the central equations by both isotropy conditions and both group action tests. The smooth-orbit interpretation is in the manuscript.

The [signed selection bound](lean/SP03/DiagonalLower.lean) in Theorem 9.10 proves $E_{m,r}\ge 2^r\binom mr$ and a lower bound $6^m-4^m$ on the discriminant order without the characteristic-class computation. It uses an independent real chamber for each choice of coordinates. Clearing the common power in the polynomial relation before specializing allows all the limiting values to be compared on the same nonzero polynomial.

In rank four the three verified contributions sum to **2,160**. The [verified alternatives](lean/SP03/PlaneDegree.lean) require $2E_{4,3}+E_{4,4}$ to equal **29,232** for the draft and **63,504** for the conjecture. The proposed central counts **6,816** and **15,600** follow [in Lean](lean/SP03/MergeDegree.lean) under two individual localization identities. Those identities remain unproved there. A [second theorem](lean/SP03/TwoCentre.lean) obtains **520** using the cone identities and the geometric identification of the rank-two contraction, with no assumed numerical value for that contraction. The [direct coefficient evaluation](lean/SP03/TwoBox.lean) gives $B_{4,2}=-280$ at the level of the explicit sum. The remaining combination $4B_{4,3}-B_{4,4}$ would have to be $8\,208$ for the draft count and $42\,480$ for the conjecture. Lean verifies the digit of the last combination computed from the merged grids. The equality with the geometric counts is conditional.

The [block specialization proof](lean/SP03/CentreConvolution.lean) in Theorem 9.11 establishes $E_{m+n,r}\ge\sum_{i+j=r}E_{m,i}E_{n,j}$ with each component rank admissible. The initial rank-four lower bounds are $40,96,144$ for the last three ranks, and the [discriminant estimate](lean/SP03/CollisionProduct.lean) rises to $1360$. The weighted total from these three estimates is at least 576.

A further [finite rational criterion](lean/SP03/GraphGrid.lean) uses the critical-value graph. Theorem 9.13 identifies $D_m$ with the distance degree of the first polynomial relation in order of increasing total degree. The [specialization theorem](lean/SP03/GraphSpecialization.lean) proves that one degree-preserving irreducible specialization of a globally valid graph relation suffices. [Proposition 9.15](lean/SP03/GraphPlane.lean) verifies this certificate for $D_1=4$. The [modular experiments](logs/graph.txt) recovered that polynomial and checked the rank-four chart only through degree two. No rank-four graph certificate has been obtained.

[Theorem 10.5](symplectic.pdf#page=47) gives a stronger unconditional result. Put $L_0=1$, $L_1=4$, $L_{m+2}=4L_{m+1}+8(m+1)L_m$. Lean proves [the matching bound](lean/SP03/MatchingCount.lean) $D_m\ge L_m$ and [strict supermultiplicativity](lean/SP03/MatchingStrict.lean) with gain at least $L_{m+n}-L_mL_n$ for positive ranks. In particular $D_4\ge4D_3+576\ge1{,}216$. The [growth bound](lean/SP03/MatchingGrowth.lean) is $D_m^2\ge(2m)^m$. The [small-rank estimate](lean/SP03/MatchingTail.lean) bounds a growing range of limiting ranks by an arbitrarily small geometric fraction of the degree for sufficiently large $m$.

The [prime-field theorem](lean/SP03/PrimeTransfer.lean) in Proposition 10.7 proves that any finite list of distinct simple solutions to the full square system over $\mathbb F_p$ at an integer datum yields a generic lower bound of the same size. A [separate replay](logs/matchings.txt) checks 1,216 such points at $p=10{,}007$. The matching bound in Lean is independent of this example.

[Theorem 10.8](symplectic.pdf#page=50) strengthens the transfer to an equivalence. [Lean proves](lean/SP03/PrimeCompleteness.lean) that $D_m=n$ is equivalent to a certificate over a single prime field, using universal integral identities to exclude escape, a unit Jacobian determinant in the quotient and two equal finite-field rank increases of $n$. At one fixed integer datum all sufficiently large primes work. This is an existence theorem. The proof provides no explicit working prime, identities or dimensions for rank four. [Proposition 10.9](lean/SP03/PrimeOne.lean) verifies a nonsplit example in rank one, with four geometric solutions and no solution in the prime field.

[Theorem 10.10](symplectic.pdf#page=52) gives **$D_3\ge544$**. In addition to 160 matching solutions, the [kernel-checked proof](lean/SP03/AsymCount.lean) produces 256 solutions from four symmetric seeds, 64 from two symmetric pairs and 64 from the new [asymmetric certificate](certificates/asymmetric.json). The independent [first](code/check_triples.py) and [second](code/check_asymmetric.py) checkers replay all 432 Jacobian preimages for the twelve modular seeds.

[Theorem 10.12](symplectic.pdf#page=55) raises the formal bound to **$D_4\ge4D_3+5696\ge7872$**. The [strict regular-point gap](lean/SP03/DiagPoleCount.lean) further raises this to **$D_4\ge7874$** and $q_3\ge2849$. Two [rational lines](code/mobile.py) give an all-rank [lower recurrence](lean/SP03/QuartetBound.lean) and the [growth theorem](lean/SP03/QuartetGrowth.lean) $D_m^4\ge(3m^3)^m$. The verified orbit argument now gives $D_4\ge30{,}978$. The jump to $31{,}392$ requires the pole calculation.

[Proposition 13.7](symplectic.pdf#page=82) reduces $D_3=544$ to at most 96 distinct free sign orbits on any one independent diagonal. The other 160 points are counted exactly. [CensusPolynomial.lean](lean/SP03/CensusPolynomial.lean) turns this into a polynomial test on the whole free locus. [Theorem 13.11](symplectic.pdf#page=87) gives a direct upper bound of 384 free matrices and proves **$D_3=544$**. The [Lean proof](lean/SP03/TriangleTotal.lean) classifies 25 supports. The singleton, two-colour and full patterns contribute at most 256, 64 and 64 matrices, respectively. The count exhausts the regular lower witnesses and the diagonal retains generic length. Thus $E_{3,3}=280$ as well. The [inverse matrices](logs/triangle.txt), the elimination argument and the characteristic-zero identity for the symmetric pattern have been checked by the [Lean kernel](logs/triangle-replay.txt).

Over $K=\mathbb Q(\mathbf U)$ with independent indeterminates, the original quadratic quotient is a field of dimension $D_m$, generated by the squared-distance class. Its minimal polynomial is irreducible. A solution in any commutative finite-dimensional $K$-algebra forces $D_m$ to divide its dimension. The [audit](logs/axioms.txt) passes. The proposed numerical rank-four evaluation has **no end-to-end Lean proof**. The [formal reconstruction](lean/SP03/ConeTransform.lean) assumes the connection `coneData` between the central counts and the open Euler characteristics. With that input, the bundle residues modulo $100\,000\,007$ suffice for disproof and adding those modulo $200\,000\,033$ yields the draft count. These hypotheses have not been verified in Lean.

A separate [algebraic criterion](lean/SP03/CentreCertificate.lean) expresses each central count as a least polynomial degree over $K$ by radical membership. This is proved without geometric hypotheses. The [rank-one certificate](lean/SP03/FirstEliminant.lean) attains the bound in every dimension. For $m=4$ the remaining degrees are those at limiting ranks three and four.

A second method checks polynomials directly over the data field. In the [univariate criterion](lean/SP03/ScalarFormula.lean), each rank admits a unique monic factor $p_{m,r}$. Its roots recover every matrix by $Z_{ij}=\mathbf U_{ij}+(\partial_{\mathbf U_{ij}}p_{m,r})/(2\partial_T p_{m,r})$. Lean verifies the exact rank using at most two specified minors. It proves irreducibility, coprimality across ranks and evenness at every positive rank. The degree-eight factor for $m=4,r=1$ passes the check. The two-plane theorem supplies the degree in limiting rank two. The degrees for the other two higher ranks remain to be checked.

The [initial polynomial](lean/SP03/InitialProduct.lean) of the scaled distance problem is $\prod_r p_{m,r}^{2^{m-r}}$. The [discriminant order](lean/SP03/ValueDiscriminant.lean) is $\sum_r E_{m,r}2^{m-r}(2^{m-r}-1)$. These statements hold for independent data and require no characteristic-class hypotheses. At $m=4$ the discriminant order simplifies to $688+12E_{4,2}+2E_{4,3}$. The draft counts predict 20,560. This number has not been proved in Lean.

Lean also proves a [terminating rank test](lean/SP03/GenericRanks.lean). For a multiplier cutoff $h$, let $a(d,h)$ be the rank increase when one appends monomials of degree at most $d$ to the coefficient rows of all monomial multiples of the symbolic equations through multiplier degree $h$. The first equality $a(d+1,h)=a(d,h+1)$ returns the exact generic degree. The external [symbolic test](logs/windows.txt) returned 4 at $(d,h)=(2,3)$ for $m=1$. Only matrix dimensions were computed at $m=4$.

GPT 6.3 Astra through OpenAI Codex developed the argument and software and prepared this draft. Prior reductions and the initial data are due to Sidney Holden. No publication or submission is implied.
