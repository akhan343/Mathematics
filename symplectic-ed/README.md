# Symplectic matrix approximation and SP-03

**Lean proves $D_4=31{,}392$.** The proposed formula gives $2^{16}+2^7=65{,}664$.
This is a counterexample to the displayed conjecture in SP-03.
The question of a simple formula for all ranks remains open.

The [main theorem](lean/SP03/SymExact.lean) counts complex critical matrices
for the standard symplectic group and the ordinary-transpose bilinear
Frobenius form. The matrix size is eight by eight. The count holds on
the entire nonzero locus of a polynomial with a nonvanishing witness.
[`critical_count_four`](lean/SP03/SymExact.lean) spells out that quantifier
and the tangent equation. The proof needs no assumption about the
finiteness of the fiber at a diagonal datum.

[Paper](symplectic.pdf) · [Contents](symplectic.pdf#page=3) · [Lower bound](symplectic.pdf#page=173) · [Upper bound](symplectic.pdf#page=181) · [Exact count](symplectic.pdf#page=193) · [Lean statements](logs/statements.txt) · [Axiom audit](logs/axioms.txt) · [Proposed report](REPORT.md)

## How the two bounds meet

| Step | Verified result | Lean proof |
|---|---|---|
| Lower bound | 30,976 regular points and 416 poles on one deformation give $D_4\ge31{,}392$. | [JetCount](lean/SP03/JetCount.lean) |
| Symmetric family | For ten independent parameters, the critical algebra has length $D_4=2176+8j$, including multiplicities. Hence $j\ge3652$. | [Length](lean/SP03/SymmetricCutLength.lean) and [three signs](lean/SP03/SymmetricCutMirror.lean) |
| Marked sample | The joint negative image over $\mathbb F_{1009}$ has a spanning list of $3423+220+9=3652$ elements. | [Affine certificate](lean/SP03/SymAffineNextFinal.lean) |
| Projective tests | Every normalized pole satisfies the moment law. Neither resulting homogeneous system has a nonzero solution. | [Pole law](lean/SP03/SymSpectrumResult.lean) and [exclusion](lean/SP03/SymPowerResult.lean) |
| Transfer | The marked bound gives $j\le3652$ in the independent complex family. | [Transfer](lean/SP03/SymInputResult.lean) |
| Exact count | $j=3652$, $D_4=2176+8\cdot3652=31{,}392$, $q_3=14{,}608$. | [SymExact](lean/SP03/SymExact.lean) |

Here $j$ is the dimension where the isolated-pair sign, transpose
and mirror all act by $-1$. The [affine calculation](SYM_AFFINE.md)
uses [ordered products and cancellation](SYM_AFFINE_HIGH.md), followed
by [two commuting variables](SYM_AFFINE_NEXT.md). The [projective
proof](SYM_POWER.md) uses the [cubic coefficients](SYM_BOUNDARY.md)
and [power identities](SYM_FOURTH.md). It excludes points directly.
The full degree-twelve row spans in the earlier sufficient criterion
are unnecessary. [The trace argument](SYM_TRACE.md) explains why
this excludes escape in transfer.

The bound is sharp at every step of the marked filtration.
A smaller dimension in any degree from one to seven would give
a smaller final bound, contradicting the independent lower bound.
See [the early degrees](lean/SP03/SymRankProfile.lean),
[degree five](lean/SP03/SymRankEquality.lean) and
[stabilization](lean/SP03/SymRankFiltration.lean).

| Degree | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 and above |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Joint image dimension | 0 | 3 | 54 | 433 | 1,854 | 3,423 | 3,643 | 3,652 |

### Reading the certificates

The tables are embedded in Lean source. No external data loader or Python
process runs during the proof. Two pieces of notation reduce their size.

* [PackedNats](lean/SP03/PackedNats.lean) reads the inverse matrices and
  interval bounds as Base64. It restores the original bias and field widths
  before constructing arrays and lists of natural numbers.
* [SymAffineHighLoad](lean/SP03/SymAffineHighLoad.lean) reads ten-bit
  coefficients and skips runs of zeros by shifting the accumulated integer.

For example, `check_between products [0:226:12] (right 226 a b)` proves
the predicate on indices 0 through 225. The
[command](lean/SP03/SymHiddenMinors.lean) splits the interval into groups
of at most 12, emits a `decide +kernel` proof for each group, then joins
those proofs. The kernel checks the literal data and the resulting proofs.
The [notation tests](code/CheckPacked.lean) cover boundary cases.

### Rechecking the proof

From the workspace root, use the pinned Lean toolchain and dependencies.
The large certificate modules can take hours. One build thread limits
peak memory on machines with 16 GB of RAM.

```sh
LEAN_NUM_THREADS=1 lake build SP03
lake env lean symplectic-ed/lean/Dependencies.lean
lake env lean symplectic-ed/lean/Statements.lean
lake env lean symplectic-ed/code/Equation14.lean
lake env lean symplectic-ed/code/CheckPacked.lean
lake env lean symplectic-ed/code/CheckSymPower.lean
lake env lean symplectic-ed/code/CheckSymAffine.lean
```

The [SP03 build](logs/sym-exact-build.txt) imports 1,708 project modules.
[The audit](logs/axioms.txt) checked their 81,479 declarations and the
imported Tau Ceti and MathlibExt declarations. It allows only
`propext`, `Classical.choice` and `Quot.sound`. See the [expanded theorem
statement](logs/statements.txt#L8323) and [its dependencies](logs/axioms.txt#L2352).
The [independent kernel replay](logs/compact-replay.txt) checked 13
modules of the compact version, including the notation, representative
tables and the main theorem. The [negative controls](logs/sym-controls.txt)
also require Lean to reject targeted changes to both sets of coefficients.

For the [original proof](https://github.com/akhan343/Mathematics/commit/237082256495441928f9f14b4024905c0e196515),
30 independent kernel replay commands checked 288 distinct modules across
the [cubic](logs/sym-cubic-replay.txt),
[fourth and fifth power](logs/sym-fourth-replay.txt),
[projective](logs/sym-power-replay.txt),
[quintic](logs/sym-affine-high-replay.txt),
[quartic and sextic](logs/sym-affine-next-replay.txt) and
[final](logs/sym-exact-replay.txt) modules.
To reproduce the searches separately, see the [rank notes](SYM_RANK.md)
and the `SP03_SYMMETRIC_RANK` option in [check.sh](check.sh).

### Other results

[`first_four`](lean/SP03/SymExact.lean) gives $4,24,544,31{,}392$.
The [linear specialization](lean/SP03/LinearIntegral.lean),
[limiting multiplicities](lean/SP03/TransverseCount.lean),
[weighted count](lean/SP03/CentreOpen.lean) and
[terminating rank formula](lean/SP03/GenericRanks.lean) hold in every rank.
The [two-plane theorem](lean/SP03/PlaneDegree.lean) gives
$E_{m,2}=12\binom m2+80\binom m3+128\binom m4$. In particular
$E_{4,2}=520$. The [odd-part identity](lean/SP03/OddAll.lean)
gives $D_4=2176+2q_3$. The [measured index](lean/SP03/PackComparison.lean)
and the exact degree give $4I_{4,3}-I_{4,4}=8208$ and
$2E_{4,3}+E_{4,4}=29{,}232$. This verifies the combination needed for
equation (14.6). The separate geometric evaluations of the two
individual terms in the manuscript use another argument.

[LaTeX source](symplectic.tex) · [Research log](RESEARCH.md) · [Arithmetic run](logs/degree.txt) · [Independent evaluation](logs/direct.txt)

### The lower bound

[Theorem 24.1](symplectic.pdf#page=173) has a [kernel-checked proof](lean/SP03/JetCount.lean) of **$D_4\ge31{,}392$ and $q_3\ge14{,}608$**. It combines 30,976 regular diagonal points with 416 escaping matrices on the **same deformation**. Neither lower bound assumes the diagonal fiber is finite. The proof treats the ordinary transpose throughout.

| Family | Leading exponent | Lines | Matrices per line | Contribution |
|---|---:|---:|---:|---:|
| [Moving](lean/SP03/JetMoving.lean) | $-1$ | 16 | 1 | 16 |
| [Ordinary stationary](lean/SP03/JetStationary.lean) | $-1/2$ | 64 | 2 | 128 |
| [Marked](lean/SP03/JetMarked.lean) | $-1/3$ | 48 | 3 | 144 |
| [Trace zero](lean/SP03/JetTraceHit.lean) | $-3/4$ | 32 | 4 | 128 |

[Field automorphisms](lean/SP03/JetStraighten.lean) straighten arcs while preserving leading terms. The [combined count](lean/SP03/JetCombined.lean) separates the four orders, the lines within each order and the turns on each line. [The deformation theorem](lean/SP03/JetDeformation.lean) applies to arbitrary higher terms when the first perturbation coefficient and the diagonal are jointly algebraically independent. Its first exponent may be any positive rational number.

**Exactly one case index is possible.** The two equations $\lambda=32k$ and $b_*+k=763$ imply $k=13$ [without auxiliary hypotheses on finiteness](logs/equation14.txt#L2766) for independent diagonal data. Lean proves $D_4=31{,}392\iff$ the full case-thirteen conclusion when the diagonal fiber is finite. The [residual formula](lean/SP03/JetEquation.lean) then gives

$$D_4-31{,}392=2(q_3-14{,}608)=32(b_*-750)+(\lambda-416).$$

Both terms on the right are nonnegative, and $b_*$ includes scheme multiplicities. With the generic count proved, a finite diagonal fiber gives $b_*=750$ and $\lambda=416$. The separate Lean proof of finiteness for this special fiber is still open.

The [divisibility by eight](lean/SP03/SymmetricCutCeiling.lean) argument gave a sufficient upper bound of $D_4\le31{,}399$. The earlier [Corollary 24.3](symplectic.pdf#page=177) gives the lower bound 8208 and obtains one unit of slack by parity. See [the earlier statements](logs/equation14.txt#L2793), [the axiom audit](logs/axioms.txt) and [the independent residue check](code/check_jet_angles.py). From this directory run `python3 code/check_jet_angles.py` to reproduce [the exact nonvanishing tests](logs/jet-angles.txt). The Lean proofs use kernel reduction over $\mathbb F_{17}$ and a separate characteristic-zero lifting argument. They do not import Python output.

### Through a possibly singular point

[Theorem 24.4](symplectic.pdf#page=177) gives a second route to the diagonal statement. Its [projective hypothesis](lean/SP03/ConeCriterion.lean) asks that every allowed nonzero leading matrix lie on one of the eight cones or pass two linear injectivity tests with a nonzero minor. Assuming this, Lean proves [equality of the full multisets of negative orders](logs/equation14.txt#L2981) between an incidence deformation and its freely perturbed version. The proof uses a [second derivative](lean/SP03/ConeDifferential.lean), a [rational product on the full generic fiber](lean/SP03/ConeProduct.lean) and [comparison of the minimizing exponents](lean/SP03/ConeSlope.lean). A singular residue would give $D_4\ge31\,394$. Under the projective hypothesis, [case thirteen is equivalent](logs/equation14.txt#L3003) to the generic target, without assuming finiteness.

The [proof of the projective hypothesis](CONE.md) uses a [separate exact calculation](code/check_cone_ranks.py) over $\mathbb F_{1009^2}$. The degree-five and degree-six spaces have dimensions 360 and 408. In both degrees the conic values and derivatives together with 96 evaluation rows span the dual. The [log](logs/cone-ranks.txt) records the exact input. Run `python3 code/check_cone_ranks.py` from this directory. The graded ranks and their transfer to characteristic zero remain outside Lean. They supply no upper bound on $D_4$.

[Workspace build](logs/workspace.txt) · [Standalone build](logs/standalone.txt) · [Jet modules](logs/jet-build.txt) · [Kernel replay of the jet proof](logs/jet-replay.txt) · [Deformation modules](logs/cone-build.txt) · [Kernel replay of the deformation proof](logs/cone-replay.txt)

## Equation (14.6) and alternative arguments

[The formal comparison](lean/SP03/PackComparison.lean) identifies [equation (14.6)](symplectic.pdf#page=101) with the generic count $D_4=31{,}392$ and with $q_3=14{,}608$. [`SP03.equation_14_6`](lean/SP03/SymExact.lean) proves it for algebraically independent data and the flag choices in the statement. Sections 18 and 19 investigate related geometric arguments.

| Question | Verified result | Scope |
|---|---|---|
| How does the logarithmic section vanish? | [Proposition 18.1](symplectic.pdf#page=120) and [GeoBridgePerturb](lean/SP03/GeoBridgePerturb.lean) identify the Hessian nullity $(r-\operatorname{rank} Z)(4(m-r)+1)$ and the local determinant sign. | Independent data, nonzero critical tensor in full isotropic frames. This pointwise calculation is separate from the proof of the signed comparison. |
| Which diagonal points split? | [Theorem 18.6](symplectic.pdf#page=125) and [FourSplitCensus](lean/SP03/FourSplitCensus.lean) give exactly 7,360, all simple, and count the other regular points in multiples of 16. | Independent diagonal data. No finiteness assumption on the full fiber. |
| Can signs reduce the algebra size? | [Theorem 18.7](symplectic.pdf#page=126) and [FourSplitSixteen](lean/SP03/FourSplitSixteen.lean) give $\dim A=6976+16c$ for the diagonal coordinate algebra. Here $c$ is the dimension with paired-sign product character and transpose eigenvalue $-1$. | Assuming the diagonal fiber finite, (14.6) is equivalent to $16c+\lambda=24416$ with $\lambda=D_4-\dim A\ge0$ even. [Theorem 20.1](symplectic.pdf#page=137) forces $\lambda\ge2$ in this case. |
| What does the full sign action imply? | [Theorem 19.1](symplectic.pdf#page=129) and [FourSplitThirtyTwo](lean/SP03/FourSplitThirtyTwo.lean) halve $c$ once more. Write $b_*$ for the dimension in this space with mirror eigenvalue $-1$. | For finite diagonal fiber, $32b_*+\lambda=24416$ is equivalent to (14.6). [Corollary 20.8](symplectic.pdf#page=143) requires $b_*\le762$ and $32\mid\lambda$ for this target. |
| How much of the regular count is known? | [Proposition 19.4](symplectic.pdf#page=131) and [FourSplitFullCensus](lean/SP03/FourSplitFullCensus.lean) give $R=7360+512U+256V+128W+32Z$ at an independent diagonal. | The identity for $R$ needs no numerical inputs or finiteness hypothesis. The [proved orbit bounds](lean/SP03/FlowConclusion.lean) imply $R\ge30{,}976$. |
| What is proved about extensions? | [GlobalRoute](lean/SP03/GlobalRoute.lean) realizes the differential as a unique isomorphism to the Hessian radical and proves surjectivity of the tangent tests. | A compatible presentation is assumed. The orientation [in Proposition 19.8](symplectic.pdf#page=136) is local at a field zero. |
| Which poles are excluded? | [JointBridgeEscape](lean/SP03/JointBridgeEscape.lean) excludes leading terms fixed by any signed transpose. [JointUnmarked](lean/SP03/JointUnmarked.lean) exhibits the obstruction if derivative conditions are omitted. [AlgBridgeLines](lean/SP03/AlgBridgeLines.lean) treats eight conics of candidate eigendirections. One mark leaves 16 lines in this class and a second removes them. | [Theorem 20.7](symplectic.pdf#page=142) realizes all 16 one-mark eigenlines, allowing different data curves. |

### Why the diagonal count needs a correction

[The quadratic family](lean/SP03/DiagPoleEscape.lean) gives a simple pole with rank-two principal coefficient over every independent diagonal of order eight. Hence `EdIntegral (diagonal d)` is false. The [full length formula](lean/SP03/DiagLossFormula.lean) includes all multiplicities, and the [regular count](lean/SP03/DiagPoleCount.lean) gives $D_4\ge R+2$ without assuming the diagonal fiber finite. In particular [the implication](lean/SP03/DiagPoleLoss.lean) $b_*\ge763\Rightarrow D_4\ge31\,394$ requires no extra finiteness hypothesis.

For a finite fiber the exact target is now

$$
 b_*+k=763,\qquad\lambda=32k,\qquad k\in\mathbb Z_{\ge1}.
$$

The [singular contribution](lean/SP03/DiagSectorCorrection.lean) is $32r$, where $r$ is the joint-character dimension of the kernel of evaluation on all regular points. Thus $b_*=12+16U+8V+4W+Z+r$. The four earlier [orbit bounds](symplectic.pdf#page=131) imply $747+r\le b_*$ and, if the generic target holds, $1\le k\le16$. [The proof of the budget](lean/SP03/DiagSectorBudget.lean) takes those four bounds as inputs. The next subsection tightens this range using the new orbit and branch calculations.

[All sixteen marked lines](lean/SP03/DiagPoleMarked.lean) are attained individually, even with algebraically independent Hahn data. To count poles one must use a single deformation. [The straight-ray formula](lean/SP03/DiagLossInitial.lean) and [the scalar test](lean/SP03/DiagLossScalar.lean) give two ways to measure that count. The independent [SymPy check](code/diag_pole.py) runs with `python3 code/diag_pole.py` and verifies the frame and Laurent identities using rational functions. See the [run log](logs/diag-pole.txt) and [kernel replay](logs/pole-loss-replay.txt).

### Certified orbit counts and seven local families

[Theorem 23.1](symplectic.pdf#page=165) has a [Lean proof](lean/SP03/FlowConclusion.lean) with no remaining orbit inputs. For every algebraically independent diagonal it gives $U\ge8$, $V\ge27$, $W\ge20$, $Z\ge314$ and at least 30,976 regular points. The initial strict specialization gap gives **$D_4\ge30{,}978$ and $q_3\ge14{,}401$**. No assumption about finite diagonal length is used. See the [statements with hypotheses](logs/equation14.txt#L2028).

| Component | What Lean checks |
|---|---|
| [Symmetric mirror](lean/SP03/FlowOrbitLift.lean), [symmetric free](lean/SP03/FlowOrbitTwentySeven.lean), [asymmetric mirror](lean/SP03/FlowOrbitTwenty.lean) | Eleven polynomial families over characteristic 1009. The kernel checks the equations, 64 inverse columns, symmetry and separation. The proofs lift and transport the labels to independent complex data. |
| [Free orbits](lean/SP03/FlowFreeFinal.lean) | All 314 dyadic centers and 20,096 inverse columns. [Integer arithmetic](lean/SP03/FlowFreeLane.lean), [contraction](lean/SP03/FlowFreeBound.lean), [separation](lean/SP03/FlowPoleCenters.lean) and [transfer](lean/SP03/FlowFreeOrbitCount.lean) give 10,048 distinct regular points in this class. |
| [Character dimension](lean/SP03/FlowConclusion.lean) | Finite fiber implies $b_*\ge750+r$, with $32r$ the length at singular points. The two case equations alone imply $k\le13$. The `window` theorem bounds singular support and the nilradical under the extra degree ceiling. |
| [Affine walls](lean/SP03/FlowTreeCapacity.lean) and [chart weights](lean/SP03/FlowTreeChart.lean) | The vertex sum equals the order sum and contraction. The fixed pair calculation includes the exponents 25 and 21 under the stated conditions on the two records. The passage to the compressed grid and the geometric evaluations of the individual indices are outside the proof of the signed combination. |

[Polynomial interpolation](lean/SP03/FlowArcPath.lean) through any prescribed critical point allows a data path of degree at most 66 with an independent endpoint. [SevenTests](lean/SP03/FlowPoleSeven.lean) reduces the escaping solutions to six fixed types and one family of simple cuts. Each must be supplied for the indicated transformed paths. The proof can use [a finite residual test](lean/SP03/FlowResidualCoeff.lean) or [bivariate divisibility](lean/SP03/FlowPoleBinary.lean). The types are parameterized families, so seven numerical examples would be insufficient. The [conditional theorem](logs/equation14.txt#L2067) uses these witnesses along with either the degree ceiling or the two signed geometric comparisons. The symmetric count now gives the degree ceiling independently.

For the lower bound there is a [shorter test on straight rays](symplectic.pdf#page=171). Fix one independent diagonal $d$. The velocity for each example may be chosen separately, with its entries algebraically independent over the [field generated by the diagonal and the template entries](lean/SP03/FlowRayField.lean). The [root interchange](lean/SP03/FlowRayAux.lean) shows that one simple root of the moving cut suffices. The [seven individual tests](lean/SP03/FlowRaySeven.lean) and [partial sum theorem](lean/SP03/FlowRayPartial.lean) give the contributions below. Each example needs an actual lift on such a ray or a sufficient polynomial certificate.

| Standard leading term | Number of tests | Poles per successful test | Required nonzero coefficient of $X$ |
|---|---:|---:|---:|
| Mark | 3 | 48 | $t^{2/3}$ |
| Ordinary stationary point | 2 | 64 | $t^{1/2}$ |
| Trace zero | 1 | 128 | $t^{1/4}$ |
| One moving root | 1 | 16 | $t^0$ |

The last column follows from an [all-rank obstruction](lean/SP03/FlowRayEdge.lean). At leading exponent $q$ and data order $p>0$, the coefficient at $q+p$ determines the leading matrix within each fixed left eigenspace, even modulo the stated linear equations. Thus all seven scaled solutions require a nonzero term at $s^{12}$. This applies to the full solution. An approximate seed can acquire this term during lifting.

The [earlier seven-test theorem](logs/equation14.txt#L2158) remains useful for alternative certificates. [Section 24](symplectic.pdf#page=173) bypasses the identification of individual stationary labels by lifting eight distinct ordinary and four distinct trace roots directly. Together with the three marked pairings and moving cuts, [the Lean proof](lean/SP03/JetDeformation.lean) supplies the full lower bound. The [remaining degree ceiling](logs/equation14.txt#L2801) suffices to prove the generic equality. Finiteness of the diagonal fiber would additionally yield the entire case-thirteen conclusion.

An independent [algebraic alternative](lean/SP03/FlowModuli.lean) uses the new degree floor. Equation (14.6) is equivalent to a single point of the generic Stein system modulo a degree-31,392 polynomial. Two reduced central points with modulus degrees $a,b$ satisfying $2a+b=29{,}232$ also suffice. The coefficient fields are rational function fields in generic data. No such points are included here. See [Theorem 23.6](symplectic.pdf#page=169).

To repeat the proof from the workspace root, use the pinned toolchain and dependencies. Limiting Lake concurrency helps on machines with 16 GiB of memory.

```sh
LEAN_NUM_THREADS=3 lake build SP03
lake env lean symplectic-ed/lean/Dependencies.lean
lake env lean symplectic-ed/code/Equation14.lean
```

The Lean build needs no numerical software. To regenerate all four classes and compare the tables in the repository, use the pinned Python dependencies in the project directory.

```sh
python3 code/flow_check.py
```

The [build log](logs/flow-build.txt) records the staged builds. The [additional kernel replay](logs/flow-replay.txt) covers all fifteen FlowRay modules, nine earlier proof modules and Main. The [reproduction log](logs/flow-check.txt) includes the polynomials, input and certificate digests, elapsed times and memory. The [generator](code/flow_free_generate.py) uses the ordered input in [diagonal-free.npz](certificates/diagonal-free.npz) and four 240-bit Newton steps. Its separate integer pass reads the packed coordinates back. The [renderer](code/flow_free_lean.py) compares the resulting Lean modules byte for byte. [The modular generator](code/flow_orbit_generate.py) reads the mirror and joint affine tables. All eleven residue families and all 314 dyadic certificates have been regenerated. No randomness enters these checks.

### Case thirteen

[Theorem 22.1](symplectic.pdf#page=157) proves the case in the written, computer-assisted argument. Its [last step](symplectic.pdf#page=162) uses the full generic count to prove that the independent diagonal has 30,976 simple points and no further scheme length. The joint character space has dimension 750, the loss is 416, and the four exact orbit numbers are 8, 27, 20 and 314. The [direct localization](symplectic.pdf#page=158) works on the original quadric, separates zero coordinates and converts the local sums to integrals over capacity cones. Its two bundle values are 1,056 and −3,984. It shares the earlier one-sided charts, signed extension argument and checked grid arithmetic.

Lean checks the [order and contraction identity](lean/SP03/CaseFlowSum.lean), the [Cayley deformation with prescribed velocity](lean/SP03/CaseFlowCayley.lean) and [generic perturbation through any given point](lean/SP03/CaseFlowThrough.lean). The [earlier case theorem](lean/SP03/CaseFlowThirteen.lean) takes `Packets`, `LocalPoles`, `Merge.Localizes 3` and `Merge.Localizes 4` as inputs. [The new version](lean/SP03/FlowConclusion.lean) proves `Packets` and allows polynomial tests for the local calculation. The two global comparisons identify leading coefficients with signed critical counts. The [ray theorem](lean/SP03/CaseFlowBranches.lean) gives explicit bijections under the stated hypotheses. See the [scope](symplectic.pdf#page=164) and [kernel replay](logs/case-flow-replay.txt).

Run these from `symplectic-ed` in the pinned environment.

```sh
python3 code/case_flow.py
python3 code/check_case_cones.py
```

The [first program](logs/case-flow.txt) contracts the left vertices and recomputes both signed digits with integer arithmetic at a different radix. The [second](logs/case-cones.txt) triangulates raw exponent cones and evaluates eight exact tests, including parallel paths, empty nodes and a radical. These calculations verify arithmetic independently of the geometric comparison.

### Simultaneous branches and the sixteen cases

[Section 21](symplectic.pdf#page=144) gives a second, computer-assisted argument for the **lower bound** $D_4\ge31{,}392$, hence $q_3\ge14{,}608$. It combines at least 30,976 regular diagonal points and 416 poles on one deformation. The [sixteen-case ledger](CASES.md) records the individual investigations. Under the proposed equality only $k=13$ survives, with $b_*=750$, $\lambda=416$ and a reduced diagonal algebra. Section 22 supplies the upper bound by a global calculation.

The [new orbit list](certificates/diagonal-free.npz) and [exact check](logs/diagonal-free.txt) raise the free-orbit count from 311 to at least 314. On each of the eight conics there are two moving sections, six marks, eight other stationary points and four trace points. Their contributions are $2+6\cdot3+8\cdot2+4\cdot4=52$ branches. The [residue tests](logs/diag-phase.txt) verify nonzero coefficients used in the power series proof. No critical count is transferred from those finite fields.

The [phase modules](lean/SP03/DiagPhaseExhaust.lean) check the rational derivative and the eighteen fixed angles on each conic. [The incidence argument](lean/SP03/DiagPhaseSection.lean) checks that allowed velocities can cut all conics simply while avoiding any finite list of excluded points. [The numerical test](lean/SP03/DiagPhaseDecision.lean) is conditional on [`Packets`](lean/SP03/DiagPhaseCases.lean) and [`Through`](lean/SP03/DiagPhaseThrough.lean), which require the four orbit lower bounds and a deformation with 416 or more poles through each chosen finite point. The orbit hypothesis is now proved. The proof for jointly independent velocities does not cover all prescribed-point velocities. See the [exact theorem statements](logs/equation14.txt) and [kernel replay](logs/phase-replay.txt).

Run the following from `symplectic-ed` with the pinned requirements. The first two lines check the orbit data and five rejection cases. The next three check the scalar coefficients, the marked jet and a separate exclusion on 96 residue lines. The last runs the [symbolic regression test](logs/phase-symbolic.txt) on an independent rational example.

```sh
python3 code/check_diagonal_free.py
python3 code/test_diagonal_free.py
python3 code/diag_phase_border.py
python3 code/diag_phase_jet.py
python3 code/check_diagonal96.py
python3 code/test_diag_phase.py
```

To repeat the numerical search with a C++17 compiler, run

```sh
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B -u code/diagonal_free.py
python3 code/check_diagonal_free.py build/cases/13/free-33.npz
```

The [recorded discovery run](logs/free-discovery.txt) used four workers, seed 113355 and 33 rounds. The replay matched the archived SHA-256 on the recorded system. Across platforms the numerical proposals may vary. The verifier only needs the archived file.

### Fixed loci and independent lower certificates

[Proposition 19.2](symplectic.pdf#page=129) and [MirrorRouteFlip](lean/SP03/MirrorRouteFlip.lean) prove that all eight opposite-sign fixed fibers are finite, have the same cardinality and exclude poles with the corresponding invariant leading term. For data $D+s^pV+\cdots$ with jointly independent diagonal entries and entries of $V$, [BoundaryRouteContact](lean/SP03/BoundaryRouteContact.lean) gives a test for a leading term $s^qW$ with $q<0$. The pairing of $W$ with $V$ vanishes exactly when $q=-p$. In the two eigendirection cases [Proposition 19.6](symplectic.pdf#page=135) gives 16 candidate projective directions at that order. Branch existence and multiplicities remain unknown.

[Proposition 18.5](symplectic.pdf#page=124) is an external computer-assisted argument. At the specified test diagonal the symmetric scheme over the algebraic closure of $\mathbb F_{1009}$ has length 2,784, with full Jacobian invertible everywhere. Lifting and counting stabilizers gives at least 17,344 regular points at an independent complex diagonal in the union of signed-transpose fixed sets. This is a count in a restricted locus. It cannot be added to the existing generic lower bound.

The [joint run](logs/joint-affine.txt) records exact inputs, seeds, times and peak memory. From this directory the following commands regenerate the homogeneous proof data in memory, recompute the affine upper bound and compare the generated coefficients, verify the [stored univariate representations](certificates/joint_affine.json) independently, then check rejection of corrupt inputs. Use the pinned Python packages and a C++17 compiler.

```sh
python3 code/joint_bridge.py
python3 code/joint_affine.py
python3 code/check_joint_affine.py
python3 code/test_joint_affine.py
```

The [exploratory diagonal tracks](logs/diagonal-tracking.txt) use the archived input in `build/data/` and `certificates/returned.npz`. With SciPy 1.18.1 added to the environment and clang++ installed, run `VECLIB_MAXIMUM_THREADS=1 python3 -u code/alg_bridge_in.py` then `VECLIB_MAXIMUM_THREADS=1 python3 -u code/alg_bridge_probe.py`. These floating-point paths certify no new roots.

[Proposition 18.8](symplectic.pdf#page=127) gives a separate, external lower bound of **30,880 regular points at every algebraically independent diagonal**. It combines the signed-transpose union with 1,024 points from asymmetric triples on proper cuts and 12,512 points outside both classes. The last term uses [12,448 exactly separated balls](logs/check-diagonal-orbits.txt) at the stored diagonal, followed by perturbation and transport between stabilizer classes. The same incidence calculation gives exactly 4, 20 and 184 symmetric points for independent diagonal data of ranks one through three. These counts do not require that the entire rank-four fiber be finite.

To check the [diagonal orbit certificate](certificates/diagonal-orbits.npz) without compiling a tracker or downloading the original archive, run

```sh
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 code/check_diagonal_orbits.py
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 code/test_diagonal_orbits.py
```

The [discovery run](logs/diagonal-cross.txt) starts from the exploratory tracks above. A [48-round rerun](logs/diagonal-extended.txt) with the same seed [reproduced the packet](logs/diagonal-repeat.txt). The next commands generate a candidate archive separately from the checked-in one. Floating-point paths and representative order can depend on the platform.

```sh
VECLIB_MAXIMUM_THREADS=1 python3 -u code/diagonal_orbits.py 24
python3 code/diagonal_packet.py 24 build/alg-bridge/candidates.npz
VECLIB_MAXIMUM_THREADS=1 python3 code/check_diagonal_orbits.py build/alg-bridge/candidates.npz
```

## Reproducing the fixed-sector calculations

[Proposition 19.3](symplectic.pdf#page=130) counts 2,544 simple mirror points over the algebraic closure of $\mathbb F_{1009}$ at the test diagonal. The [packets](code/mirror_route_packets.json), [independent verifier](code/mirror_route_check.py), [run log](logs/mirror-route.txt) and [negative tests](logs/mirror-rejection.txt) cover the lower certificate. The affine spanning calculation at the prime uses the same C++17 code as the symmetric test. The characteristic-zero conclusion by lifting is a lower bound. The 320 points with free residual action per opposite sign are already represented in the count of 30,880.

For the exact commands below, start in this directory with the project dependencies installed.

```sh
mkdir -p build
python3 code/mirror_route.py
python3 code/mirror_route_affine.py
python3 code/mirror_route_check.py
python3 code/test_mirror_route.py
python3 -B code/hilbert_boundary.py > build/hilbert-boundary.txt
python3 -B code/check_hilbert_tables.py build/hilbert-boundary.txt
```

The [four graded tables](logs/hilbert-boundary.txt) were obtained without saturation. The [consistency check](logs/hilbert-tables.txt) compares all 36 entries with the paper. [Proposition 19.5](symplectic.pdf#page=133) shows that $H_{T,\mathrm{mir}}(8)\ge1297$ and $H_{T,\mathrm{sym}}(7)\ge1656$ would suffice for the respective complex counts. The computed minors give the reverse inequalities. [BoundarySteps](lean/SP03/BoundarySteps.lean) proves the dimension tests with the lifted evaluation ranks, product relations and graded bounds explicit. [BoundaryMinor](lean/SP03/BoundaryMinor.lean) checks transfer of nonzero commutation minors. The script outputs are outside Lean.

## What the zero-data calculation proves

[Theorem 15.6](symplectic.pdf#page=108) and [SmallCensus](lean/SP03/SmallCensus.lean) identify **all bounded branches** at $sU$ with stationary matrices over $\mathbb C$ for independent $U$. The [lifting proof](lean/SP03/SmallSlope.lean) gives existence and uniqueness among Hahn series. The [level calculation](lean/SP03/SmallLevels.lean) and [multiplicity proof](lean/SP03/SmallMultiplicity.lean) give levels $2m-4j$, with $2^m$ branches at each extreme. Write $b_j$ for the number at level $j$ and $p_r$ for the number of escaping branches of leading rank $r$. [Rank one is excluded](lean/SP03/SmallPole.lean). [Reflection](lean/SP03/SmallSymmetry.lean) gives $b_j=b_{m-j}$ and [parity](lean/SP03/SmallParity.lean) holds separately at every level and pole rank when $m>0$.

In rank four [SmallHalf](lean/SP03/SmallHalf.lean) proves
$$
 b_1+(b_2+p_2+p_3+p_4)/2 = 1072 + q_3 .
$$
Equation (14.6) is equivalent to this count being $15{,}680$. The external certificate gives at least $15{,}643$. These are statements about the generic degree. The paths below are a separate discovery calculation.

[Theorem 15.12](symplectic.pdf#page=112) gives a [linear test on a pole direction](lean/SP03/SmallRigidity.lean). It implies [at most one branch on that line](lean/SP03/SmallChart.lean) and [a simple limiting distance](lean/SP03/SmallSimple.lean) if a branch exists. [Proposition 15.13](symplectic.pdf#page=113) uses a [half turn](lean/SP03/SmallTurn.lean) to bound the [exponents](lean/SP03/SmallPeriod.lean) by each limiting root's multiplicity. A [necessary linear condition](lean/SP03/SmallObstruction.lean) holds for all simple pole values. No count of all admissible lines or all lifts is proved.

[Bounded-branch replay](logs/small-replay.txt) · [Parity and scalar replay](logs/return-replay.txt) · [Projective chart replay](logs/cone-replay.txt) · [Obstruction replay](logs/obstruction-replay.txt)

## Independent lower bound and its Lean scope

[Section 17](symplectic.pdf#page=117) reports **31,318 disjoint certified balls** at the archived rank-four datum. The [ten-run search](logs/search.txt) contributed 89 beyond the previous 31,186. The [return paths](logs/outward.txt) added 43. Persistence and the odd-dimension identity give

$$
 D_4\ge31{,}318,\qquad q_3\ge14{,}571 .
$$

The exact scalar and separation calculations are [kernel checked](lean/SP03/BallFour.lean). The analytic proof in [BallProducts](lean/SP03/BallProducts.lean), [BallSecant](lean/SP03/BallSecant.lean), [BallNewton](lean/SP03/BallNewton.lean), [BallRows](lean/SP03/BallRows.lean) and [BallCertificate](lean/SP03/BallCertificate.lean) starts from bounds on the split alternating and symmetric rows. It proves existence, uniqueness, invertible Jacobians and persistence into generic data. [BallScale](lean/SP03/BallScale.lean) clears the denominators. [BallTape](lean/SP03/BallTape.lean) and six generated modules verify every integer test and the ordering of the first real coordinate intervals. The remaining [`Tape.Input` hypothesis](lean/SP03/BallTapeSound.lean) says that the displayed coordinate and three matrix bounds at each row can be realized with one common datum. [Gaussian integer products](code/verify.py) establish this externally. No unconditional Lean theorem giving the numerical lower bound is claimed. The gap from this independent lower bound to the proposed $q_3$ is 37. The calculation supplies no upper bound.

[Theorem 16.1](symplectic.pdf#page=113) proves a second exclusion test at infinity. The [Gram bound](lean/SP03/PolarGram.lean) and [spectral obstruction](lean/SP03/PolarSpectrum.lean) exclude directions with a trivial space of symmetric solutions to the displayed linear system. [PolarLength](lean/SP03/PolarLength.lean) gives a specialization theorem allowing those directions. [Example 16.2](lean/SP03/PolarExample.lean) exhibits a rank-four direction passing the earlier homogeneous equations which cannot occur on a pole. The example uses special diagonal data. Proving the test for all outstanding directions and computing a full quotient dimension remain separate tasks.

## A nine-entry calculation at infinity

[Theorem 16.3](symplectic.pdf#page=115) deletes the entry $(4,2)$ from the ten-entry family. Only the diagonal and $(4,1)$ remain. This leaves two isolated coordinate pairs. The proof uses an external certificate for **exactly 32 projective directions** over the algebraic closure of $\mathbb F_{1009}$ at a single integer witness. Both orientations pass the linear test of [Lemma 16.4](symplectic.pdf#page=115). No direction lifts to a pole over the corresponding independent complex family.

The [certificate](certificates/nine.json) encodes all 64 entries modulo one squarefree polynomial of degree 32. The [independent verifier](code/check_nine.py) checks the homogeneous constraints, the two chart matrices and a quartic interpolation and quintic rank proof of completeness. It uses only exact arithmetic. The first command in the following block suffices for verification. The second regenerates the data in memory and compares them, then repeats the calculation with the mark set to zero. See the [run log](logs/nine.txt).

```sh
python3 code/check_nine.py
python3 code/nine.py --control
```

To export the affine equations for the nine-entry family and replay the [two rational checks](logs/nine-affine.txt), run

```sh
python3 code/orbit.py --nine --write build/ideals 4
python3 code/check_orbit.py build/ideals/nine-4.json
```

Run `python3 code/test_nine.py` for [six negative controls](logs/nine-negative.txt) on in-memory copies of the two certificates.

The [linear criterion](lean/SP03/PolarChart.lean), [transfer at the prime](lean/SP03/PolarPlace.lean), [exclusion of poles](lean/SP03/PolarTransfer.lean), [completeness argument](lean/SP03/PolarCover.lean) and [descent from the splitting field](lean/SP03/PolarLines.lean) are proved in Lean. The concrete matrices and ranks are external inputs to `Lines`. The [nine-entry rank criterion](lean/SP03/PolarNine.lean) retains the projective test as a hypothesis. This reduces (14.6) to a length calculation on a smaller parameter space. It does not give that length. [Kernel replay of the chart proofs](logs/polar-replay.txt) · [Kernel replay of the pole and ball proofs](logs/ball-replay.txt).

## Computing the odd dimension

[Theorem 14.3](symplectic.pdf#page=101) gives the written proof of **$q_3=14{,}608$**. The signed index $I_r$ counts normalized critical tensors together with coordinate extensions in the two transverse symplectic spaces. A rank-$j$ center has sign $(-1)^{j-1}$. The numbers of choices in increasing $j$ are $(60,12,1)$ at $r=3$ and $(8,4,2,1)$ at $r=4$. Lean proves the [packet count](lean/SP03/FlagIndex.lean), [completeness of the torus-fixed subspaces](lean/SP03/FlagFixed.lean), the [fixed-data rigidity of stationary tensors](lean/SP03/FlagTensor.lean) even for singular cores and [surjectivity of the linearized equations for the extensions](lean/SP03/FlagRegular.lean). The [matrix identity](lean/SP03/FlagRelation.lean) is unconditional for independent data.

$$
2 q_3=21{,}008+4I_3-I_4.
$$

The written proof identifies $I_r$ with a bundle Euler characteristic by a clean zero calculation and then with $\lim_{t\to0}F_r(t)/t^{e_r}$ by equivariant integration. Here $e_3=25$, $e_4=21$, and $F_r$ is the scaled sum over interleavings of two boundary chains. A partial fraction decomposition combines the pivot choices and permits identical weights on both sides. On each chart the two chains can be traversed in opposite directions, adding the path weights in a finite grid.

[Theorem 14.4](symplectic.pdf#page=102) and [PackLimits.lean](lean/SP03/PackLimits.lean) establish the exact complex limits of the [symbolic functions](lean/SP03/MergeFunction.lean) without a degree bound or geometric assumption.

$$
\lim_{t\to0} F_3(t)/t^{25}=1056,\qquad
\lim_{t\to0} F_4(t)/t^{21}=-3984,\qquad 4\cdot1056-(-3984)=8208.
$$

The [invariant](lean/SP03/PackSound.lean) clears integer denominators and bounds the first 26 coefficients. [Induction over the traversal](lean/SP03/PackPath.lean) proves that it survives every operation. The kernel checks [all 664 grids](lean/SP03/PackResults.lean) at radix $2^{640}$. The [decoding proof](lean/SP03/PackDecode.lean) rules out all lower terms. The earlier computation modulo $(2^{32}+1)^{26}$ provides a separate [residue check](lean/SP03/MergeDigits.lean).

For each center the diagonal action defines a vector field on pairs of extended planes. Lean proves that its zeros are [exactly the counted pairs](lean/SP03/FlagZeros.lean) and that the commutator acts [invertibly on their tangent spaces](lean/SP03/FlagVelocity.lean). [Proposition 14.5](symplectic.pdf#page=103) gives the [right inverse of the linearized constraints](lean/SP03/FlagCross.lean) and the [dimension and determinant calculation](lean/SP03/FlagResidue.lean). For the tangent endomorphism $L$ at each zero, the quotient $\det(-L^\vee)/\det L$ equals $(-1)^{r-j}$. Lean [sums these ratios](lean/SP03/FlagCotangent.lean) with the projective dimension sign to obtain $I_{m,r}$ in every rank. The paper uses these simple zeros to evaluate the top Chern number on each extension locus.

**Formal boundary.** [Equation (14.6)](symplectic.pdf#page=101) is the hypothesis `Integral v` of [joint_q3](lean/SP03/MergeJoint.lean). For algebraically independent data and adapted frames, [eq14_6_iff](lean/SP03/FlagZeros.lean) reduces it to the global count $4I_3-I_4=8{,}208$ over all centers. [PackComparison.lean](lean/SP03/PackComparison.lean) proves equivalence with the generic count $D_4=31{,}392$ and, for independent block parameters, with $q_3=14{,}608$. The discrepancy between the two sides has limit $2(14{,}608-q_3)$. The identification of the total signed count with the integral and its path formula is still a written argument in Sections 5, 6 and 14.

For a [focused check](code/Equation14.lean) of the exact types and hypotheses, run the following from the workspace root. The two negative controls verify that the kernel rejects $1057$ for the first coefficient and $+3984$ for the second. See the [Lean output](logs/equation14.txt).

```sh
lake build SP03
lake env lean symplectic-ed/code/Equation14.lean
```

Run the arithmetic checks from the project directory.

```sh
mkdir -p build
python3 code/merges.py
python3 code/check_merges.py
python3 code/grid_series.py build/grid-series.json
cmp certificates/grid-series.json build/grid-series.json
python3 code/check_grid_series.py
python3 code/packed_limits.py
```

[The first program](code/merges.py) regenerates the Lean inputs in memory and checks them byte for byte. [The second](code/check_merges.py) uses the general chart routine and exact rational series on all ordered plane pairs. It gives $1056t^{25}+O(t^{27})$ and $-3984t^{21}+O(t^{23})$, including exact cancellation of lower coefficients. Both are deterministic and enumerate no roots. See [timings and memory](logs/merges.txt), [compilation](logs/merge-build.txt), [kernel replay for rank three](logs/merge-three-replay.txt), [rank four](logs/merge-four-replay.txt), [supporting proofs](logs/merge-replay.txt) and [fixed subspaces](logs/fixed-replay.txt). These programs check arithmetic independently of the historical root archive.

The [rational certificate](certificates/grid-series.json) records the 26 coefficients through degree 25 for every ordered pair. [Regeneration](code/grid_series.py) uses python-flint. The [standalone checker](code/check_grid_series.py) uses only Python's standard library. It checks reflection, every grid residue and both rational sums. This guards against discrepancies that disappear in an aggregate comparison. [Generation log](logs/grid-series.txt) · [Byte-for-byte replay](logs/grid-replay.txt).

[packed_limits.py](code/packed_limits.py) regenerates the integer equalities in memory and checks the Lean sources byte for byte. The optional `--write` flag regenerates the source files. The kernel proves each equality by direct computation from the pivot graphs. [Generator log](logs/packed-limits.txt) · [Workspace and standalone compilations](logs/pack-build.txt) · [Kernel replay of the supporting theorems](logs/limit-replay.txt).

## Varying the scale of the data

[Theorem 15.1](symplectic.pdf#page=104) and [Theorem 15.4](symplectic.pdf#page=106) give a second formulation of the global count. They use the same ordinary-transpose objective as SP-03. Let $U$ have entries algebraically independent over $\mathbb Q$.

* At every nonzero $z\in\mathbb C$, including $z$ algebraic over the data, the [quotient at $zU$](lean/SP03/RayFiber.lean) has finite length $D_m$. At exceptional scales this is a count with multiplicity.
* The monic polynomial of the critical values at $zU$ has [polynomial coefficients in $z^2$](lean/SP03/RayEven.lean). Its coefficient of $T^i$ has [degree at most $D_m-i$](lean/SP03/RayInfinity.lean), with equality at $i=0$ for $m>0$.
* Let $t$ and the entries of $U$ be jointly independent. There are exactly [$2D_m$ pairs](lean/SP03/RayLevelCount.lean) $(z,X)$ with $X$ critical at $zU$ and $q(X-zU)=t$. If the level is $t+q(U-Z)z^2$ for a rank-$r$ center $Z$, the [number decreases](lean/SP03/RayComplex.lean) by $2^{m-r}$ for $r<m$ and by two for $r=m$. [Simplicity in $z$](lean/SP03/RaySimple.lean) is proved by differentiating in the intercept.
* Taking $Z=0$ and [eliminating $z$](lean/SP03/RayRatio.lean) counts critical matrices of $\ell_U(X)/(q(X)-t)$ on $q(X)\ne t$. The count is $R_m=2D_m-2^m$. For ranks one through three Lean gives $6,44,1080$.

[Corollary 15.5](symplectic.pdf#page=107) and [RayComparison](lean/SP03/RayComparison.lean) give $R_4=4336+4q_3$ and prove that equation (14.6) is equivalent to $R_4=62{,}768$. **This last integer is a target.** The [printed statements](logs/equation14.txt) show the hypotheses.

Run `python3 code/check_ray.py` in this directory for [two exact examples](logs/ray.txt). The first eliminates the rank-one equations at $\operatorname{diag}(1,2)$ and intercept seven. It verifies squarefreeness and reconstructs the solution coordinate modulo the polynomial of the scale for five choices of the quadratic term. The second checks two rank-two pole branches with finite distance at a dependent diagonal datum. These script checks are separate from the generic Lean theorems.

## What the calculation counts

Write $E_{m,r}$ for the generic critical count on the rank $r$ matrices whose row and column spaces are both symplectically isotropic. The scalar degeneration in Section 3 gives $D_m=\sum_{r=0}^m2^{m-r}E_{m,r}$. Each lower-rank limit has a transverse linear problem. Differentiating a critical value in the data rules out escaping matrices. In Section 4 the Euler obstruction coefficients cancel, leaving one Euler characteristic of an open rank stratum. Sections 5–7 evaluate it with the **fixed** Frobenius quadric. The rank-four contributions are

| Limiting rank | Critical matrices on stratum | Branches per matrix | Contribution | Lean verification |
|---:|---:|---:|---:|---|
| 0 | 1 | 16 | 16 | Complete |
| 1 | 8 | 8 | 64 | Complete |
| 2 | 520 | 4 | 2,080 | [Complete](lean/SP03/PlaneDegree.lean) |
| 3 | 6,816 | 2 | 13,632 | [Lower bound 512](lean/SP03/PacketBound.lean) and multiplicity checked |
| 4 | 15,600 | 1 | 15,600 | [Lower bound 560](lean/SP03/PacketBound.lean) and multiplicity checked |
| **Total** | | | **31,392** | Conditional on the last two central counts |

The displayed counts for limiting ranks three and four come from the draft's geometric calculation. In Lean a central matrix is defined by the two isotropy equations and the two infinitesimal group action tests. The paper identifies these tests with stationarity on the smooth stratum using transitivity. The formal count uses the equations directly.

Theorem 6.2 gives an all-rank finite formula. If $B_{m,r}$ are the bundle sums in Section 6, put $\gamma_0=1$ and $\gamma_n=-\sum_{j=1}^n4^j\binom nj^2\gamma_{n-j}$. Then

$$
D_m = 2^m +(-1)^{m-1}\sum_{r=1}^m\gamma_{m-r} B_{m,r}.
$$

The sums evaluate rational identities over characteristic zero. The primary run uses three prime moduli. The formal orbit bound implies that the first two suffice given the degree identity and the residues. A fourth modulus tests a different chart construction and evaluator. Both implementations use the same mathematical rule for combining two planes. [The first](code/flags.py) uses a singleton sign block for mixed charts. [The second](code/joint.py) blows up all free entries together with one rectangular factor, including in higher ranks. [Rational checks](logs/check-flags.txt) cover 116 fixed planes through rank four for the first construction and 358 through rank five for the second. The full two-plane sums were evaluated through rank four.

### A ten-parameter rank-four quotient

[Theorem 13.10](symplectic.pdf#page=86) and [Cut.rank_four](lean/SP03/CutVerified.lean) prove that **$D_4$ is the full length of a quotient by 64 quadrics in 32 variables over a rational function field in ten parameters**. Retain the diagonal and entries $(4,1),(4,2)$ of the ordinary $8\times8$ data matrix, using one-based indices. All ten entries are independent. This permits nonreduced fibers. The [exact and upper tests](lean/SP03/CutScores.lean) still require an affine rank calculation.

The [integral witness](lean/SP03/CutTen.lean) is diagonal with entries $(1,5,12,70,23,68,83,37)$. It tests the projective boundary. The [finite-field proof](lean/SP03/MarkIdeal.lean) checks that every original fourth power belongs to the homogeneous boundary ideal over $\mathbb F_{1009}$. The proof uses 42 linear pivots, 945 quartic rows and 52 explicit combinations. The [integer checker](lean/SP03/MarkPack.lean) bounds every digit before decoding it. The [transfer theorem](lean/SP03/CutTransfer.lean) normalizes any putative direction to have a unit entry and reduces it to the residue field. This proves the required exclusion over $\mathbb C$.

The [graded calculation](code/projective.py) and [direct Macaulay check](code/check_projective.py) are separate exact computations. The [Lean input generator](code/mark_lean.py) regenerates the [data](lean/SP03/MarkData.lean) and [row table](lean/SP03/MarkTable.lean) and compares them with the checked-in sources. The Lean proof uses none of the external rank measurements as hypotheses. The [negative control](code/Negative.lean) changes one target coefficient and separately tests an inadmissible carry bound. The [kernel check](logs/negative.txt) verifies rejection in both cases. See the [arithmetic log](logs/projective.txt), [affine export checks](logs/ten.txt) and [kernel replay](logs/mark-replay.txt).

From the project directory with the Python requirements installed, run

```sh
mkdir -p build/ideals
python3 code/projective.py build/projective.json
cmp certificates/projective.json build/projective.json
python3 code/check_projective.py certificates/projective.json
python3 code/mark_lean.py
python3 code/orbit.py --ten --write build/ideals 4
python3 code/check_orbit.py build/ideals/ten-4.json
```

### A fourteen-parameter specialization in rank four

[Theorem 13.9](symplectic.pdf#page=84) and [ThinDegree.lean](lean/SP03/ThinDegree.lean) give a second construction valid in arbitrary rank. Besides the diagonal, retain all strictly lower pair blocks with column number at least four. In each block row from four on, the first three blocks retain respectively the two off-diagonal entries, the right column and the bottom row. The [local determinant argument](lean/SP03/ThinMinor.lean) and [boundary proof](lean/SP03/ThinPattern.lean) preserve the length. The [rank tests](lean/SP03/ThinTest.lean), [export log](logs/thin.txt) and [kernel replay](logs/thin-replay.txt) are included. The export uses `--thin` in place of `--ten`.

### A sixteen-parameter specialization

[Theorem 13.1](symplectic.pdf#page=78) identifies the generic ED degree with the **length** of the [sparse quadratic quotient](lean/SP03/SparseDegree.lean). Take independent parameters over $\mathbb Q$ on the diagonal. In paired coordinates, also keep the full blocks $(i,j)$ with $4\le i\le m$, $j<i$ and $j\ne3$, numbering pairs from one. Set every other entry to zero. In rank three the diagonal suffices. In rank four only $(4,1)$ and $(4,2)$ are added. This leaves 16 data parameters, 64 variables and 64 quadratic equations. The proof excludes escape and allows multiple roots. Merely counting distinct solutions of this specialization could miss their multiplicities.

[Corollary 13.4](lean/SP03/SparseRanks.lean) gives two finite tests over this smaller rational function field. Let $a(d,h)$ be the rank increase when the monomials of degree at most $d$ are appended to the rows of the equation multiples through multiplier degree $h$. Retain every column, including the higher degrees in those multiples.

* $D_m\le n$ exactly when some $d,h$ give $a(d+1,h)=a(d,h)\le n$.
* $D_m=n$ exactly when some $d,h$ give $a(d+1,h)=a(d,h+1)=n$.

Run these commands in `symplectic-ed` to [export the systems](code/sparse.py) and [verify the rational certificate](code/check_sparse.py).

```sh
python3 code/sparse.py --write build/ideals --small
python3 code/check_sparse.py
```

The [run](logs/sparse.txt) checks a symbolic length of four in rank one. At the fixed diagonal $(1,2,3,4)$ the [multiplication tables](certificates/sparse2.json) and a spanning calculation give length 24. This external check is separate from the generic rank-two proof in Lean. The export includes a minor proving that 32 orbit equations are independent in rank four. The quotient length in that rank is still unevaluated.

### Splitting off a pair in every rank

[Theorem 13.14](symplectic.pdf#page=95) and [OddAll.lean](lean/SP03/OddAll.lean) give an all-rank recursion. Use two full blocks of symplectic ranks $1,n$ with jointly independent entries, and change the signs on the first pair by conjugation. The correction $q_n$ is the dimension of the odd eigenspace of the critical algebra. Lean proves

$$
 D_{n+1}=4D_n+2q_n,\qquad
 \big(\forall m\ge1,\ D_m=2^{m^2}+2^{2m-1}\big)
 \iff \big(\forall n\ge1,\ q_n=2^{n^2+1}(2^{2n-1}-1)\big).
$$

The first corrections are $q_1=4$ and $q_2=224$. The correction has its own terminating rank test. It has no known evaluation here solely in terms of smaller degrees.

For the ten-entry family [Theorem 13.12](symplectic.pdf#page=91) verifies exactly **2,176 simple fixed matrices** for the sign on the third pair. The [fixed-point proof](lean/SP03/OddSample.lean) uses all 544 rank-three matrices. [The algebra argument](lean/SP03/OddLength.lean) retains the multiplicities of all other points. Lean proves that this odd dimension equals $q_3$ from the full block family.

Let $g(d,h)$ be the dimension gained by adding the odd monomials of degrees at most $d$ to the odd multiples of the critical equations through multiplier degree $h$. The ranks here concern the original 64 entry variables with ten independent data entries. [Theorem 13.13](symplectic.pdf#page=92) and [OddFour.lean](lean/SP03/OddFour.lean) give two finite tests.

* The draft count is equivalent to $g(d+2,h)=g(d,h+2)=14\,608$ for some $d,h$.
* A strict upper bound below the conjecture is equivalent to $g(d+2,h)=g(d,h)<31\,744$ for some $d,h$.

[OddTest.lean](lean/SP03/OddTest.lean) proves soundness and eventual agreement. No cutoff pair giving either conclusion has been certified in rank four. [The separate filtered calculation](code/odd.py) gives upper bounds of 7,416 and 23,544 on the **images through degrees four and five**, respectively. These bounds leave the higher degrees uncontrolled. Run `python3 code/check_filtered.py` and `python3 code/odd.py` in the project directory. [Output](logs/odd.txt) · [Kernel replay](logs/odd-replay.txt)

The [symbolic rank calculation](code/odd_scores.py) uses polynomial coefficients over the ten independent entries. The [rational pilot](code/odd_pilot.py) uses separate row reduction at specified data, with a specialized rank-two regression. Reproduce these runs with

```sh
python3 code/odd_scores.py --limit 2
python3 code/odd_pilot.py --limit 2
python3 code/odd_syzygy.py
```

For $h=2$, the matrix has 67,224 rows, 402,784 columns and rank 62,714 over the ten-variable function field. The gains for $d=0,\dots,4$ are $0,18,540,8970,340070$. A [short verification](code/odd_syzygy.py) uses the ranks at $h=1$ in both signs and a modular computation of all 4,510 independent dependencies. [OddTransfer.lean](lean/SP03/OddTransfer.lean) checks the rank-transfer lemma using Tau Ceti. The numerical matrices and pivots are external to Lean. The default reproduction uses the short verification, while the first command above performs the longer direct elimination.

The [execution log](logs/odd-scores.txt) distinguishes the rational and symbolic calculations. The command `python3 code/odd_scores.py --blocks 2 --limit 1` switches to two full independent blocks. The option `--limit` bounds multiplier degree. Computations grow quickly as this cutoff increases.

The [matrix sizes](logs/odd-sizes.txt) explain the current limitation. The separate root and filtered certificates force $d\ge5$ and $h\ge6$ for either target above. The uncompressed row space at $h=6$ has 4,193,796,376 generating rows. The calculation in [odd_sizes.py](code/odd_sizes.py) counts them without allocation. It does not bound the size of a different certificate.

### The rank-four system in 32 variables

[Proposition 13.5](symplectic.pdf#page=81) and [OrbitLength.lean](lean/SP03/OrbitLength.lean) halve the variable count in all ranks. Lean checks inverse algebra maps. This preserves the scheme length, including at nonreduced fibers. The 16-parameter system in rank four has **64 equations of degree at most two in 32 variables**. [OrbitScores.lean](lean/SP03/OrbitScores.lean) checks both rank tests above and the [stopping criterion with recycled rows](lean/SP03/RecycleComplete.lean). The latter allows new low-degree consequences to be multiplied again at a fixed degree cutoff.

Run in `symplectic-ed` with the pinned environment.

```sh
python3 code/orbit.py --write build/ideals
python3 code/check_orbit.py build/ideals/orbit-[1234].json
python3 code/filtered.py
python3 code/check_filtered.py
```

The [exporter](code/orbit.py) stores the coefficients as rational operations on the retained parameters. The [rational verifier](code/check_orbit.py) checks the whole reconstruction and every quadratic, linear and constant coefficient at two explicit data per rank. The [run log](logs/orbit.txt) includes timings and hashes. In the JSON format a term consists of the sorted indices of a monomial and the index of its coefficient in the list of operations. All indices start at zero.

Write $H_d$ for the dimension in the sparse quotient spanned by polynomials of degree at most $d$. The [pivot calculation](code/filtered.py) and [independent check](code/check_filtered.py) for [Proposition 13.8](symplectic.pdf#page=83) give

$$
H_4\le 15\,195,\qquad H_5\le 48\,028.
$$

The [certificate](certificates/filtered.json) records pivots in degrees two through four at the diagonal $(1,\ldots,8)$ modulo 1,009. The degree-five bound uses distinct products of the quartic pivots. Both programs check the finite ranks by exact arithmetic. [The formal transfer](lean/SP03/OrbitMinor.lean) checks the implication from two nonzero minors of lifted relations. Supplying those minors to Lean remains open. The [external computation](logs/filtered.txt) bounds just the indicated subspaces. In particular, the numerical certificate of 31,186 simple roots rules out spanning by quartics. A bound of 17,635 on the codimension of the quintic subspace would suffice for disproof. That codimension is unknown.

### Counting matchings of symplectic coordinates

[Theorem 10.5](symplectic.pdf#page=47) proves a lower bound at **one common diagonal datum** with algebraically independent entries. Give each singleton weight four and each pair weight eight. The sum $L_m$ over matchings of $m$ coordinates satisfies

$$
L_0=1,\quad L_1=4,\quad L_{m+2}=4L_{m+1}+8(m+1)L_m .
$$

The [coupled solutions](lean/SP03/MatchingPair.lean) have an invertible diagonal normal direction. A [commutator calculation](lean/SP03/CrossPencil.lean) rules out a kernel of the full Jacobian in the directions [between blocks](lean/SP03/MatchingBlock.lean). The [count](lean/SP03/MatchingCount.lean) distinguishes the partner of the first coordinate using a nonzero entry, and the regular points persist to generic data. There is no assumption that a diagonal datum realizes the generic count.

Lean proves $D_m\ge L_m$ and, for positive $m,n$, the [stronger product inequality](lean/SP03/MatchingSurplus.lean)

$$
D_{m+n}-D_mD_n\ge L_{m+n}-L_mL_n\ge 8mnL_{m-1}L_{n-1}>0.
$$

The [one-crossing estimate](lean/SP03/MatchingStrict.lean) counts just those matchings with exactly one pair between the sides. In particular **$D_4\ge4D_3+576\ge1{,}216$** unconditionally in Lean. No value of $D_3$ is assumed. The [growth theorem](lean/SP03/MatchingGrowth.lean) gives $D_m^2\ge(2m)^m$. Together with the frame estimate this gives [Corollary 10.6](lean/SP03/MatchingTail.lean). For fixed positive integers $b,c$, once $m\ge(1296c^2)^{6b+1}$ the sum of all contributions $2^{m-r}E_{m,r}$ with $(6b+1)r^2\le bm$ is at most $D_m/c^m$.

### Transfer from a prime field

[Proposition 10.7](symplectic.pdf#page=50) applies to the full square system at any integer datum. [PrimeLift.generic_bound](lean/SP03/PrimeTransfer.lean) proves that a list of $t$ distinct simple zeros over $\mathbb F_p$ implies $t\le D_m$. Lean proves [the lifting step](lean/SP03/PrimeCorrection.lean), [existence](lean/SP03/PrimeLimit.lean), [uniqueness in the residue class](lean/SP03/PrimeUnique.lean), and [existence of a common embedding](lean/SP03/PrimeEmbedding.lean) into the complex numbers. It checks the [Jacobian and square-system identities](lean/SP03/PrimeSystem.lean) over coefficient rings.

The [search](code/matchings.py) and [independent verifier](code/check_matchings.py) give an auxiliary example at $p=10007$ and diagonal $(9664,5653,9730,3360,10,21,924,1982)$. The [certificate](certificates/matchings.json) stores all 1,216 matrices. The [replay](logs/matchings.txt) checks both matrix equations, every $64\times64$ Jacobian determinant and all distinctions. These particular modular inputs are checked **outside Lean**. The theorem `PrimeLift.example_transfer` takes the modular tests as hypotheses. The separate proof `Matching.rank_four` requires no list.

```sh
python3 symplectic-ed/code/matchings.py --check
python3 symplectic-ed/code/check_matchings.py
```

### Certifying the generic count at one prime

[Theorem 10.8](symplectic.pdf#page=50) and [PrimeFiber.certificate_iff](lean/SP03/PrimeCompleteness.lean) give a necessary and sufficient test for `GenericCount m n`. Put

$$
R=(U-X)^\top XJ,\qquad F_U(X)=X^\top JX-J+R+R^\top .
$$

For one prime $p$ and one datum $u$ over $\mathbb F_p$, the test needs the following checks.

1. Supply integral polynomials $q_i(U,t,Y)$ with $q_i(U,t,tX)\in(F_U(X))$ over $\mathbb Z[U,t,X]$. For each coordinate, a power of $Y_j$ must belong to $(q_i(u,0,Y))$. These [relations](lean/SP03/PrimeRaw.lean) exclude every solution with a pole over the chosen residue class.
2. Show the full Jacobian determinant is a unit in $\mathbb F_p[X]/(F_u)$. An inverse modulo the equations suffices.
3. Compute the [rank increases](lean/SP03/PrimeTest.lean) for monomials through degree $d$ appended to all equation multiples through multiplier degree $h$. Verify $a(d+1,h)=a(d,h+1)=n$.

Lean proves a [bijection](lean/SP03/PrimeExact.lean) with the geometric residue fiber and [equality with the quotient dimension](lean/SP03/PrimeQuotient.lean). A fixed integer datum and fixed relations work for all sufficiently large primes, with eventual success of the rank test. The proof gives no small size bound for the witnesses. **There is no passing rank-four witness in this project.**

[Proposition 10.9](symplectic.pdf#page=52) illustrates the geometric test. At $u=\operatorname{diag}(1,0)$ over $\mathbb F_3$, [Lean proves](lean/SP03/PrimeOne.lean) that the prime field has no solution. Over an algebraic closure the fiber has four simple points. The quotient dimension is four. Four identities on the complex incidence exclude escape and give another proof of $D_1=4$.

The separate [polynomial check](code/check_prime_one.py) doubles the four relations to give integral ideal identities, tests all four boundary cubes, and verifies a Jacobian inverse over $\mathbb F_3$. It obtains $a(3,3)=a(2,4)=4$. Run `python3 symplectic-ed/code/check_prime_one.py` from the workspace root. This [rank calculation](logs/prime-one.txt) is external to Lean. The kernel proof counts the geometric points directly.

### Regular points on a common diagonal

[Theorem 10.10](symplectic.pdf#page=52) and [Theorem 10.12](symplectic.pdf#page=55) give the unconditional Lean bounds

$$
 D_3\ge544,\qquad D_4\ge4D_3+5696\ge7872,\qquad D_m^4\ge (3m^3)^m.
$$

At every algebraically independent complex diagonal of rank three, the list contains 160 matching solutions and 384 solutions whose first row meets both other coordinate pairs. The kernel checks [four symmetric block diagonal seeds](certificates/triples.json) and [two further pairs](certificates/dense_triples.json) at three data modulo 17. The [lifting proof](lean/SP03/PrimeNewton.lean) and [symmetry proof](lean/SP03/DenseLift.lean) give [256 plus 64 distinct points](lean/SP03/TripleSupply.lean).

[Four further seeds](certificates/asymmetric.json) are simple at one common diagonal modulo 14,564,399. Each uses 36 Jacobian preimages. The [lift](lean/SP03/AsymLift.lean) preserves the inequality $X_{12}^2\ne X_{21}^2$ and six nonzero entries. Paired signs, transpose and reflection give [16 points per seed](lean/SP03/AsymAction.lean), separated from both previous families. [AsymCount.lean](lean/SP03/AsymCount.lean) joins the lists. The proof of the lower bound uses only the modular inputs. The [discovery run](logs/asymmetric.txt) tracked 543 starting approximations, with 55 failed paths, and used 2,400-bit refinement and rational reconstruction for prime selection.

The [attachment lemma](lean/SP03/FanChoices.lean) uses a regular solution on a whole line of diagonal normal displacements. It places a block with $r$ neighbors next to any list of $l$ regular points available at every independent complementary diagonal. The number obtained in rank $n+r+1$ is $\binom{n+r}r8^rl$. Lean checks [three-pair](lean/SP03/PacketLine.lean) and [four-pair](lean/SP03/QuartetLine.lean) inputs and the [disjointness proof](lean/SP03/QuartetBridge.lean). The latter adds 512 more points at rank four. The [recurrence](lean/SP03/QuartetBound.lean) starts at $1,4,24,544$. With $c_n=384$ for $n\le1$ and $64$ otherwise,

$$
\begin{aligned}
R_n&=8(n+3)Q_{n+2}+c_n\binom{n+3}2Q_{n+1}+512\binom{n+3}3Q_n,\\
Q_{n+4}&=4Q_{n+3}+R_n,\qquad D_{n+4}\ge4D_{n+3}+R_n .
\end{aligned}
$$

This is a recurrence for lower bounds. It yields $Q_4=7872$, $Q_5=112384$ and $Q_6=1235456$. [QuartetGrowth.lean](lean/SP03/QuartetGrowth.lean) proves the all-rank estimate above. For every integer $k>0$ and $m\ge16384^k$ the [total share](lean/SP03/QuartetTail.lean) of limiting ranks with $6kr^2+m\le3km$ is at most $(m+1)/2^m$. The [external rank-four certificate](logs/extra.txt) gives the stronger numerical lower bound 31,186 outside Lean.

### The exact degree in rank three

[Proposition 13.7](symplectic.pdf#page=82) treats the set of distinct points at an independent diagonal. [CensusCard.lean](lean/SP03/CensusCard.lean) proves that 544 is exact generically if and only if that set has at most 544 points. This uses both length preservation and the 544 regular solutions. The [three nonidentity sign changes](lean/SP03/CensusFixed.lean) each fix 96 matrices, of which [64 are common](lean/SP03/CensusCommon.lean). The union has size 160. Let $N$ be the number of orbits of the remaining points. [CensusOrbit.lean](lean/SP03/CensusOrbit.lean) gives $N\ge96$ and $D_3=544\iff N\le96$. The upper bound now follows from the support calculation below.

[The separating label](lean/SP03/CensusValue.lean) is the product of the four formal linear factors $T-\sum z_{ij}(gX)_{ij}$ over the paired sign group. [CensusPolynomial.lean](lean/SP03/CensusPolynomial.lean) proves that the least degree of a nonzero polynomial over $\mathbb C[z_{ij},T]$ annihilating all free labels equals $N$. The exact count proves that this minimum is 96 without expanding a product over the orbits.

[Theorem 13.11](symplectic.pdf#page=87) and [TriangleTotal.lean](lean/SP03/TriangleTotal.lean) prove **$D_3=544$ and $E_{3,3}=280$**. The main statement `SP03.rank_three : SP03.GenericCount 3 544` concerns generic complex data in the original matrix equations. It has no extra hypotheses. [The proof](lean/SP03/TrianglePatterns.lean) splits the free locus into the following cases.

| Support per edge | Patterns | Reduced solutions per pattern, at most | Sign choices, at most | Matrices, at most |
|---|---:|---:|---:|---:|
| One colour | 16 | 4 | 4 | 256 |
| Two colours | 8 | 1 | 8 | 64 |
| Four colours | 1 | 4 | 16 | 64 |

[Linearization](lean/SP03/TriangleWide.lean) and [a quartic eliminant](lean/SP03/TriangleResultant.lean) give the first and last rows. For the middle row, [transport](lean/SP03/TriangleTwist.lean) reduces to one symmetric support. A [homogeneous direction](lean/SP03/TriangleDirection.lean) and a [quadratic identity](lean/SP03/TriangleVanishing.lean) prove the vanishing of a leading coefficient in characteristic zero. A separate [nonvanishing test](lean/SP03/TriangleUnique.lean) proves uniqueness. The upper bound $160+256+64+64=544$ matches the simple lower witnesses, and the diagonal has generic length by Theorem 13.1.

The [matrix calculation](code/triangle.py) rebuilds all 19 inverse tables directly from the group equations. [Symbolic elimination](code/triangle_direction.py) recovers the direction. See the [calculation log](logs/triangle.txt) and [Lean kernel replay](logs/triangle-replay.txt). The modular arithmetic and the direction identities used by the proof are verified inside Lean.

```sh
python3 symplectic-ed/code/triangle.py
python3 symplectic-ed/code/triangle_direction.py
```

Run the [modulo 17 searches](logs/triples.txt), negative controls, independent checks, and [rational line reconstruction](logs/mobile.txt) from the workspace root.

```sh
python3 symplectic-ed/code/triples.py
python3 symplectic-ed/code/dense_triples.py
python3 symplectic-ed/code/check_triples.py
python3 symplectic-ed/code/test_triple_verifier.py
python3 symplectic-ed/code/check_asymmetric.py
python3 symplectic-ed/code/asym_lean.py
python3 symplectic-ed/code/mobile.py
```

To repeat the optional numerical discovery from the pinned archive, run the following in the project directory. The [independent arithmetic check](code/check_asymmetric.py) and the Lean proof do not use the archive.

```sh
python3 code/inputs.py build/data
python3 code/asymmetric.py build/data/rank3.npz
```

The [negative controls](logs/triple-tests.txt) duplicate a point or alter a matrix or a Jacobian preimage in memory. The independent checker rejects each change.

### Computing the degree from a single Stein coordinate

[Theorem 2.1](symplectic.pdf#page=5) and [Corollary 2.2](symplectic.pdf#page=7) give a second route to the total degree, independent of the weighted degeneration. The [forward and inverse maps](lean/SP03/SteinFiber.lean) preserve the entire critical set over independent data. The [normalized theorem](lean/SP03/SteinLift.lean) takes three blocks $b,c,d$ whose entries are jointly algebraically independent over $\mathbb Q$. The [spectral test](lean/SP03/SteinSpectrum.lean) excludes exactly the matrices with a reciprocal pair of eigenvalues, including the self-pairs at $1$ and $-1$.

Let $M=C\otimes C-I$ and $q=\det(C+I)\det M$. The [polynomial numerator](lean/SP03/SteinNumerator.lean) $F$ equals $q^2\Psi_{b,c}(C)$ when $q\ne0$. The square system is

$$zq-1=0,\qquad F-q^2d=0.$$

Lean proves [generic simplicity](lean/SP03/SteinSimple.lean), [ordinary quotient dimension](lean/SP03/SteinSymbolic.lean) and [the field property](lean/SP03/SteinField.lean). Equivalently, the [field index](lean/SP03/SteinDegree.lean) of the substitution $(b,c,C)\mapsto(b,c,\Psi_{b,c}(C))$ is $D_m$.

The [separation theorem](lean/SP03/SteinSeparate.lean) proves that **any one diagonal entry** distinguishes the whole independent fiber. The [primitive element proof](lean/SP03/SteinPrimitive.lean) identifies $D_m$ with the degree of its irreducible minimal polynomial over $\mathbb Q(b,c,d)$. In particular, for $m=4$ the check has 17 unknowns over 48 independent parameters.

- `Stein.four_single_diagonal` characterizes the proposed count by one degree-31,392 modulus and residues for the 17 unknowns, with $C_{11}=t$ modulo the polynomial. Lean uses index zero for this entry.
- `Stein.rank_four_test` needs just the equations at that degree to disprove the conjecture by divisibility. The coordinate normalization can be dropped for that purpose.
- `Stein.four_upper` characterizes $D_4<65{,}664$ by a nonzero polynomial of degree at most 65,663 in $t$ that vanishes identically after $d=\Psi_{b,c}(C)$ and $t=C_{11}$.

**These are equivalences or conditional tests.** The rank-four polynomial and residues are still missing. The [specialized example](certificates/diagonal.json) concerns $m=2$. Its [independent verifier](code/check_diagonal.py) checks a squarefree degree-24 polynomial, all denominator inverses, the Stein equations, split symplectic stationarity and the full Jacobian by arithmetic in $\mathbb Q[t]/(p)$. This is an external check on the 24 distinct simple matrices at the stated datum. It supplies no upper bound. The [discovery program](code/diagonal.py) and [run log](logs/diagonal.txt) record its provenance.

### A smaller quotient algebra for every limiting rank

[Theorem 9.16](symplectic.pdf#page=41) replaces a rank-$r$ central matrix by two $r$ by $r$ matrices $X,Y$. Their symmetric parts $K,L$ are the two Gram matrices and their skew parts $S,T$ are normal multipliers. Let $E$ be the first $r$ columns of the identity and put $P=EE^\top$. Solve

$$
 AK+JAS+PA-UB=E,\qquad BL+JBT-U^\top A=0 .
$$

The linear operator on $(A,B)$ has size $4mr$. Write $d$ for its determinant and $A_0,B_0$ for its two Cramer numerators. Set the two square errors to zero and impose the reciprocal equation

$$
\begin{aligned}
 A_0^\top A_0-d^2 L+A_0^\top J A_0&=0,\\
 B_0^\top B_0-d^2 K+B_0^\top J B_0&=0,\\
 z\,d\det(E^\top A_0)\det(B_0^\top E)&=1.
\end{aligned}
$$

The [determinant argument](lean/SP03/GaugeGuard.lean) applies at every central point over independent data. The [inverse maps](lean/SP03/GaugeDegree.lean) recover $Z=A_0 B_0^\top/d^2$. The [dual-number proof](lean/SP03/GaugeSimple.lean) proves regularity including the reciprocal variable. Over $\mathbb Q(\mathbf U)$ the [ordinary quotient](lean/SP03/GaugeQuotient.lean) is a [field](lean/SP03/GaugePrimitive.lean) of dimension $E_{m,r}$, generated by $\operatorname{tr}(\mathbf U^\top\mathbf U)-\operatorname{tr}(LK)$.

| $m=4$ | Pencil size | Variables including $z$ | Degree bound for each matrix entry in the two errors | Quotient dimension |
|---:|---:|---:|---:|---:|
| $r=2$ | 32 | 9 | 65 | 520, verified |
| $r=3$ | 48 | 19 | 97 | 6,816, proposed |
| $r=4$ | 64 | 33 | 129 | 15,600, proposed |

[Corollary 9.17](lean/SP03/GaugeCertificate.lean) gives a completeness test. Supply the variables modulo a polynomial of positive degree over the symbolic field and check the equations. Its degree is then a multiple of $E_{m,r}$. Checking that the generator equals the residue class of the indeterminate forces equality. [Corollary 12.14](symplectic.pdf#page=77) proves the dimension of the nine-variable quotient in every ambient rank. It also shows that arbitrary symbolic residue solutions of modulus degrees 6,816 and 15,600 for the two remaining systems would imply $D_4\le31{,}392$. Given such solutions, the separate lower bound $D_4>24{,}576$ would force equality by divisibility. The theorem `weak_four` in [PlaneConsequences.lean](lean/SP03/PlaneConsequences.lean) checks the implication. There are no such explicit higher-rank certificates in this repository. The [polynomial bound](lean/SP03/GaugeBound.lean) $E_{m,r}\le(8mr+1)^{2r^2}$ is useful at fixed $r$ as $m$ increases. It implies that [every bounded set of limiting ranks](lean/SP03/GaugeTail.lean) accounts for an asymptotically vanishing fraction of $D_m$. It is too large to settle $D_4$.

To regenerate and check the ten [integer examples](certificates/frames.json), run

```sh
python3 symplectic-ed/code/frames.py
python3 symplectic-ed/code/check_frames.py
```

The [generator](code/frames.py) uses SymPy and Python's Random with seed 20261219. The [independent replay](code/check_frames.py) uses FLINT integer determinants with the frame variables retained. It checks the rank, both central tests, the corner, the open condition and the full Jacobian. The [log](logs/frames.txt) records timings, memory, a singular test at a special datum and one regular point for each $1\le r\le m\le4$. These points belong to separate data sets. The replay gives no count of an entire fiber.

### Verified lower bounds in each limiting rank

Theorem 9.10 and [DiagonalLower.lean](lean/SP03/DiagonalLower.lean) give an unconditional constraint for every $0\le r\le m$.

$$
 E_{m,r}\ge 2^r\binom mr,\qquad 2^{m-r}E_{m,r}\ge 2^m\binom mr.
$$

The [diagonal specialization](lean/SP03/DiagonalSlice.lean) clears denominators in the central eliminant and removes its common power of the off-diagonal scale. The [transfer argument](lean/SP03/DiagonalTransport.lean) produces a different root of the resulting nonzero polynomial for every signed selection of $r$ coordinate pairs. The proof allows the real neighbourhood of nearest points to vary with the selection. It does not assume the diagonal matrix has a generic number of critical points.

The [block specialization theorem](lean/SP03/CentreConvolution.lean) strengthens this estimate. Theorem 9.11 gives a separate convolution inequality at every limiting rank.

$$
E_{m+n,r}\ \ge\ \sum_{i+j=r} E_{m,i} E_{n,j},\qquad 0\le i\le m,\quad 0\le j\le n.
$$

The proof uses one nonzero limiting polynomial for all the splittings of $r$. The [two polynomial parameters](lean/SP03/CentralArcs.lean) allow the proof to include pairs where a direct substitution into the original relation would give zero in every coefficient. Derivations separate the values of distinct block pairs, even when the two splittings differ.

With $m=2a+b$, $b=0,1$, the [coefficient bound](lean/SP03/RankProfiles.lean) and [discriminant bound](lean/SP03/CollisionProduct.lean) in Corollary 9.12 give

$$
 E_{m,r}\ge[x^r]\, (1+4x+12x^2)^a(1+2x)^b,\qquad
 \operatorname{ord}_s\operatorname{disc}_T H_s\ge44^a6^b-24^a4^b .
$$

At $m=4$ this raises the verified lower bounds for the last three counts from $24,32,16$ to **$40,96,144$**, and the discriminant bound from $1040$ to **$1360$**. Summing these three estimates with the branch weights yields $D_4\ge576$. Combining the exact two-plane count and the rank-three regular list improves the estimates to **$520,512,560$**, giving $D_4\ge3744$ by these terms alone and discriminant order at least **7,952**. The four-step recurrence gives the stronger total degree bound above. These proofs are independent of the geometric calculation.

### The exact rank-two contribution in every ambient dimension

[Theorem 12.1](symplectic.pdf#page=61) gives an exact count on a class of central matrices at independent diagonal data. Suppose $Z=AB^\top$ with two columns per frame, $A^\top A=I$ and $B^\top B$ diagonal with distinct nonzero entries. Require at least four different coordinate pairs $\{i,m+i\}$ to contain a nonzero row of $Z$. Then the number of such central matrices is exactly $128\binom m4$. The [formal statement](lean/SP03/FourCentres.lean) uses these same hypotheses. It includes singular candidates in the initial search and proves regularity for the normalized equations.

[Theorem 12.13](symplectic.pdf#page=74) and [PlaneDegree.lean](lean/SP03/PlaneDegree.lean) give the exact generic count

$$
 12\binom m2+80\binom m3+128\binom m4=E_{m,2} \qquad (m\ge2).
$$

[Theorem 12.4](symplectic.pdf#page=65) supplies the lower bound. In rank four it counts 72 matrices on two pairs, 320 on three pairs and 128 on four pairs. The proof below shows that these exhaust the diagonal fiber and that all nearby fibers have the same count.

* [Frame equations](lean/SP03/PlaneSystem.lean) with a fixed normalization allow coincident eigenvalues of a Gram matrix. [Kernel checks](lean/SP03/PlaneProofs.lean) cover 12 points on two pairs and 80 on three pairs over $\mathbb F_{103^2}$. Each full Jacobian has an inverse certificate.
* [Lifting](lean/SP03/PlaneLift.lean) on the active pairs and [extension by zero](lean/SP03/PlaneSupport.lean) preserve simplicity. The [supply proof](lean/SP03/PlaneSupply.lean) transports all the lists to one independent diagonal. [Disjoint neighborhoods](lean/SP03/PlaneUnion.lean) allow a simultaneous perturbation to a single independent full datum.

* The [normalized system](lean/SP03/SliceSystem.lean) uses the diagonal Gram entries, two skew multipliers and the two frames. The [signed cover](lean/SP03/SliceCount.lean) has $2^r r!$ frames per central matrix over independent full data. [Simultaneous perturbation](lean/SP03/SliceMove.lean) and [elimination](lean/SP03/SliceReduce.lean) give $2^r r! E_{m,r}\le (8mr)^{r^2}$. The unperturbed linear equations are singular at every nonempty frame solution.
* [FourCell](lean/SP03/FourCell.lean) and [FourSystem](lean/SP03/FourSystem.lean) split the normalized equations at diagonal data into four-entry systems with a common set of four parameters. [FourData](lean/SP03/FourData.lean) checks rational kernel vectors, the squared amplitudes and inverse matrices. [FourSimple](lean/SP03/FourSimple.lean) proves simplicity by dual numbers.
* For a choice of four pairs and one index in each, [FourExact](lean/SP03/FourExact.lean) proves completeness of the 64 normalized solutions, using two parameter signs and four amplitude signs. There are 16 orientations per subset and eight frames per matrix. [FourPersist](lean/SP03/FourPersist.lean) lets the list survive a common perturbation to independent full data. This step preserves a lower bound only.
* [Corollary 12.3](lean/SP03/SliceTail.lean) shows that for each fixed positive $k$ the ranks with $3kr^2+m\le km$ contribute at most $(m+1)D_m/2^m$ when $m\ge64^k$. This includes growing ranges of limiting ranks.

The two-plane proofs require no numerical solver. Reproduce both the rational and finite-field calculations inside this directory with the following commands.

~~~sh
python3 code/four_cells.py
python3 code/check_four_cells.py
python3 code/plane_seeds.py
python3 code/plane_lean.py
python3 code/check_planes.py
python3 code/check_trio.py
~~~

The [seed generator](code/plane_seeds.py) uses the pinned NumPy and python-flint versions. The [table encoder](code/plane_lean.py) checks the packed Lean inputs against [planes.json](certificates/planes.json). The [independent verifier](code/check_planes.py) uses only Python integers. The [modular run](logs/planes.txt) records inputs, times and peak resident bytes on Darwin. These table checks verify simplicity and separation. The additional completeness arguments appear below. The [independent symbolic check](code/check_trio.py) expands the cell determinant and cofactor identities and checks both Cramer witnesses over the rationals. Its [run log](logs/trio.txt) records versions, exact outputs, elapsed seconds and peak resident bytes on Darwin.

[Certificate](certificates/four_cells.json) · [Rational replay](logs/four-cells.txt) · [Kernel replay](logs/kernel-replay.txt)

### Completeness at diagonal and generic data

Let $D$ have $2m$ algebraically independent diagonal entries over $\mathbb Q$. The [diagonal decomposition](lean/SP03/PlaneDecomposition.lean) counts **all** rank-two central matrices at $D$ in terms of one smaller set $\mathcal T$. This is the rank-two fiber at an independent six-entry diagonal, restricted to matrices using all three coordinate pairs. No finiteness assumption on $\mathcal T$ is needed.

| Occupied pairs of rows | Number at $D$ | Reason |
|---|---:|---|
| Two | $12\binom m2$ | [Restriction to occupied pairs](lean/SP03/PlanePieces.lean) and the [rank-two count](lean/SP03/PlaneEnumerate.lean) |
| Three | $80\binom m3$ | [Classification and count](lean/SP03/TrioUpper.lean) on six coordinates |
| At least four | $128\binom m4$ | [Elimination](lean/SP03/PlaneEliminate.lean) and [automatic normalization](lean/SP03/PlaneLarge.lean), even without a Gram hypothesis |

[Theorem 12.5](symplectic.pdf#page=67) gives disjoint compact neighborhoods of the listed matrices. Each contains exactly one such matrix at every nearby datum. [Lemma 12.6](lean/SP03/PlaneDiagonal.lean) excludes finite limits of smaller rank. Neither statement excludes escape to infinity.

For $m\ge3$, [Corollary 12.8](symplectic.pdf#page=69) gives an equivalence. Equality in the lower bound for $E_{m,2}$ holds precisely if

1. $\mathcal T$ has 80 elements, and
2. one fixed compact set contains **every** rank-two center for arbitrarily close full data with algebraically independent entries.

[Theorem 12.11](symplectic.pdf#page=72) proves condition 2 for every $m$. [Theorem 12.12](symplectic.pdf#page=74) proves $\mathcal T$ is finite. [Theorem 12.13](symplectic.pdf#page=74) proves condition 1 by counting two classes. The [compactness criterion](lean/SP03/PlaneCompact.lean) then gives a uniform bound and the exact count at every datum in a neighborhood. In rank four the diagonal count is $200+4\cdot80=520$.

The resulting Lean equivalences, with $\mathcal T$ evaluated at any six independent entries, are

$$
 E_{m,2}=12\binom m2+80\binom m3+128\binom m4
 \ \Longleftrightarrow\ E_{3,2}=116
 \ \Longleftrightarrow\ \#\mathcal T=80
 \qquad (m\ge3).
$$

* [Theorem 12.9](lean/SP03/PlaneEscape.lean) uses coefficient derivations and opposite nonzero blocks to force any pole to have rank-two leading coefficient with both Gram matrices zero. A graph on its occupied pairs needs at least four vertices.
* [Theorem 12.10](lean/SP03/PlaneTransfer.lean) transfers integrality of one entire formal fiber to a common compact set along a polynomial path. It uses [coordinate products](lean/SP03/PlaneRoots.lean), denominator cancellation and Cauchy's root bound.
* [Theorem 12.11](lean/SP03/PlaneProper.lean) excludes wider poles. For each frame the [skew commutator is nonzero](lean/SP03/PlaneSound.lean) by a two-neighbor test. [A polynomial identity](lean/SP03/PlaneTransport.lean) recovers two symmetric multipliers whose diagonal entries vanish in a suitable basis. Their scalar product matrix contradicts the [four-pair spectral test](lean/SP03/PlaneForced.lean).

* [Three occupied pairs](lean/SP03/TrioSplit.lean) admit an exhaustive split by the spectrum of the Gram product $KL$. In the distinct case the [cofactor identity](lean/SP03/TrioDefect.lean) forces $s^2=uvt^2$. Three [signed lines](lean/SP03/TrioSigns.lean) fix the parameters up to one sign. Three moments fix the squared amplitudes. There are at most 512 normalized frames, with eight frames per matrix.
* [Repeated eigenvalues](lean/SP03/TrioScalar.lean) force $KL=uI$. The [row norms](lean/SP03/TrioMass.lean) and [triangle equations](lean/SP03/TrioTriangle.lean) give at most 32 aligned frames. Each matrix has at least two. The upper bounds of 64 and 16 must both be attained because the certified list has 80 matrices. [PlaneDegree.lean](lean/SP03/PlaneDegree.lean) proves the count on a principal open of the full data space.

### Certifying the degree with a graph equation

[Theorem 9.13](lean/SP03/GraphGrid.lean) replaces ideal membership with polynomial substitution and finite rational linear algebra. Generate a symplectic matrix $X$ as a product of $4m$ transvections. For a free matrix $M$ form $W=J_m X(M-M^\top)$, $U=X+W$, and $T=q(W)$. [The graph parametrization](lean/SP03/IncidenceChart.lean) covers every critical pair after recording its data and distance. If $F(U,T)$ has the least total degree among nonzero polynomials vanishing on this graph, then **$\deg_T F=D_m$**. A finite grid of parameters suffices at each total degree. The proof of termination does not imply efficiency.

[Corollary 9.14](lean/SP03/GraphSpecialization.lean) gives a shorter exact certificate. Prove a global graph identity and find one specialization that preserves the degree in $T$ and makes the polynomial irreducible. Lean proves that every graph identity is divisible by the primitive one before specializing. A count of the roots of one specialized system is insufficient.

[Proposition 9.15](lean/SP03/GraphPlane.lean) checks both requirements for $m=1$. At $U=\operatorname{diag}(1,2)$ the distance polynomial specializes to $T^4-15T^3+31T^2-45T+9$. Lean checks [irreducibility by reduction modulo two](lean/SP03/GraphQuartic.lean) and derives `GenericCount 1 4` without using the prior rank-one count.

The [discovery program](code/graph.py) and [independent exact check](code/check_graph.py) run with the pinned Python dependencies. The [118-term polynomial](certificates/graph.json) was reconstructed from the nullspace of a $1335\times1287$ evaluation matrix over $\mathbb F_{65537}$. The [rank-four trial](logs/graph.txt) found full column rank at total degree two. The nonzero minor lifts because the sampled entries are reductions of integer evaluations. This trial has no bearing on the proposed numerical discrepancy. The row ranks are external to Lean. The rank-one identity and its irreducible specialization are fully proved in Lean.

```sh
python3 symplectic-ed/code/graph.py
python3 symplectic-ed/code/check_graph.py
```

### A formula for the rank-two stratum

Section 11 derives the following quartics for $m\ge2$.

$$
B_{m,2}=-\frac{2m(m-1)}{3}(8m^2-32m+35),\qquad
E_{m,2}=\frac{2m(m-1)}{3}(8m^2-20m+17).
$$

The [symbolic calculation](code/two.py) works over rational functions in two variables and sums both infinite tails exactly. A [second calculation](code/check_two.py) starts from individual fixed charts and evaluates the finite residues for $2\le m\le8$. Both use exact arithmetic. The [log](logs/two.txt) reports the inputs and results. These are intersection calculations. Neither procedure searches for critical points.

Lean checks [the diagonal sum for every size](lean/SP03/TwoDiagonal.lean) starting at the three bivariate rational functions. At $m=4$ it also checks the [four-variable contraction](lean/SP03/TwoBox.lean) directly from [the polynomial tensor identities](lean/SP03/TwoTensor.lean), obtaining $-2168+2(1616)-1344=-280$. The [matrix proof](lean/SP03/PlaneDegree.lean) gives $E_{4,2}=520$ unconditionally. The [independent arithmetic identity](lean/SP03/PlaneConsequences.lean) identifies the rank-two contraction with the bundle sum assuming the cone equations. Under those equations [TwoCentre.lean](lean/SP03/TwoCentre.lean) then gives

$$
 E_{4,2}=520,\qquad D_4=23\,184+4B_{4,3}-B_{4,4}.
$$

Lean proves that the combination equals $8\,208$ by the symmetric count and the signed index comparison. The conjecture would require $42\,480$. The separate geometric calculation of each index is outside this proof.

The initial experiment verified **31,186** disjoint simple roots, including [three additions](certificates/extra.npz). The extended check above raises the count to **31,318** and uses the same complex dyadic datum.

## Reproduce the results

Run from the Mathematics workspace root with the pinned Lean toolchain, a C++17 compiler, Python, and TeX Live with `latexmk`, AMS classes, Latin Modern, `enumitem`, `microtype`, and `booktabs`. Exact versions are in [versions.txt](logs/versions.txt). The project uses the root [toolchain](../lean-toolchain), [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json). Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c) is pinned in the manifest. The repository vendors four modules from [ATLAS MathlibExt](https://github.com/facebookresearch/atlas-lean/tree/2c163d1726640a0c4d5b9d63562abacdad0382d8/library/MathlibExt), including the Puiseux and eigenbasis theorems. See [provenance, upstream hashes and the Lean 4.37 compatibility patch](lean/vendor/atlas/PROVENANCE.md).

```sh
python3 -m venv symplectic-ed/.venv
. symplectic-ed/.venv/bin/activate
python3 -m pip install -r symplectic-ed/requirements.txt
lake exe cache get
sh symplectic-ed/check.sh
```

The check runs the Lean project, dependency audit, the raw rank-one test, both rank-two certificate generators and the independent minor test, the matching and three-coordinate searches and replays, both graph calculations, the diagonal generator and exact verifier, the derivative verification checks, the rank-two rational functions and finite residues, algebra and chart tests, both finite sums and typesetting. For the full root replay as well, use

```sh
SP03_DATA="$PWD/symplectic-ed/build/data" sh symplectic-ed/check.sh
```

The optional replay fetches missing Holden data from a pinned public GitHub commit and checks [SHA-256 digests](certificates/SHA256SUMS) before use. The data cache in `build/data` is ignored by Git. The numerical experiments do not run during the degree computation.

To make a standalone project with only the SP03 Lake target, use `python3 symplectic-ed/code/package.py` from the workspace root. Add `--with-data` after downloading the four pinned inputs to include the local replay cache in `symplectic-ed/build/SP03.zip`. The archive retains the original Lean pins. The standalone audit covers SP03 and the imported Tau Ceti and MathlibExt modules. The archived workspace log also includes other projects.

### Exact proof of rank two

[RankTwo.lean](lean/SP03/RankTwo.lean) proves `SP03.rank_two_generic : SP03.GenericCount 2 24` without hypotheses or external arithmetic results. It uses three separate constructions.

1. Two symplectic planes give 16 solutions. Eight more regular solutions mix the planes at a single block datum. [The perturbation proof](lean/SP03/PartialBlocks.lean) keeps the two families separate on a common generic fiber.
2. The projective equations have at least eight distinct points at infinity for some algebraically independent complex data. [The construction](lean/SP03/Boundary.lean) starts from eight regular solutions in two parameters and applies the implicit function theorem.
3. The [linear rank tests](lean/SP03/TernaryTests.lean) bound every finite list of projective solutions by 32. In the hyperplane section $t=X_{44}$, the successive bounds come from 14, 8, 1 and 0 selected coordinates in degrees two through five. Linear evaluations have dimension at most 9. Polynomial minors transfer these bounds from the field with three elements to independent data over the complex numbers. The fourth-degree evaluation space then contains all point indicators. Thus $D_2+8\le32$. The lower bound proves equality.

The files generated by [mixed.py](code/mixed.py) and [ternary.py](code/ternary.py) contain proofs checked by Lean. Compiling them requires only the pinned Lean dependencies. The separate [certificate modulo 1009](certificates/macaulay.json) uses the section $t=X_{31}$. [The independent integer checker](code/check_macaulay.py) verifies its two minors and 32 selectors. `Projective.rank_two_of_finite` is a conditional alternative using that field. The unconditional theorem uses the smaller field and does not rely on this alternative.

### Verified weighted degeneration in every rank

The [series count](lean/SP03/SeriesData.lean) works with a complex datum $U$ whose entries are algebraically independent over $\mathbb Q$. Let $F$ be the Hahn field of series with complex coefficients and well-ordered support in $\mathbb Q$. Take **all** critical matrices $X$ over $F$ for the datum $U/s$, where $s$ is the monomial of exponent one. Lean proves that there are exactly $D_m$ such matrices. Every $sX$ has only nonnegative exponents. Its constant term $Z$ satisfies $Z^\top J Z=ZJZ^\top=0$ and both infinitesimal symplectic stationarity tests. In particular $\operatorname{rank} Z\le m$.

The [theorems in Strata.lean](lean/SP03/Strata.lean) under `SP03.Series` count solutions before taking constant terms. Two different lifts with the same $Z$ count separately. The theorem `weight_spec` identifies $w_{m,r}$ with the cardinality of this rank-$r$ subset for **every** independent datum. The theorem `degree_by_rank` has no hypotheses and proves

$$
w_{m,0}=2^m,\qquad D_m=2^m+\sum_{r=1}^m w_{m,r}.
$$

The [lifting proof](lean/SP03/Lifting.lean) constructs a Hahn series from compatible coefficients and proves uniqueness. [SeriesVertex.lean](lean/SP03/SeriesVertex.lean) proves the exact zero-limit bijection with the linear critical points under a generic splitting condition. [Conjugacy.lean](lean/SP03/Conjugacy.lean) and [Strata.lean](lean/SP03/Strata.lean) remove that condition from the count. A separate [analytic proof](lean/SP03/Vertex.lean) gives exactly $2^m$ distinct complex analytic branches in a fixed neighborhood of zero on a principal open. It uses the maximum absolute entry for the ball, leaving the ordinary-transpose objective unchanged.

The [complete degeneration theorem](lean/SP03/WeightedDegree.lean) evaluates the multiplicity above **every** central matrix. For each independent datum and each central $Z$ of rank $r$, the set `Above U Z` is in bijection with `Fin (2^(m-r))`. Every scaled solution belongs to the ordinary power series ring. The coefficients at degrees zero and one determine it. No analytic convergence assertion is needed.

1. [Unramified.lean](lean/SP03/Unramified.lean) proves the support and uniqueness assertions. The [transverse bijection](lean/SP03/LocalCorrespondence.lean) records the projection of the first coefficient between two symplectic subquotients. A quadratic perturbation followed by a homomorphism of coefficient fields realizes every allowed first coefficient.
2. [CentralDifferential.lean](lean/SP03/CentralDifferential.lean) proves that a derivation varying the datum in a normal direction kills $Z$. [FixedFrames.lean](lean/SP03/FixedFrames.lean) uses Tau Ceti's symplectic basis theorem over the resulting field of constants. [SmallerData.lean](lean/SP03/SmallerData.lean) proves algebraic independence of the smaller datum, and [TransverseCount.lean](lean/SP03/TransverseCount.lean) applies the independent linear count.
3. [CentreOpen.lean](lean/SP03/CentreOpen.lean) proves `weighted_generic` on a common nonempty principal open of ordinary complex matrices. It uses Chevalley's theorem and a polynomial witness for exact rank. The generalized inverses serve only as witnesses. Distinctness and cardinality are tested on the original central matrices.

For $E_{m,r}$ defined by the central equations, Lean proves

$$
D_m=\sum_{r=0}^m 2^{m-r} E_{m,r},\qquad E_{m,0}=1,\quad E_{m,1}=2m.
$$

[PlaneDegree.lean](lean/SP03/PlaneDegree.lean) proves $D_3=264+E_{3,3}$ and $D_4=2160+2E_{4,3}+E_{4,4}$. The remaining combination $2E_{4,3}+E_{4,4}$ equals **29,232** if and only if the draft value holds. It equals **63,504** if and only if the conjectured rank-four value holds. No lifting multiplicity remains as a hypothesis. [PacketBound.lean](lean/SP03/PacketBound.lean) gives $E_{3,3}\ge280$, $E_{4,3}\ge512$, $E_{4,4}\ge560$ and discriminant order at least $7952$ at rank four.

### Formal results and outstanding arithmetic

[Main.lean](lean/SP03/Main.lean) collects the principal results. The only hypothesis of `SP03.formal_degree` is $0<m$. The degree is defined by an actual generic count with a uniqueness proof. Lean proves

$$
L_m\le D_m\le 2^{2m^2},\qquad 2\mid D_m.
$$

For the symbolic matrix $\mathbf U$, put $K=\mathbb Q(\mathbf U)$ and let $A$ be the quotient of $K[X]$ by the $4m^2$ original quadrics. Write $Q$ for squared distance. The [function-field proof](lean/SP03/FunctionField.lean) and [critical-value proof](lean/SP03/CriticalValue.lean) establish

$$
D_m=\dim_K A=\deg\operatorname{minpoly}_K(\bar Q).
$$

The [univariate representation](lean/SP03/Univariate.lean) identifies $A$ with $K[T]/(\mu_m)$, where $\mu_m$ is that minimal polynomial and $T$ represents squared distance. For every complex matrix with entries algebraically independent over $\mathbb Q$, [the specialization theorem](lean/SP03/Independent.lean) gives a bijection between critical matrices and roots of the specialized polynomial. It does not assert this for a dyadic datum.

[Irreducible.lean](lean/SP03/Irreducible.lean) proves that the distance polynomial is irreducible and [OnePoint.lean](lean/SP03/OnePoint.lean) shows that $A$ is a field. Any solution in a finite-dimensional commutative $K$-algebra makes its dimension divisible by $D_m$. In particular, just one solution modulo a positive-degree polynomial over $K$ gives an upper bound, even when the modulus is reducible. If its distance equals $T$ modulo the polynomial, the degree is exact.

### Verification from one polynomial and its data derivatives

For each $0\le r\le m$ Lean proves [existence](lean/SP03/CentreExistence.lean) and [irreducibility](lean/SP03/ScalarFormula.lean) of a unique monic distance polynomial $p_{m,r}$, with degree $E_{m,r}$. At any datum independent over $\mathbb Q$, the minimal polynomial of **one** rank-$r$ value has this full degree. The proof constructs [polynomial paths](lean/SP03/CentrePaths.lean) in the incidence and transfers polynomial relations between their endpoints. Every positive rank has [even degree](lean/SP03/CentreParity.lean).

To check a candidate $p\in\mathbb Q(\mathbf U)[T]$ of positive degree, test separability and form the following matrix in the quotient by $p$.

$$
B_{ij}=\mathbf U_{ij}+\frac{\partial_{\mathbf U_{ij}}p}{2\partial_T p}.
$$

The [test](lean/SP03/CornerTest.lean) checks both isotropy and skew-residual equations, the squared distance $T$, and at most two leading principal minors. The minor of size $r$ must be a unit. The next one must vanish if $r<m$. [CornerRank.lean](lean/SP03/CornerRank.lean) proves why these specific minors suffice on all independent fibers. The verifier needs no separately supplied matrix. Any passing candidate gives $E_{m,r}=\deg p$. The monic candidate exists and is unique. At $m=4,r=1$ the shifted Gram characteristic polynomial passes and has degree eight. The [group version](lean/SP03/ScalarOriginal.lean) checks the original equations and the value in the same way.

For independent $U$ let $H_s(T)=s^{2D_m}\mu_m(U/s,T/s^2)$. Lean proves that $H_s$ has integral Hahn coefficients and gives its [full reduction](lean/SP03/InitialProduct.lean) and [discriminant order](lean/SP03/ValueDiscriminant.lean).

$$
H_0(T)=\prod_{r=0}^m p_{m,r}(U,T)^{2^{m-r}},\qquad
\operatorname{ord}_s\operatorname{disc}_T H_s=
\sum_{r=0}^m E_{m,r}\,2^{m-r}(2^{m-r}-1).
$$

The order is 20 for $m=2$ and $6928+2E_{4,3}$ for $m=4$. The [unconditional lower bound](lean/SP03/PacketBound.lean) is 7,952. The proposed order 20,560 in rank four is conditional. [The external program](code/scalar.py) checks the symbolic group quartic for $m=1$ and the rank-one congruences at a fixed integer $8\times8$ datum using exact interpolation. [Its log](logs/scalar.txt) records inputs, polynomials, versions and resource use. Neither computation supplies the three higher factors for $m=4$.

### Exact rank test for completeness

The [rank formula](lean/SP03/GenericRanks.lean) uses the ordinary quadratic equations over $K=\mathbb Q(\mathbf U)$. Form the space $V_d$ spanned by the monomials of total degree at most $d$ and the row span $R_h$ of all equation multiples by monomials of degree at most $h$. Keep every column. Define $a(d,h)=\dim(V_d+R_h)-\dim R_h$.

Lean proves that **$a(d+1,h)=a(d,h+1)$ implies $D_m=a(d,h+1)$**. The [proof of termination](lean/SP03/WindowCompleteness.lean) gives equality for all sufficiently large $d$ and then all sufficiently large $h$ depending on $d$. The theorem `Window.rank_formula` selects the first successful pair in order of $d+h$ and then $d$. The Lean definition is noncomputable. The [separate implementation](code/windows.py) searches by increasing $h$ for $d\le h+1$, also justified by the theorem. It recovered $D_1=4$ over the full symbolic data field. The direct matrices at rank four grow rapidly. At $h=3$ they already have 3,065,920 rows and 11,238,513 columns before appending any monomials. Only [dimensions](logs/windows.txt) were computed at rank four.

The following sixteen rank-four tests concern the full generic count. Each equivalence is checked. None of the tests has been evaluated in Lean at the proposed count.

| Theorem in namespace `SP03` | Exact condition for $D_4=31{,}392$ |
|---|---|
| [`PrimeFiber.certificate_iff`](lean/SP03/PrimeCompleteness.lean) | A single prime, datum, integral boundary identities, unit Jacobian and matching modular rank increases of 31,392. |
| [`Series.four_tests`](lean/SP03/ScalarFormula.lean) | Three polynomials pass the derivative and minor tests with weighted degree sum $4\deg p_2+2\deg p_3+\deg p_4=31{,}312$. |
| [`Series.rank_four_scalar`](lean/SP03/ScalarRanks.lean) | Same weighted degrees and derivative reconstruction, with linear generalized inverse witnesses for exact rank. |
| [`Series.rank_four_reconstruction`](lean/SP03/CentreModular.lean) | One normalized central point for each of ranks 2, 3, 4 over irreducible moduli with the same weighted degree sum. |
| [`Series.group_scalar`](lean/SP03/ScalarOriginal.lean) | A polynomial of degree 31,392 passes the derivative reconstruction test for the original group. |
| [`Window.rank_four`](lean/SP03/GenericRanks.lean) | For some $d,h$, $a(d+1,h)=a(d,h+1)=31{,}392$ over the symbolic data field. |
| [`Series.Gauge.Plane.alternatives`](lean/SP03/PlaneDegree.lean) | $2E_{4,3}+E_{4,4}=29{,}232$ after the exact two-plane count. |
| [`Series.rank_four_alternatives`](lean/SP03/WeightedDegree.lean) | $4E_{4,2}+2E_{4,3}+E_{4,4}=31{,}312$ for unscaled central matrices. |
| [`Series.rank_four_required`](lean/SP03/Strata.lean) | The four positive-rank contributions in the Hahn field sum to 31,376. |
| [`rank_four_exterior`](lean/SP03/Annulus.lean) | For generic data, for every sufficiently small positive radius, exactly 31,376 scaled critical matrices lie outside the open ball for all sufficiently small nonzero complex scales. |
| [`rank_four_single`](lean/SP03/OnePoint.lean) | Modulo a degree-31,392 polynomial, the reconstructed entries solve the symbolic equations with squared distance $T$. No additional ideal identity is needed. |
| [`rank_four_modular`](lean/SP03/Main.lean) | One solution modulo a degree-31,392 polynomial without a distance condition, together with a regular list of 31,392 solutions at a common complex datum. |
| [`rank_four_univariate`](lean/SP03/Univariate.lean) | A degree-31,392 polynomial in the distance has an ideal membership witness. Modulo this same polynomial, 64 reconstructed entries solve all the quadrics and their squared distance equals $T$. |
| [`rank_four_symbolic`](lean/SP03/FunctionField.lean) | The specified quotient over the rational function field has dimension 31,392. |
| [`rank_four_certificate`](lean/SP03/Certificate.lean) | There is a list of 31,392 polynomials with reduction identities, commuting multiplication operators and a cyclic vector. |
| [`rank_four_two_sided`](lean/SP03/Main.lean) | One common complex datum has a list of 31,392 distinct regular solutions, and a nonzero polynomial in $Q$ of degree at most 31,392 is an explicit combination of the symbolic equations. |
| [`rank_four_test`](lean/SP03/Elimination.lean) | The contracted data ideal for 31,392 different solutions is zero and that for 31,393 is nonzero. |

A second [upper bound criterion](lean/SP03/CentreCertificate.lean) uses one polynomial per central rank. Put $K=\mathbb Q(\mathbf U)$, write $q$ for ordinary squared Frobenius distance from zero and use the [central ideal](lean/SP03/CentreIdeal.lean) with variables $Z,D$. In addition to the central equations impose $ZDZ=Z$ and $\operatorname{tr}(DZ)=r$. Lean proves that $E_{m,r}$ is the **least degree** of a nonzero $p\in K[T]$ such that some positive power of $p(q(Z-\mathbf U))$ belongs to that ideal. This counts distinct matrices even when an inverse witness varies in a family. The [rank-one polynomial](lean/SP03/FirstEliminant.lean) is the characteristic polynomial of $\operatorname{tr}(G)I-G$ for $G=\mathbf U^\top\mathbf U$.

At $m=4$ the theorem [Plane.two_certificates](lean/SP03/PlaneDegree.lean) makes $D_4\le d$ equivalent to certificates for $r=3,4$ with $2160+2\deg p_3+\deg p_4\le d$. In particular $2\deg p_3+\deg p_4\le63{,}503$ would disprove the conjecture. No such witnesses have been constructed.

For disproof alone, `rank_four_below_prediction` reduces $D_4<65{,}664$ to one polynomial identity of degree at most 65,663 in the critical value. The coefficients must be rational functions of **independent symbolic data**. Alternatively, `rank_four_modular_disproof` shows that an unnormalized solution modulo any degree-31,392 polynomial over $K$ suffices to contradict the conjecture by divisibility. The unconditional rank-four bounds checked here are $6{,}336\le4D_3+4{,}416\le D_4\le2^{32}$ and evenness. The much stronger experimental lower bound uses the separate root verifier.

### Formal scope

```sh
lake build
lake env lean Audit.lean
lake env lean symplectic-ed/lean/Statements.lean
lake env lean symplectic-ed/lean/Dependencies.lean
```

| Module under [lean/SP03](lean/SP03) | Verified statements and assumptions |
|---|---|
| Equations | Finite real and complex matrices, standard sign of $J$, bilinear trace pairing, symplectic tangent test, full quadratic system and unique multiplier over a characteristic-zero field. `GenericCount` uses a nonempty principal Zariski open and a bijection of the entire fiber with `Fin d`. |
| Tangent | First variation of the ordinary-transpose objective, the range and kernel of the constraint derivative, and tangent dimension $m(2m+1)$ at every symplectic matrix. |
| Generic, Fiber, Elimination | Constructibility, lifting complex points, separated solution tuples, and contraction of the enlarged ideal to the data ring. |
| DataDeriv, Differential, ActualFamily | Independent data with prescribed derivations, full square polynomial family, degree and differentiability, and surjectivity of the critical Jacobian at all roots for these data. |
| Quadrics, SimpleBound, Degree | Squarefree interpolation after perturbation, simultaneous persistence, existence, uniqueness, positivity and the upper bound for the actual generic degree. |
| Saturation, RegularOpen | A common Zariski open with invertible Jacobians and invertible multiplier denominators. Generic count preserved by the saturated quartics. |
| OnePolynomial, RankOne | Scalar quartic, separability, denominator exclusion, and the exact theorem `rank_one_generic`. |
| Shift, Blocks, Parity | Regularity of block sums in all directions, supermultiplicativity, and a fixed-point-free pairing at generic data in a real form. |
| PartialBlocks, Mixed0–Mixed3, Mixed | Extra regular solutions with a nonzero entry across the block decomposition give a strict improvement of the product bound. Four pairs of exact roots yield $D_2\ge24$. |
| Projection, SliceBound, Orbit, SymmetryBound | Critical matrices lie in a linear space of dimension $2m^2$ for generic data. A projection of the restricted equations preserves regularity of a finite list. The upper bound follows by deformation. |
| Projective, Macaulay, MomentTransfer, Moments, PolarRows, MomentSystem, SectionRank | Homogeneous quadrics, orbit equations, specialization of rank tests, degree bounds by hyperplane sections, interpolation and the conditional alternative modulo 1009. |
| BoundaryPlanes, BoundaryOrbit, BoundaryExample, Boundary | Construction, regularity, persistence and separation of the eight points at infinity used for rank two. |
| Ternary, TernaryBase, TernaryQuad, Ternary2–Ternary5, TernaryLift, TernaryTests, RankTwo | All finite-field identities for the section modulo 3 and the generic upper bound, giving $D_2=24$. |
| Transvections, PolynomialPaths, RationalPaths, Irreducible, OnePoint | Polynomial paths in the incidence, irreducibility of the value eliminant, the generic field and the divisibility and reconstruction criteria. |
| Reduced, FunctionField | Adjugate certificate for ideal membership, generic product of fields, and dimension over $\mathbb Q(\mathbf U)$. |
| Independent, Univariate | Exact specialization for every algebraically independent datum, separability, generation by distance, and a two-sided univariate representation test. |
| CriticalValue, Certificate, Main | Separation by value, minimal polynomial degree, necessary and sufficient upper and lower certificates, and the rank-four specializations. |
| Reduction | Multiplier elimination with the determinant a unit, quartic Gram expansion, reconstruction for the linear system with invertible multiplier. |
| Valuation, Radial | Entrywise differentiation, envelope identities and pole exclusion with explicit order laws and data derivations. The tangent approximation follows from a two-block factorization with integral outer factors and integral second block. The series proof below supplies the field and derives the tangent approximation by a different argument. |
| Planes, LinearCount | Diagonal classification and sign bijection for symplectically self-adjoint roots. `transverse_count` proves the critical count $2^a$ given $T^\top JT=J$, $TR^\top=I$, invertible $UR$ and $-J(UR)^\top J(UR)$ diagonal with two equal halves of distinct nonzero squares. The following modules remove the basis assumption for the generic complex problem. |
| Pencil, PencilOpen, SplitPencil, LinearGeneric, LinearSimple | Generic splitting by local surjectivity and constructibility, count and invertible Jacobian for every solution of the linear problem on one principal open. |
| Nilpotent, ClearDenominators, LinearIntegral | `transverse_specialization` includes the preceding conclusions and integrality and reduction of every linear solution over a characteristic-zero field with a valuation subring and a map to the complex numbers satisfying the unit test. |
| AnalyticBranches, Feedback, Vertex, Annulus | The two analytic implicit function arguments, exhaustion near zero, generic counts along a scalar line and exact complementary cardinality. |
| Pivot, Series, Filtration, NoEscape | Integral tangent approximation by matrix elimination over a valuation ring, concrete coefficient derivations, order laws and boundedness of every scaled series solution. |
| Extension, Residue, HahnClosure, SeriesData | Valuation extension, residue field, algebraic closure of the rational-exponent Hahn field over the complex numbers, independence after scaling, and a bijection of the full series fiber with `Fin (edDegree m)`. |
| Initial, Lifting, LeadingSystem, SeriesVertex | Matrix coefficients of products, a lifting theorem for invertible initial derivatives, and exact accounting for all zero-limit solutions. |
| Central, Degeneration, Conjugacy, Strata | Both Gram equations and both stationarity tests at the limit, rank bound, independence of each contribution and the sum theorem. |
| Ramification, Puiseux | Coefficient twists, periods, denominator bounds and descent from the entire Hahn fiber to the bounded-denominator subfield using MathlibExt. |
| OrdinarySpectrum, Projectors, CentralOne | The simple ordinary Gram spectrum open, eigenline projectors and the exact rank-one central count $2m$. |
| MarkedChart, LocalDegree, SingularPencil, ResidualRoot, MarkedTangent, Multiplier, LocalUpper | A separate proof at a marked rank-one limit, including a simple zero symplectic plane and injectivity of the leading multiplier. |
| MovingConstants, Sharp, PartialIsometry, Completion, Prepared, LocalExact, TwoStrata | Coefficient correction modulo successive powers, exact realization of the marked roots and $w_{m,1}=m2^m$ for $m>0$. |
| Lagrangian, MaximalNormal, MaximalExistence, FirstDifference, MaximalUnique, EndStrata | Direct proof of one lift at maximal rank and the exact central count $E_{2,2}=12$. |
| TransverseProjection, TransverseTrace, ConeStep, FirstOrder, TransverseSeparation, Unramified | Trace preservation, first-order equations in every rank, separation by the first transverse term, integral exponents and pole order at most one for $X$. |
| IsotropicInverse, QuadraticCorrection, PrescribedLift, LocalCorrespondence | Paired projections, construction for perturbed data, correction preserving the transverse coefficient and the full lift bijection. |
| CentralDifferential, ConstantField, SymplecticFrames, FixedFrames, SmallerData, TransverseCount | Normal variations and central derivatives, symplectic bases over constants, independent reduced data and the exact count of the transverse problem above every central matrix. |
| WeightedDegree, CentralPolynomials, CentreOpen | The all-rank weighted formula, witnesses for rank, and simultaneous counts on a principal open. |
| RankWindows, MacaulayRows, WindowOperators, WindowCompleteness, GenericRanks | Rank increments, common representatives, commuting operators, equality with the full quotient dimension, eventual success and application to the symbolic quadrics. |
| CentreField, CentreDescent, CentreIdeal, CentreCertificate, FirstEliminant | Separation of central values, descent of their product polynomial, radical membership, exact minimal degree and the sharp rank-one eliminant. |
| ThinFrames, FrameOrbit, CentrePaths, CentreFunctions, CentreGeneric | Transitivity of the fixed-rank orbits, polynomial paths on the central incidence, and transfer of relations over independent data. |
| CentrePrimitive, CentreExtension, CentreModular | The minimal degree at one value, divisibility in finite extensions, the field generated by entries, and exact normalized representations. |
| RealCone, ConeNearest, CentreExistence, CentreParity | Real minima, tangent tests, occurrence of each rank and parity in all positive ranks. |
| DataPart, RootGradient, ScalarOriginal, ScalarCentre, ScalarRanks | Partial derivatives over the data field, recovery by differentiation, and verification over univariate algebras. |
| CornerRank, CornerTest, ScalarFormula | Fixed minors suffice for rank. Monic factors are unique, irreducible and pairwise coprime. |
| InitialValues, InitialProduct, PriceOrder, ValueSlope, ValueDiscriminant | Integral reduction of the scaled eliminant, separation at order zero or one, and exact orders of the derivative and discriminant. |
| DiagonalBest, DiagonalNear | Real projection inequality, independent real data in a chosen chamber and distance to the closed cone. |
| DiagonalSlice, DiagonalTransport | Nonvanishing normalized equation after specialization and transfer of nearest values using field automorphisms. |
| SignedSelection, DiagonalLower | Signed subsets give distinct roots, lower bounds for every central rank, weighted contributions and discriminant order. |
| CentralUniversal, NormalSpecialization, DirectionLift | Simultaneous polynomial equation on the whole rank stratum, removal of common powers and transport in transverse directions. |
| CentreDirections, CentralArcs | Spanning at real reference matrices and explicit exact symplectic paths realizing the needed velocities. |
| CentralBlocks, BlockSpecialization, CentreConvolution | Direct sums, distinctness across all rank splittings and the coefficientwise convolution inequality. |
| RankProfiles, CollisionProduct | Lower bounds using the rank-two count. The order of the discriminant is at least 1,360 in rank four. |
| WordBound, IncidenceChart, GraphRelation | Fixed length for transvections, rational parametrization of the critical-value graph and exact degree from a first relation. |
| GraphGrid, GraphSpecialization | Finite rational test, divisibility of all relations, exact criterion using a degree-preserving irreducible specialization. |
| SteinBasis, SteinChart, SteinDefect, SteinEquations | Ordinary transpose, normalization, big cell, and block stationarity in both directions. |
| SteinOperator, SteinSpectrum, SteinTransfer, SteinGuard | Rational reconstruction, reciprocal spectrum, quadratic constants, and coverage of every generic point. |
| SteinFiber, SteinParameters, SteinLift | Critical bijection and lifting independent normalized data. |
| SteinNumerator, SteinRows, SteinSlopes, SteinSimple | Determinant clearing, saturated polynomial system, regularity and product algebra. |
| SteinGraph, SteinSymbolic, SteinFractions, SteinGeneration, SteinField | Graph independence, scalar extension, rational generation and primality. |
| SteinCertificate, SteinRational, SteinDegree | Modular divisibility, rational function field and exact index. |
| SteinMotion, SteinSeparate, SteinPrimitive | Infinitesimal conjugation, separation by any diagonal entry, and a prescribed generator. |
| GaugeFrames, GaugeLinear, GaugeGuard | Canonical rank factorization, linear solve, polynomial determinant and nonvanishing over independent data. |
| GaugeRoot, GaugePolynomial, GaugeDegree | Explicit inverse maps, denominator clearing and the square polynomial system. |
| GaugeRing, GaugeEnvelope, GaugeJet, GaugeRows, GaugeSimple | Reconstruction over rings, commuting derivatives and generic simplicity of each root. |
| GaugeQuotient, GaugePrimitive, GaugeCertificate | Symbolic field presentation, generator and exact modular test. |
| GaugeSize, GaugeBound, GaugeTail | Degree estimates, fixed-rank upper bound and the zero limiting fraction. |
| SliceGuard through SliceCount | Simultaneous normalization over independent data, exact signed multiplicity, square system and improved exponent $r^2$. |
| FourCell through FourCentres | Exact class on independent diagonal data and quartic generic bounds in limiting rank two. |
| SliceTail | A growing range with exponentially small share and the earlier bound 2,416 for the discriminant order at rank four. |
| PlaneSystem through PlaneProofs, PlaneValidate | A square system with 92 kernel-checked modular solutions, Jacobian preimages and separation. |
| PlanePad, PlaneSplit, PlaneWitness, PlaneSupport, PlaneSupply | Lifts supported on chosen pairs and simplicity after extension by zero. |
| PlaneNear, PlaneUnion, PlaneBound | Persistence over full data, the three-term quartic lower bound and the discriminant bound 7,824. |
| PlaneLocal, PlaneReturn, PlaneIsolation | Reconstruction of the moving frames and local uniqueness for the fixed normalization. |
| PlaneNormalize, PlaneSpectrum, PlaneExclusive, PlaneSheets, PlaneCount | Local inverse for normalized frames, disjoint neighborhoods with exact counts and the number of remaining points. |
| PlaneResidual, PlaneClosed, PlaneDiagonal | A square-zero operator for the residual, closedness and exclusion of finite limits of smaller rank. |
| PlanePath, PlaneCompact | Approximation by independent data along incidence paths, necessary and sufficient compactness test. |
| PlaneEliminate, PlanePencil, PlaneForced, PlaneLarge | Pairwise polynomial identity without inverses of Gram matrices, exhaustive count on at least four pairs. |
| PlaneCut, PlanePieces, PlaneEnumerate, PlaneDecomposition | Restriction to exact support, the two-pair count and a reduction to one three-pair fiber. |
| PlaneVelocity, PlaneLeading, PlaneMirror, PlanePole | Reciprocal derivative identity for series, leading equations, zero paired blocks and preservation of rank at a pole. |
| PlaneMinor, PlaneNull, PlaneEdge, PlaneNode, PlaneNeighbor, PlaneEscape | Vanishing Gram matrices, graph of occupied pairs, minimum support of four and integrality through rank three. |
| PlaneRoots, PlaneCancel, PlaneCurve, PlaneUniform, PlaneTransfer | Descent of coordinate products, removal of denominator factors, uniform bounds along a path and the criterion in ambient rank three. |
| PlaneOpposite, PlaneFork, PlaneSound | Two neighbors force a nonzero commutator. |
| PlaneCommute, PlaneTransport, PlanePivot, PlaneBalance, PlaneProper | Polynomial compatibility at a pole, opposite pivots, scalar product of the symmetric parameters, integrality in all ranks and reduction to one three-pair count. |
| PlaneSequence, PlaneMarked, PlaneMarkedPole | Sequence specialization and algebraicity of each entry at independent diagonal data. |
| PlaneFibre, PlaneFinite | Finiteness in ranks at most two and the reduction to a single inequality for the three-pair count. |
| TrioCell, TrioRows, TrioDefect, TrioLinear, TrioSigns | Cofactor identities, the multiplier relation and signed linear systems for distinct eigenvalues. |
| TrioMoment, TrioCode, TrioDistinct | Recovery of ordered frames from amplitudes and the 64-matrix bound. |
| TrioFrame, TrioRecord, TrioSingular, TrioSpectrum, TrioScalar, TrioInvariant, TrioRoot, TrioSplit | Exclusion of singular and Jordan cases, exhaustive normalization. |
| TrioDouble, TrioSlope, TrioWeights, TrioMass | Scalar product equations, nonvanishing denominators and uniqueness of the three row norms. |
| TrioAlign, TrioFlip, TrioTriangle, TrioRecover, TrioUpper | Aligned frames, the bound of 16 and the exact split of 80. |
| PlaneDegree | Exact all-rank quartic, principal open, local count, branch weights and two remaining certificate tests. |
| AsymCheck through AsymCount | Four modular seeds, lifts and 64 additional regular points. |
| FanAction through FanPlace | Regular block attachment in arbitrary size. |
| PacketSeed through PacketBound | Three-pair line, independent diagonal lists, central and discriminant bounds. |
| QuartetCheck through QuartetTail | Four-pair line, four-step lower recurrence and growth. |
| TrianglePlace through TriangleTotal | The rank-three support classification, projected equations, specialization, exact small inverses, sign counts and completeness. |
| OddSplit through OddDegree | Splitting length under an involution, fixed matrices and their regularity on the ten-entry family. |
| OddFilter through OddFour | Finite rank tests on the odd part, with a commuting representation and a termination proof. |
| OddTransfer | Generic matrix rank from dependencies at a specialization. The numerical ranks are external inputs. |
| OddSupport through OddAll | No poles for an isolated pair and full complement, regular fixed points and an all-rank correction term. |
| CensusCard through CensusPolynomial | Distinct-point completeness, fixed loci, orbit sizes and a sharp polynomial test in rank three. |
| PlaneConsequences | Exact generic two-plane quotient, 432 maximal-rank lower bound, symbolic residue tests and agreement with the arithmetic contraction. |
| ThreeParallel through ThreeSpecialization | Exclusion of a pole supported on a triangle with pendant edges, including diagonal specialization at rank three. |
| FiberLattice through FiberLength | Integral evaluation, interpolation and Nakayama’s lemma bound the generic degree by special fiber length when all branches are integral. |
| FiberKoszul through FiberDegree | Relations among the equations, cancellation of the line parameter and the reverse length inequality for finite special fibers. |
| SparseDirection through SparseDegree | Transfer of the direction test, exclusion of escape, finiteness and a quotient of length exactly the generic degree. |
| SparseRanks | Necessary and sufficient tests for both upper bounds and exact counts in the smaller field. |
| OrbitRing through OrbitLength | Orbit equations in the ideal, independent linear conditions, inverse substitutions and preservation of length. |
| RecycleRows, RecycleTest, RecycleComplete | Soundness of the rank test with arbitrary valid rows and eventual success of repeated elimination. |
| OrbitScores, OrbitBudget | Rectangular tests and dimension bounds on the subspace represented through a specified degree. |
| ThinMinor through ThinTest | Three local columns at a vertex, an all-rank support pattern and a fourteen-parameter length identity in rank four. |
| CutRing through CutTen | Modular boundary test, normalization, transfer and the integral ten-position witness. |
| MarkPack through MarkIdeal | Exact integer arithmetic, substitution, row identities and fourth-power ideal membership for all 64 coordinates. |
| CutVerified, CutScores | Unconditional ten-parameter reduction, equivalence for the proposed count and a sufficient test for disproof. |
| OrbitMinor | Transpose equations over rings, modular minor transfer and arithmetic implications conditional on two certificates. |
| GraphQuartic, GraphPlane | Concrete distance identity, modular irreducibility, and a second proof of the exact rank-one count. |
| TwoPivot, TwoWeights, TwoTensor | Elimination for arbitrarily many unused indices, pivot assembly, cleared denominator identities over commutative rings. |
| TwoGrid, TwoCauchy | Vandermonde projection of bounded polynomial jets, a bijection for the cross denominator, finite coefficient bounds. |
| TwoBox, TwoDiagonal, TwoCentre | Kernel computation before the residue summation at $m=4$, diagonal identity in all dimensions, conditional central count and two remaining bundle terms. |
| ConeTransform | Assuming the Euler identities `coneData`, the weighted formula reduces to a single open Euler characteristic. Under the same hypothesis one set of bundle residues suffices for disproof and two suffice for the draft count. |
| Cancellation, Inversion, Count | The binomial solution of the vertex recurrence, triangular summation, cancellation and the inverse bundle transform in every rank for arbitrary input integers, rank-four table arithmetic, uniqueness of a generic count, CRT recovery. `rank_four_of_bundle_data` in `Degree` supplies the bound and generic count internally. It assumes the geometric identity and three sets of bundle residues. `rank_four_from_two_residues` needs just the first two sets and the same identity. |
| Isolation | Abstract fixed-point, injectivity and separation implications. Norm estimates, matrices and individual integer decisions are external. |
| PrimePlace, PrimeNewton, PrimeBoundary, PrimeExact | Generic lifts with prescribed reduction, absence of poles, lifting simple geometric points and bijection when all points are regular. |
| PrimeQuotient, PrimeTest, PrimeRaw, PrimeCompleteness | Base change, reduced fibers, unit Jacobian and radical tests, eventual good reduction at one fixed integer datum, equivalence with a finite certificate. |
| PrimeOneBoundary, PrimeOneSimple, PrimeOne | A complete four-point geometric fiber with no prime-field point at rank one. |
| TripleCheck, Triple0–3, Dense0–3, DenseLift, DensePair, DenseAction, TripleSupply, TripleFour | Modular seed checks, symmetry of the lifts, a common independent diagonal and stronger generic lower bounds. |
| FlagTransverse through FlagMeasure | Normalized projective equations, extension choices, signed counts, linearized tensor rigidity and surjective transverse differential. |
| MergeBase through MergeJoint | Pivot graphs, symbolic fractions, kernel computation of both digits, limits and conditional rank-four theorem. |
| PackBase through PackComparison | Coefficient bounds, 664 exact grid evaluations, signed decoding, unconditional complex limits and equivalences for equation (14.6). |
| FlagField through FlagZeros | Infinitesimal diagonal action on the extension locus, tangent automorphisms at the zeros and the signed zero count per center. |
| RayGrading through RayValue | Common grading, pole order, length over the punctured line and a test for boundedness using the constant critical value. |
| RayLine through RayLevelCount | Polynomial dependence on squared scale, degree bounds, exchange of variables and generic level counts. |
| SmallPencil through SmallHalf | Bounded branch classification, multiplicities, parity by level and rank, rank-one exclusion and pair counts. |
| SmallScalar through SmallObstruction | Pole directions, uniqueness, limiting distance multiplicities, local periods and jets. |
| RayWeights through RayComparison | Exact losses at each central value, elimination of the scale and equivalent forms of equation (14.6). |
| FlagAxial through FlagCotangent | A right inverse for the three differential constraints, rank on the quotient, local determinant ratios and their sum over centers. |
| GeoBridgeFrames through GeoBridgePerturb | Projective Hessian, incidence differential, cokernel and real local signs. |
| AlgBridgeOrbit through AlgBridgeLines | Eigenvalue conditions on leading terms, skew cores, conics and marked directions. |
| JointBridgeForms through JointUnmarked | Symmetric quartic proof, signed fixed sets and pole exclusion. |
| FourSplitCut through FourSplitCensus | Block cuts, coordinate algebra, semilinear symmetry, specialization loss and regular orbit counts. |
| DiagSectorFinite through DiagSectorBudget | Joint-character finiteness, the singular kernel, nilradical filtration and constraints on the loss. |
| DiagLossBands through DiagLossScalar and DiagLossRegular | Bounded length, independent perturbations, scalar pole test and regular-point gap. |
| DiagPoleForms through DiagPoleMarked | Explicit escape, sixteen principal lines and the corrected diagonal target. |
| FlowOrbit, FlowFree and FlowConclusion | Kernel proofs of all four orbit bounds, the 30,978 lower bound and exclusions of cases 14 to 16. |
| JetStraighten, JetTraceSolve, JetCombined and JetCount | Straightening, the trace-zero symmetric equations, 416 simultaneous poles and the degree lower bound of 31,392. |
| ConeCriterion and ConeBalance | Conditional transfer of all negative orders through a given point, including singular residues. |
| JetDeformation and JetEquation | Arbitrary higher terms, uniqueness of index 13 and the remaining signed upper bound. |
| FlowRay | Free velocities, interchange of the moving roots, seven individual tests, additive partial counts and an all-rank obstruction to truncation. |
| FlowArc, FlowPole and FlowResidual | Polynomial interpolation, local lifting tests, transfer of the seven types and separation of the free orbits. |
| FlowTree and FlowModuli | Vertex and chart calculations, and exact degree tests with unnormalized algebraic points. |
| CaseFlowWalls through CaseFlowThirteen | Contraction identity, Hahn jets and transverse curves, and the conditional proof of case thirteen. |
| Persistence | `full_zero` verifies a square encoding by the sum of the skew and symmetric equation matrices. `symplectic_lower_bound` proves $n\le d$ given `GenericCount m d`, $n$ roots, positive separation radii and surjective strict derivatives of the lifted map $(U,X)\mapsto(U,F_U(X))$ at those roots. It proves simultaneous persistence and intersection with the generic set. |

The [optional archive run](logs/with-data.txt) includes all four data files. It predates the full block recurrence, the rank-transfer lemma and the path calculation. The [workspace checks for SP03 and the imported projects](logs/workspace.txt), [project build](logs/lean.txt) and [standard reproduction run](logs/reproduction.txt) passed. The [standalone build log](logs/standalone.txt) covers an initial clean project output directory with cached pinned dependencies and subsequent rebuilds. The first run built the four PlaneBatch modules in pairs. The final standalone run reused those four compiler outputs from the expanded workspace build. A separate [kernel replay](logs/kernel-replay.txt) used `leanchecker` on the declarations of `PrimeExact`, `PrimeCompleteness`, `PrimeOne`, `TripleSupply`, `TripleFour` and all 26 modules of the normalized frame and four-pair proofs against their imports. The [two-plane replay](logs/plane-replay.txt) covers 36 further modules. The four large batch modules and the table validation module are checked by the Lean build. The [pole replay](logs/pole-replay.txt) and [all-rank replay](logs/proper-replay.txt) cover 15 and eight modules respectively. The [finiteness replay](logs/finite-replay.txt) covers five further modules. The [three-pair and degree replay](logs/trio-replay.txt) checks all 26 modules from `TrioCell` through `PlaneDegree`. The [quotient replay](logs/quotient-replay.txt) checks `PlaneConsequences`. The [sparse specialization replay](logs/sparse-replay.txt) covers the generalized `PlaneMarked` and 25 further modules. The [rank replay](logs/ranks-replay.txt) checks both tests in `SparseRanks`. The [orbit replay](logs/orbit-replay.txt) rechecks the generalized rank library, the smaller system and the recycling theorems. The [new kernel replay](logs/diagonal-replay.txt) covers the asymmetric seeds, both regular lines, the all-rank recurrence and the distinct-orbit test. The [minor replay](logs/minor-replay.txt) checks the transpose and rank-transfer proofs. The [fourteen-parameter replay](logs/thin-replay.txt), [projective transfer replay](logs/cut-replay.txt) and [quartic replay](logs/mark-replay.txt) cover the smaller quotient and its certificate. The [triangle replay](logs/triangle-replay.txt) checks all 31 rank-three modules and Main. The [odd part replay](logs/odd-replay.txt) checks 22 more modules and Main. The [rank-transfer replay](logs/syzygy-replay.txt) checks OddTransfer and Main. The [limit replay](logs/limit-replay.txt) checks 22 modules, including Main. The eight large PackRows modules are checked by kernel reduction during both builds. The [scalar line replay](logs/ray-replay.txt) checks all 19 Ray modules and Main. The [Section 18 replay](logs/bridge-replay.txt) covers 59 modules and Main. The [separate replay](logs/unmarked-replay.txt) covers [JointUnmarked](lean/SP03/JointUnmarked.lean) and Main. The [Section 19 replay](logs/route-replay.txt) covers 29 modules and Main. The [graded test replay](logs/hilbert-replay.txt) covers five additional modules and the final Main. Each replay log starts with its exact command. [Statements.lean](lean/Statements.lean) prints [theorem types and hypotheses](logs/statements.txt). [Dependencies.lean](lean/Dependencies.lean) prints the principal axiom sets and checks every declaration in the three imported module families. It audited 23,130 declarations in 1,029 SP03 modules, 421 in 17 Tau Ceti modules and 330 in four MathlibExt modules. The allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. The formalization leaves the last two central counts at rank four conditional. The geometric pushforward, the comparison of the path calculation with the critical index, the all-size rational residue summation and the Gaussian integer products for the earlier 31,318 individual roots are outside Lean. No external solver output enters Lean as a theorem.

### Standalone arithmetic

The following commands run inside `symplectic-ed` with the environment activated. The C++ degree calculations use the Python standard library and a C++17 compiler. The new two-plane programs use the pinned SymPy and python-flint packages. Keep assertions enabled. No optimization solver, Gröbner computation or path tracking is needed for the main count.

```sh
mkdir -p build
python3 code/mixed.py --check
python3 code/ternary.py --check
python3 code/macaulay.py --check
python3 code/check_macaulay.py
python3 code/windows.py
python3 code/windows.py --m 4 --sizes
python3 code/two.py
python3 code/check_two.py
python3 code/degree.py
sh code/recheck.sh
python3 code/check_flags.py
python3 code/check_joint.py
python3 code/general.py 1 2 3
python3 code/systems.py
python3 code/systems.py --emit 2 build/equations.txt
latexmk -pdf -interaction=nonstopmode -halt-on-error symplectic.tex
```

- [Rank-two verification log](logs/macaulay.txt) includes exact inputs, seeds, memory and timing for the two proof generators and the cross-check modulo 1009. The original lists and coefficients are in the scripts. The verifier uses only the standard library. The generators require the pinned packages.
- [degree.py](code/degree.py) generates integer weights, compiles [localize.cpp](code/localize.cpp) and recovers the degree. The entire stream of input records for each call has a logged SHA-256 digest. The seeds are 1234, 57601 and 8219. The [direct evaluator](code/direct.cpp) reads [joint.py](code/joint.py) records and uses seed 247803 and prime 998244353. Its columns are $m,r,p,B_{m,r}\bmod p$ and number of flag pairs.
- [general.py](code/general.py) implements the unrestricted finite formula over the rationals. It uses the two successive lists of powers of ten in Theorem 6.2. Its cost grows rapidly. [The recorded run](logs/rational.txt) covers ranks one through three.
- [check_flags.py](code/check_flags.py) works over the rationals with initial segments of $(1,13,151,2039,23041)$. [check_joint.py](code/check_joint.py) tests the Schur complement and row operations of Proposition 6.1 using symbolic variables and two product columns. [Symbolic tests](logs/joint.txt) cover all pivot types.
- [windows.py](code/windows.py) generated and reduced exact polynomial rows over the independent rank-one data. It used no random inputs and no floating point arithmetic. The [log](logs/windows.txt) gives both increments, the raw matrix sizes, elapsed seconds and peak resident bytes on Darwin. This is a dimension computation with no candidate or isolated roots. The two raw ranks are external calculations. The stopping theorem and a separate proof of $D_1=4$ are checked in Lean.
- [systems.py](code/systems.py) generates ordinary, skew, localized quartic and polynomial Stein systems. It checks the rank-one saturated quotient over $\mathbb Q$, symbolic determinant identities at ranks one and two, integer examples in ranks three and four, and the zero-coupling signs. The matrix seed is 2309. The printed rank-one length is specific to $\operatorname{diag}(2,3)$. The rank-four proof uses no quotient-algebra length.
- [Arithmetic log](logs/degree.txt) · [direct log](logs/direct.txt) · [symbolic log](logs/algebra.txt). The two evaluators each process all ten $(m,r)$ cases. The recorded runs took 48 s and 31 s including compilation. Both reciprocal arrays have 8,000,001 signed 32-bit entries. The two runs recorded peak child RSS of about 114 MB and 174 MB, including the compiler. The programs have no numerical precision parameter. The [earlier fourth-prime log](logs/direct-original.txt) used the first generator with the direct evaluator. Its system profiler lacked access to clock-rate statistics. The current fourth-prime run uses the joint construction and Python process accounting.

### Original root checks and discovery

```sh
python3 code/inputs.py build/data
python3 code/check_equations.py
python3 code/verify.py build/data/rank[1234].npz
python3 code/extend.py build/data/rank4.npz certificates/extra.npz
python3 code/discover.py build/data/rank2.npz 50 build/new2.npz
python3 code/discover.py build/data/rank3.npz 200 build/new3.npz
python3 code/discover.py build/data/rank4.npz 1200 build/new4.npz
python3 code/extend.py build/data/rank4.npz build/new4.npz
```

[Discovery](code/discover.py) uses NumPy binary64, a seed of 301291 for each rank, triangular parameter loops, tangent prediction and adaptive Newton correction. Its filter is heuristic. The archived centers make the exact test independent of path reproducibility. BLAS differences can change the discovery sequence or the inverse proposal. [verify.py](code/verify.py) reconstructs the full equations and Jacobian with integer arithmetic. The numerical inverse is only a proposal. [extend.py](code/extend.py) uses the pinned old radii for separation and verifies each new ball. Run the archive check first to establish the old contractions.

The [symbolic comparison](logs/equations.txt) checks the verifier's equations and Jacobian through rank four against symbolic differentiation. It also checks rejection of a duplicate and a perturbation.

| Rank | Archived candidates / passed | Loops / failed | New candidates / passed | Completeness by experiment |
|---:|---:|---:|---:|---|
| 1 | 4 / 4 | 0 / 0 | 0 / 0 | No |
| 2 | 24 / 24 | 50 / 1 | 0 / 0 | No |
| 3 | 543 / 543 | 200 / 36 | 0 / 0 | No |
| 4 | 31,183 / 31,183 | 1,200 / 256 | 3 / 3 | No |

[Archive rerun](logs/roots.txt) · [discovery log](logs/discovery.txt) · [extra certificates](logs/extra.txt) · [input digests](logs/hashes.txt). Time is in seconds. The process RSS field from `getrusage` is in bytes on the recorded macOS host. The largest recorded discovery run used about 180 MB. The original rank-four verification took 278 s and the extra separation run about 0.31 s. The [repeat run](logs/archived-replay.txt) during the standalone build verified all 31,183 supplied points in 455.5 s and checked separation of the enlarged list of 31,186 in 0.35 s. Source data and the original search are credited to [Sidney Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-sp-continuations-2026-09-14/SP-03/submitted). No data have been uploaded or submitted.

### Extended rank-four check

The [cumulative list](certificates/returned.npz) contains the three earlier additions, 89 centers from [the first expansion](certificates/expanded.npz), and 43 from the return paths. Combine only the cumulative list with the archived file. The [joint replay](logs/returned.txt) checks the 135 contractions and separation from the archived centers. The [integer replay](logs/return-scalars.txt) recalculates both files and compares the seven generated Lean sources. The [Lean statement log](logs/equation14.txt) prints the interface to the external arithmetic.

Run the following in `symplectic-ed` with the pinned Python dependencies. The first command fetches any missing pinned data. The standalone archive with data includes that cache.

```sh
python3 code/inputs.py build/data
python3 code/verify.py build/data/rank4.npz
python3 code/extend.py build/data/rank4.npz certificates/returned.npz
python3 code/check_tape.py
```

For a byte comparison with the recorded Lean inputs, use the same NumPy inverse proposal. BLAS can vary across platforms. A different proposal can pass the contraction test and yield a different table. The exported entries are the shifted first real coordinate, the three denominators and the three integer norm numerators defined in Section 17. The units of the coordinate and radius are $2^{-80}$.

```sh
mkdir -p build/polar/replay
export VECLIB_MAXIMUM_THREADS=1
python3 code/scalars.py build/data/rank4.npz build/polar/base.dat
python3 code/scalars.py certificates/returned.npz build/polar/returned.dat
python3 code/check_tape.py build/polar/base.dat build/polar/returned.dat
python3 code/tape.py build/polar/replay build/polar/base.dat build/polar/returned.dat
for f in build/polar/replay/BallData*.lean
do
  cmp "$f" "lean/SP03/$(basename "$f")" || exit 1
done
```

To rerun discovery, use Clang with C++17 and SciPy 1.18.1 in addition to the verifier dependencies. [The driver](code/schur.py) records all seeds, perturbation scales, crop ranges, work limits and compiler flags. [The tracker](code/schur.cpp) uses binary64 and five workers. The first two experiments use method 1, followed by methods 2 through 8 and a final run with method 7. Each starts from the identical list of 31,186 points. The 765,952 loops included 252,830 failed tracks. Of the 235 accepted candidates after filtering within runs, 89 were new after removal of repeated discoveries across runs. Changing machine arithmetic can change discovery. No path is presumed exhaustive. The final count uses the saved candidates and a separate exact verifier.

```sh
export VECLIB_MAXIMUM_THREADS=1
for run in 1 2 3 4 5 6 7 8 9 10
do
  python3 code/schur.py "$run" || exit 1
done
python3 code/union.py build/polar/t[1-9].npz build/polar/t10.npz
python3 code/extend.py build/data/rank4.npz build/polar/union.npz
```

### Search from small data

Run the following from `symplectic-ed` after fetching the pinned archive. Keep `certificates/expanded.npz` in place. It is the input pool at the start of these runs. The two C++ drivers compile their shared libraries locally. The optional diagnostic uses about 1.9 GB of resident memory on the test machine. The compressed deliverable omits the large temporary trajectory arrays.

```sh
export VECLIB_MAXIMUM_THREADS=1
python3 code/shrink.py
python3 code/inward.py
python3 code/limit_newton.py
python3 code/cone_probe.py
python3 code/outward.py
python3 code/extend.py build/data/rank4.npz build/returned.npz
```

[Small ranks](logs/shrink.txt) · [Inward paths](logs/inward.txt) · [Stationary refinement](logs/limit-newton.txt) · [Pole diagnostic](logs/cone-probe.txt) · [Outward paths](logs/outward.txt) · [Final joint separation](logs/returned.txt)

All five discovery programs are deterministic with binary64 arithmetic and no random seed. The run used Python 3.15.2, NumPy 2.5.5, SciPy 1.18.1 and Apple Clang 21.0.0 on arm64. The logs record times in seconds and maximum resident sets in bytes on Darwin. Intermediate clusters, failed tracks, numerical ranks and the coefficients of individual paths are exploratory. For a stable verification input use the published [returned.npz](certificates/returned.npz), checked by [digest](certificates/SHA256SUMS), in place of the regenerated discovery file. The [exact verifier](code/verify.py) never relies on the continuation history.
