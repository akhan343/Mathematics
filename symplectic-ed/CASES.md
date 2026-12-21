# Sixteen diagonal cases for SP-03

**Lean proves that the only possible case index is 13.** For algebraically independent $d$, [the case equations](logs/equation14.txt#L2766) force $k=13$. The [proof](lean/SP03/JetCount.lean) needs no separate finiteness assumption for this implication. [Theorem 22.1](symplectic.pdf#page=156) also claims existence in the written argument. Lean still needs the [degree ceiling](logs/equation14.txt#L2801) and either finiteness of the diagonal fiber or the [projective test](lean/SP03/ConeCriterion.lean) for that stronger conclusion. The [rank argument](CONE.md) for the test remains outside Lean.

The target is the generic degree $D_4=31{,}392$. Under this target the earlier finite-fiber test reads $b_*+k=763$ and $\lambda=32k$. Here $b_*$ is the complex dimension of the joint character space `mirrorMinus d`, including multiplicities. The previous regular-orbit bounds restricted $k$ to the integers from 1 to 16. This is a list of alternatives under the target. The equality itself still needs proof in Lean.

## Assignment and outcome

Each case was assigned to a separate agent. The fourth and fifth columns identify the auxiliary $W_{41}=0$ line by orientation and the signs of $(e/\mathrm i,\epsilon,\gamma/\mathrm i)$ in the grouping $(1,4),(2,3)$ of [Theorem 20.7](symplectic.pdf#page=141). Each leading line can participate in the same deformation. The assignment does not associate a particular loss to any one line.

| Case $k$ | $b_*$ | $\lambda$ | Orientation | Signs | Investigation | Result under target |
|---:|---:|---:|---|---|---|---|
| 1 | 762 | 32 | Direct | − − − | Symmetry orbit of one marked direction | Below pole bound |
| 2 | 761 | 64 | Direct | − − ＋ | Hahn conjugates of a cubic branch | Below pole bound |
| 3 | 760 | 96 | Direct | − ＋ − | The six and 22 transverse directions | Below pole bound |
| 4 | 759 | 128 | Direct | − ＋ ＋ | Radial inversion and the tangent rank test | Below pole bound |
| 5 | 758 | 160 | Direct | ＋ − − | Stationary points and moving sections | Below pole bound |
| 6 | 757 | 192 | Direct | ＋ − ＋ | Frame signs and Sylvester equations | Below pole bound |
| 7 | 756 | 224 | Direct | ＋ ＋ − | Cubic term at the other stationary points | Below pole bound |
| 8 | 755 | 256 | Direct | ＋ ＋ ＋ | Sign symmetry at a mark | Below pole bound |
| 9 | 754 | 288 | Transpose | − − − | Weighted lifting at trace zero | Below pole bound |
| 10 | 753 | 320 | Transpose | − − ＋ | Quadratic correction from eliminating transverse variables | Below pole bound |
| 11 | 752 | 352 | Transpose | − ＋ − | Gram orders and coordinates in the divergent chart | Below pole bound |
| 12 | 751 | 384 | Transpose | − ＋ ＋ | Bordered minors and change of chart | Below pole bound |
| 13 | 750 | 416 | Transpose | ＋ − − | Three more free orbits, giving 314 in total | Theorem 22.1 |
| 14 | 749 | 448 | Transpose | ＋ − ＋ | Polar obstruction on 96 other lines | Below length bound |
| 15 | 748 | 480 | Transpose | ＋ ＋ − | Moving-line symmetry and singular multiplicities | Below length bound |
| 16 | 747 | 512 | Transpose | ＋ ＋ ＋ | Two-column phase on each conic | Below length bound |

## How the exclusions work

1. [Theorem 21.1](symplectic.pdf#page=142) constructs 416 poles on one deformation, so finite specialization gives $\lambda\ge416$. This excludes the first twelve cases. Each conic supplies two moving poles, eighteen from the marks, sixteen from the remaining stationary angles and sixteen from the trace angles. The last number uses four branches per trace line. Counting three choices of a cube root as a second multiplicity would overcount.
2. [Proposition 21.2](symplectic.pdf#page=143) uses the [new certificate](certificates/diagonal-free.npz) to replace the old 311 free orbits by 314. The [exact check](logs/diagonal-free.txt) certifies 10,048 pairwise distinct simple points on these orbits. Combining the improved free-orbit bound with the earlier, disjoint stabilizer classes gives $R\ge30{,}976$. For finite fiber the [character formula](lean/SP03/DiagSectorCorrection.lean) gives $b_*\ge750+r$ where $32r$ is the complete length supported at singular points. This excludes cases 14 through 16 independently of the new pole analysis.
3. [Theorem 21.4](symplectic.pdf#page=154) gives a deformation through any chosen affine point. If that point is singular its bounded branch is additional to the regular ones. Equality would force finiteness and reducedness, closing the possible infinite-fiber exception in this argument.
4. [Section 22](symplectic.pdf#page=156) computes the upper bound by localizing the original quadratic form. The two bundle characteristics are $1056$ and $-3984$. The signed extension formula gives $E_{4,3}=6816$ and $E_{4,4}=15600$. The weighted degeneration now gives $D_4=31{,}392$ independently of the diagonal bounds.
5. [The final count](symplectic.pdf#page=161) uses $30{,}976+416=31{,}392$. A singular diagonal point would force at least $31{,}393$ solutions after deforming through that point. Thus all points are simple and the full quotient has length $30{,}976$. The character identity yields $b_*=(30{,}976-6976)/32=750$ and the loss formula gives $\lambda=416$, hence $k=13$.

## Verification boundary

[Theorem 23.1](symplectic.pdf#page=163) and [Corollary 23.2](symplectic.pdf#page=165) now have kernel proofs. The lower bounds $U\ge8,V\ge27,W\ge20,Z\ge314$ are simultaneous theorems for independent data. They give $R\ge30{,}976$ and $D_4\ge30{,}978$ without a finiteness assumption. The [case equations imply $k\le13$](lean/SP03/FlowConclusion.lean) even without assuming a finite fiber in advance. [Theorem 24.1](symplectic.pdf#page=171) adds 416 simultaneous poles. Hence $\lambda\ge416$ when the fiber is finite. Since $k\le13$ and $b_*+k=763$ give $b_*\ge750>0$, the case equations themselves imply finiteness and then $k\ge13$.

For the lower bound there is a [shorter test on straight rays](symplectic.pdf#page=169). Fix one independent diagonal $d$. The velocity for each example may be chosen separately, with its entries algebraically independent over the [field generated by the diagonal and the template entries](lean/SP03/FlowRayField.lean). The [root interchange](lean/SP03/FlowRayAux.lean) shows that one simple root of the moving cut suffices. The [seven individual tests](lean/SP03/FlowRaySeven.lean) and [partial sum theorem](lean/SP03/FlowRayPartial.lean) give the contributions below. Each example needs an actual lift on such a ray or a sufficient polynomial certificate.

| Standard leading term | Number of tests | Poles per successful test | Required nonzero coefficient of $X$ |
|---|---:|---:|---:|
| Mark | 3 | 48 | $t^{2/3}$ |
| Ordinary stationary point | 2 | 64 | $t^{1/2}$ |
| Trace zero | 1 | 128 | $t^{1/4}$ |
| One moving root | 1 | 16 | $t^0$ |

The last column follows from an [all-rank obstruction](lean/SP03/FlowRayEdge.lean). At leading exponent $q$ and data order $p>0$, the coefficient at $q+p$ determines the leading matrix within each fixed left eigenspace, even modulo the stated linear equations. Thus all seven scaled solutions require a nonzero term at $s^{12}$. This applies to the full solution. An approximate seed can acquire this term during lifting.

The [earlier seven-test theorem](logs/equation14.txt#L2158) remains useful for alternative certificates. [Section 24](symplectic.pdf#page=171) bypasses the identification of individual stationary labels by lifting eight distinct ordinary and four distinct trace roots directly. Together with the three marked pairings and moving cuts, [the Lean proof](lean/SP03/JetDeformation.lean) supplies the full lower bound. The [remaining degree ceiling](logs/equation14.txt#L2801) suffices to prove the generic equality. Finiteness of the diagonal fiber would additionally yield the entire case-thirteen conclusion.

The new [polynomial test](lean/SP03/FlowPoleSeven.lean) uses six fixed types and a moving conic cut on the transformed inputs. The [residual criterion](lean/SP03/FlowResidualCoeff.lean) takes coefficient equalities up through degree $2j$ and a determinant of order $j$. Supplying those witnesses for all of the required paths still lies outside the formal proof. The [generic modulus criteria](lean/SP03/FlowModuli.lean) give an alternative route to (14.6).

The [affine wall identity](lean/SP03/CaseFlowSum.lean) and [transverse deformation theorem](lean/SP03/CaseFlowThrough.lean) have Lean proofs. The deformation through a specified point preserves its first derivative even after perturbing to independent data. The remaining uniform estimate `LocalPoles` requires 416 escaping matrices for those first derivatives. The [exact parametrization on one ray](lean/SP03/CaseFlowBranches.lean) uses labeled witnesses. The [printed hypotheses](logs/equation14.txt#L1727) distinguish these inputs. [Kernel replay](logs/case-flow-replay.txt) checked all ten CaseFlow modules, all sixteen DiagPhase modules and Main.

The [alternative proof](symplectic.pdf#page=176) needs the projective test only for the possible leading matrices. Under that hypothesis the [Lean theorem](logs/equation14.txt#L2994) gives the through-point property, so the separate uniform estimate `LocalPoles` is unnecessary on this route.

Use [the contraction evaluator](code/case_flow.py) for the triangular sums and [the direct simplex test](code/check_case_cones.py) for eight rational examples. Their [integer](logs/case-flow.txt) and [rational](logs/case-cones.txt) outputs check arithmetic. The written geometric proof identifies that arithmetic with critical point counts.

[Lean statements with all hypotheses](logs/equation14.txt) and [kernel replay](logs/phase-replay.txt) are available. Lean checks the angular polynomial tests, all 144 fixed lines, the initial trace system, the velocity tests on both orientations, and the implications of the stated certificate and lifting inputs. The key interfaces are [`Witnesses`](lean/SP03/DiagPhaseRay.lean), [`Packets`](lean/SP03/DiagPhaseCases.lean), [`Through`](lean/SP03/DiagPhaseThrough.lean) and [`equation_iff`](lean/SP03/DiagPhaseDecision.lean). The matrix chart elimination, construction of the escaping lifts and stationary jet calculations are written or computational arguments. The exclusions of cases 1 through 12 use them.

For the four branch types see [Section 21](symplectic.tex), the [two residue tables and fourth-order check](logs/diag-phase.txt) and the [separate test on 96 rank-four directions](logs/diagonal96.txt). The latter directions are excluded as residues of possible leading poles, so they contribute nothing to the new lower bound. See [the reproduction instructions](README.md#simultaneous-branches-and-the-sixteen-cases).
