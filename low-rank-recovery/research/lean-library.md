# RA-17 Lean library investigation

Search performed on 2026-12-29, New York time. This is an inventory of reusable results and limitations. A declaration listed here need not be used by RA17. Only the project's build and axiom reports certify the actual imports. Source inspection of another repository does not certify that it builds against the pins below.

## Reproducible local baseline

The [toolchain](../lean-toolchain) is Lean 4.37.0-rc1. The [manifest](../lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c). These agree with the two installed Git revisions. From the standalone directory after dependency checkout, repeat the source search with

```sh
git -C .lake/packages/mathlib rev-parse HEAD
git -C .lake/packages/TauCeti rev-parse HEAD
M=.lake/packages/mathlib/Mathlib
T=.lake/packages/TauCeti/TauCeti
rg -n 'rank_(add|neg|le_iff|map)|exists_eq_mul|le_rank_iff' "$T/LinearAlgebra/Matrix/Rank.lean"
rg -n 'existsUnique_trace_mul_eq|isClosed_setOfPred_rank_le|aeval_det_submatrix' "$T/LinearAlgebra/Matrix"
rg -n 'finrank_(matrix|range_add_finrank_ker|quotient_add_finrank)|ker_mkQ|generalized_tube_lemma|Rat.denseRange_cast|DenseRange.piMap' "$M"
rg --files "$T" | grep -Ei 'CliffordAlgebra|StiefelWhitney|EulerClass|RealProjective|Grassmannian|Semialgebraic|SignDetermination|Sturm|DeterminantalIdeal'
```

The following minimal inspection can be run separately from RA17. Its declarations were checked by local Lean probes. The trace duality module was also inspected in source.

```sh
cat > /tmp/RA17-lookup.lean <<'LEAN'
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
#check Matrix.rank_add_le
#check Matrix.rank_neg
#check Matrix.exists_eq_mul_of_rank_le
#check Matrix.le_rank_iff_exists_det_submatrix_ne_zero
#check Matrix.rank_le_iff_forall_det_submatrix_eq_zero
#check Matrix.isClosed_setOfPred_rank_le
#check Matrix.rank_smul_of_mem_nonZeroDivisors
#check Matrix.det_smul
#check Fin.sum_univ_add
#check Module.finrank_matrix
#check Module.finrank_pi
#check LinearMap.finrank_range_add_finrank_ker
#check Submodule.finrank_quotient_add_finrank
#check Submodule.ker_mkQ
#check LinearEquiv.ker_comp
#check Module.finBasisOfFinrankEq
#check Module.Basis.equivFun
#check Nat.find_spec
#check Nat.find_min'
#check Nat.findGreatest_spec
#check Nat.le_findGreatest
#check Nat.sSup_mem
#check generalized_tube_lemma
#check IsCompact.exists_forall_le'
#check isCompact_sphere
#check Rat.denseRange_cast
#check DenseRange.piMap
#check DenseRange.exists_mem_open
#check Continuous.matrix_det
#check Continuous.matrix_submatrix
#check continuous_matrix
#check Finset.sum_pos'
LEAN
lake env lean /tmp/RA17-lookup.lean
```

## Rank, counts and linear measurements

Signatures are specialized to finite index types and fields where convenient. A dot-separated module name is the file path with slashes replaced by dots and the final `.lean` removed.

| Module | Declaration and scope |
|---|---|
| [TauCeti.LinearAlgebra.Matrix.Rank](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Matrix/Rank.lean) | `Matrix.rank_add_le A B : (A + B).rank ≤ A.rank + B.rank`, `Matrix.rank_neg A : (-A).rank = A.rank`. The first requires a field and a finite column index. |
| Same | `Matrix.exists_eq_mul_of_rank_le A (h : A.rank ≤ r) : ∃ (L : Matrix m (Fin r) K) (R : Matrix (Fin r) n K), A = L * R`. The iff is `Matrix.rank_le_iff_exists_eq_mul A r`. The factors already have the prescribed width, including when the rank is smaller. |
| Mathlib.Algebra.BigOperators.Fin | `Fin.sum_univ_add (f : Fin (a+b) → M)` splits the sum at `a` using `Fin.castAdd b` and `Fin.natAdd a`. Apply entrywise to a factorization of width `r+r` and negate the second product to get a difference. |
| [Mathlib.LinearAlgebra.Matrix.Rank](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Rank.lean) | `Matrix.rank_mul_le_left`, `Matrix.rank_mul_le_right`, `Matrix.rank_le_width`, `Matrix.rank_le_height`, `Matrix.rank_submatrix_le`, `Matrix.rank_le_card_of_support_subset`, `Matrix.rank_of_det_ne_zero`, `Matrix.rank_one`, `Matrix.finrank_range_mulVecLin`. The last identifies column rank with dimension of the range. |
| TauCeti.LinearAlgebra.Matrix.Rank | `Matrix.rank_eq_card_iff_mulVec_injective` followed by `Matrix.mulVec_injective_iff_isUnit` and `Matrix.isUnit_iff_isUnit_det` in Mathlib gives the square full-rank criterion. `Matrix.rank_map A φ` preserves rank for a field homomorphism. This concerns one matrix, not all linear combinations over an extended field. |
| [TauCeti.LinearAlgebra.Matrix.Trace.Duality](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Matrix/Trace/Duality.lean) | `LinearMap.existsUnique_trace_mul_eq (f : Matrix n n R →ₗ[R] R) : ∃! ρ : Matrix n n R, ∀ x, f x = (ρ * x).trace`. Here `R` is a commutative semiring. For the problem's convention take the measurement matrix to be the transpose of this representative. |
| Mathlib.LinearAlgebra.Dimension.Constructions and Mathlib.LinearAlgebra.FiniteDimensional.Lemmas | `Module.finrank_matrix R M m n` gives the product of both index cardinalities times the coefficient dimension. `Module.finrank_pi R` gives the coordinate-space dimension. `f.finrank_range_add_finrank_ker` gives rank-nullity. Use `Submodule.finrank_le f.range` for the codomain bound. The similarly named `f.finrank_range_le` uses the domain. |
| Mathlib linear algebra of quotients and bases | `W.finrank_quotient_add_finrank` and `W.ker_mkQ` give the dimension and kernel for the quotient map. Compose with `(Module.finBasis ℝ (V ⧸ W)).equivFun.toLinearMap` and apply `LinearEquiv.ker_comp`. The quotient is now represented by a vector of real coordinates. |
| Mathlib.Data.Nat.Find | Given existence `H`, `Nat.find_spec H` and `Nat.find_min' H` give a least successful measurement count and optimality. `Nat.findGreatest_spec` and `Nat.le_findGreatest` use an explicit search bound and a successful witness. An alternative is `Nat.sSup_mem` for a nonempty, bounded set of dimensions. Classical decidability in these definitions does not implement a numerical search. |

## Positivity, rational pencils and polynomial certificates

* In TauCeti.LinearAlgebra.Matrix.Rank, `Matrix.le_rank_iff_exists_det_submatrix_ne_zero` gives `p ≤ A.rank ↔ ∃ (r : Fin p ↪ m) (c : Fin p ↪ n), (A.submatrix r c).det ≠ 0`. Its dual `Matrix.rank_le_iff_forall_det_submatrix_eq_zero` uses minors of order `p+1`. A sum over all embeddings counts each unordered pair of subsets `(p!)²` times. This factor cancels in the positivity test but must be tracked in a quantitative lower bound. `Finset.sum_pos'` needs nonnegative terms and a positive witness.
* [TauCeti.LinearAlgebra.Matrix.Rank.Closed](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Matrix/Rank/Closed.lean) supplies `Matrix.isClosed_setOfPred_rank_le (r : ℕ) : IsClosed {A : Matrix m n K | A.rank ≤ r}` for a topological field with closed points. The complement is open. In Mathlib.Topology.Instances.Matrix, `continuous_matrix` checks entries, while `Continuous.matrix_submatrix` and `Continuous.matrix_det` combine to check minors.
* `generalized_tube_lemma` in Mathlib.Topology.Compactness.Compact gives a product of open neighborhoods around two compact sets inside an open set. Apply this to one pencil and the coefficient sphere. `isCompact_sphere` needs a proper metric space. `Matrix.rank_smul_of_mem_nonZeroDivisors` extends the sphere test along nonzero rays. `Rat.denseRange_cast` from Mathlib.Topology.Algebra.Order.Archimedean, `DenseRange.piMap` from Mathlib.Topology.NhdsWithin and `DenseRange.exists_mem_open` provide simultaneous rational approximation. Preserve the rank condition on **every real coefficient vector**. Testing only rational vectors would leave a gap.
* `IsCompact.exists_forall_le'` in Mathlib.Topology.Order.Compact turns a strict lower bound on a compact set into a uniformly stronger one, even for the empty set. `Matrix.det_smul A t` gives the degree of each minor. The default function-space norm is the supremum norm. The squared Euclidean norm in the specified inequality requires either `EuclideanSpace` or an explicit norm comparison.
* [TauCeti.LinearAlgebra.Matrix.MvPolynomial](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Matrix/MvPolynomial.lean) includes `Matrix.aeval_det_submatrix_mvPolynomialX`. In TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal, `Matrix.isHomogeneous_mvPolynomialMinor` concerns the universal minor and `MvPolynomial.isHomogeneous_determinantalIdeal` the ideal generated by minors. These do not evaluate the projective degree.
* Mathlib.LinearAlgebra.Matrix.PosDef supplies `Matrix.PosSemidef.dotProduct_mulVec_nonneg`, `Matrix.PosSemidef.conjTranspose_mul_mul_same`, `Matrix.posSemidef_conjTranspose_mul_self` and `Matrix.PosDef.dotProduct_mulVec_pos`. [TauCeti.LinearAlgebra.Matrix.PosDef.Basic](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Matrix/PosDef/Basic.lean) contains `TauCeti.Matrix.posDef_map_ratCast_iff` for a finite index type. That lemma assumes **positive definiteness**. A singular PSD witness can instead be checked by a factorization with nonnegative diagonal and exact equality. One must still verify the polynomial coefficient identity.
* [TauCeti.Geometry.RealAlgebraic.CAD.Existence](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean) proves `TauCeti.exists_isCAD_signInvariant` for a finite set of real multivariate polynomials and supplies real semialgebraic projection closure. TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination proves `TauCeti.exists_isQF_realize_iff` for formulas in the ordered-ring language with parameters. The result can introduce arbitrary real parameters. It supplies no terminating executable routine for the required comparison. For univariate subproblems see `TauCeti.Sturm.sum_sign_sturmSeq_univ` in TauCeti.Algebra.Polynomial.Sturm.Infinity and `TauCeti.SignDetermination.fullInverse_mulVec_signSum_pos_iff` in TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine. The former expresses a sum of signs over distinct roots by Sturm variations at infinity. The latter recovers whole-line sign satisfiability from a finite family of sample counts.

## Topological obstructions and constructions

| Source | What can be reused and where the proof still needs work |
|---|---|
| Mathlib.Analysis.Normed.Module.Connected, Mathlib.Topology.Order.IntermediateValue | `isPreconnected_sphere (h : 1 < Module.rank ℝ E) (x : E) (r : ℝ)` and `IsPreconnected.intermediate_value` apply to the continuous determinant on a sphere. For odd square size the determinant changes sign at antipodes. |
| [TauCeti.LinearAlgebra.CliffordAlgebra.Module.Euclidean](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/CliffordAlgebra/Module/Euclidean.lean) | `TauCeti.nonempty_skewAdjointCliffordSystem_of_finrank_eq_succ` requires `finrank ℝ E = n+1` and `n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7`. `TauCeti.SkewAdjointCliffordSystem.orthonormal_op` gives orthonormal images at a unit vector. `AlgHom.exists_skew_sq_neg_id_anticommute_clm_of_finrank_eq` allows a supplied representation. TauCeti.LinearAlgebra.CliffordAlgebra.BottPeriodicity handles algebra isomorphisms. These alone do not furnish the topological upper bound for arbitrary nonsingular pencils. |
| Pinned TauCeti.Topology.Grassmannian and TauCeti.Topology.VectorBundle | Modules include Tautological, WhitneySum, StiefelFibration, Infinite.Classification and EulerClass. `TauCeti.eulerClass_eq_zero_of_forall_ne_zero` takes a continuous section and proof of nonvanishing. The Euler-class map vanishes in every degree. TauCeti.AlgebraicTopology.Cellular.RealProjective.Cup proves `TauCeti.RealProjectiveSpace.singularCup_self_ne_zero` for a nonzero degree-one mod-two class on real projective space of dimension other than one. FieldTheory.QuadraticForm.StiefelWhitney deals with quadratic forms, a different setting. |
| [Upstream Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/400c973755de58fa2b4774520d5ba0c5e58c7359/TauCeti/Topology/VectorBundle/Projectivization), Lean 4.38.0-rc2 | A newer revision adds `TauCeti.stiefelWhitneyClass_hermitianSum` in WhitneySum, `TauCeti.totalChernClass_hermitianSum` in Chern.WhitneySum, and `TauCeti.exists_isOrthogonalLineSplitting_modTwo` in Splitting.StiefelWhitney. Over compact bases with the appropriate fibre metrics, the splitting theorem gives a surjective pullback inducing an injection in cohomology. See the [2026-12-25 roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/9167e2ffbcfef7e4466dd5bb11b464d998f7b8af/TauCetiRoadmap/CharacteristicClasses/STATUS.md). Applying these tools would require constructing the actual bundle injection and proving the relevant products nonzero. |
| [ATLAS MathlibExt](https://github.com/facebookresearch/atlas-lean/tree/59c15124e53acaaffcf98f9888fad4b827fa182e/library/MathlibExt), Lean 4.36.0 | `MathlibExt.Topology.Homotopy.BorsukUlamWanted.borsukUlam` in Topology/Homotopy/BorsukUlam.lean states that each continuous map from the unit sphere of Euclidean dimension `n+1` to Euclidean dimension `n` takes equal values at two antipodes. AlgebraicGeometry/BettiCharacteristicClasses.lean requires a supplied compatible theory. The KTheory modules inspected concern C*-algebras and Waldhausen categories. |
| [PaperLib Hurwitz–Radon](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/LinearAlgebra/QuadraticForm/HurwitzRadon.lean) | `HurwitzRadon.isHurwitzAdmissible_self_iff` gives `IsHurwitzAdmissible r n n ↔ r ≤ TauCeti.radonHurwitz n` for positive `r,n`. This classifies norm-composing bilinear maps. The Adams–Lax–Phillips necessity statement concerns all nonsingular pencils. No norm-composition hypothesis can be added to that statement without proof. |
| [PaperLib topology](https://github.com/google-deepmind/formal-papers/tree/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/AlgebraicTopology/CharacteristicClass) | StiefelWhitney.lean develops graded sequences and Wu formulas. Topology/BorsukUlam/ProductSphere.lean has `AntipodalSphere.exists_zero_of_zmod2_equivariant_prod_sphere` for a specific product of spheres with dimensions powers of two and all nonempty sign characters. AlgebraicGeometry/Enumerative/SchubertDegree.lean treats Grassmannian Plücker degrees. I found no theorem here giving the RA-17 real projective intersection obstruction. |

## External search and reproducibility

On 2026-12-29 I used GitHub public file and tree APIs plus web searches. For a revision below, the reproducible GitHub REST pattern is `GET /repos/{owner}/{repo}/git/trees/{revision}`, then `GET /repos/{owner}/{repo}/git/trees/{subtree-sha}?recursive=1` for the named subdirectory. I checked the relevant source files after filtering paths by rank, low-rank recovery, Grassmannian, determinantal, Schubert, characteristic classes, Borsuk–Ulam, K-theory, Clifford, Radon–Hurwitz, real closed fields, semialgebraic, quantifier elimination, positivity and sums of squares. Search indexes may omit repositories or large files. Negative results below apply only to the inspected materials.

* For ATLAS I scanned the MathlibExt trees for AlgebraicGeometry, AlgebraicTopology, Algorithms, Coding, Computability, FieldTheory, Geometry, KTheory, LinearAlgebra, ModelTheory, RingTheory and Topology. [LowRankRecovery](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/library/MathlibExt/LinearAlgebra/Matrix/LowRankRecovery.lean) gives `eq_of_isRestrictedIsometry_two_mul`, a sufficient condition with a strict restricted isometry bound. RankMetricStability.lean handles almost commuting complex matrices. ModelTheory/RealClosedFieldQE.lean proves square-root elimination for one example. None provides the sought sharp count.
* For [OpenAI math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), Lean 4.34.1, I examined the umbrella imports, Algebra/Determinantal/Main, LinearAlgebra/MatrixFields/Conclusions/AllFieldsBound, and NumberTheory/Transcendence/{Geo/SA,Eff}/QE. Repository code queries included `"RA-17"`, `"low rank recovery"`, `"minimum rank"`, `"HurwitzRadon"`, `"StiefelWhitney"` and `"quantifier elimination"`. MatrixFields concerns the matrix multiplication exponent. Determinantal concerns a spectral plane. [Eff/QE.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Eff/QE.lean) assembles a quantifier-elimination theorem via sign queries and DNF. The auxiliary Geo/SA/QE file defines a proposition class, so importing just that file would leave a proof obligation.
* For [DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/tree/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib) I scanned AlgebraicGeometry, AlgebraicTopology, Computability, Geometry, LinearAlgebra, ModelTheory, Optimization, RingTheory and Topology. Its [manifest](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/lake-manifest.json) pins Tau Ceti `8da081f38942c3b2b4930ac863f772106d6ef9d8` and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` with Lean 4.37.0. In ModelTheory/Algebra/IsRealClosed/Decidability.lean, `FirstOrder.OrderedRing.computablePred_realize_real_of_computable_encode` needs a primcodable input type and proof that the sentence codes are computable. BoxPositivity.lean supplies a worked family with universal box coordinates followed by existential weights. The quantifier order matters. Optimization/SumOfSquares/RationalGram.lean gives `Optimization.SumOfSquares.exists_hom_sq_sum_of_exists_real_posDef_homGramPolyOver`, extracting rational homogeneous squares from a real **positive definite** Gram matrix of a rational polynomial. Strict positivity of a form alone is a different hypothesis.
* Additional searches included `"holds_qe" "isQF_qe"`, `"HurwitzRadon"`, `"StiefelWhitney" "Grassmannian"`, `Lean 4 executable quantifier elimination real closed fields`, `Lean 4 verified sum of squares certificates` and `Lean 4 real low rank matrix recovery RA-17`. The [Lean Eval task](https://leanprover.github.io/lean-eval-leaderboard/problems/rcf_quantifier_elimination/) requires correctness and quantifier-freeness. The [Astrio implementation](https://github.com/astrio-labs/forall-lean-eval/blob/7650b121f37adc88b413f9fdffb52d951f13dff9/proofs/rcf_quantifier_elimination/Submission.lean), Lean 4.33.0, explicitly defines a noncomputable `qe` and proves `isQF_qe` and `holds_qe`. Other candidates include [leanprover/hex-rcf](https://github.com/leanprover/hex-rcf) for univariate real arithmetic, [leanprover/sos](https://github.com/leanprover/sos) for rational SOS, [lean-matrix-sos](https://github.com/selpoG/lean-matrix-sos) for univariate polynomial matrices and [LeanCert](https://github.com/alerad/leancert) for intervals. The default branches inspected use Lean 4.37.0 for hex-rcf and 4.37.1 for sos and LeanCert. These are leads for future certificates, with no external solver output admitted as a theorem.
* The installed Lean toolchain includes `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `leanexport` and `nanoda_bin`. [Lean's external kernel documentation](https://lean-lang.org/doc/reference/latest/External-Kernels/) explains their different trust and input boundaries. Rechecking a module against imported declarations still requires auditing every imported theorem on the actual dependency path.

I found no source in the reviewed libraries establishing the full optimal measurement count, a catalog of the real high-minimum-rank spaces, or a ready-to-apply obstruction resolving the named one-integer gaps. The ordinary rank, kernel, trace and openness steps have direct local support. Any claim of optimality beyond those deductions needs its own formal argument.
