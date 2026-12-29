# Lean library survey for FR-09

Search and local checks on 2026-12-29. This file separates the libraries available at the project revision, candidate external sources, and the local declaration probe. None of the source searches establishes the novelty of an individual proof. I found no ready-to-import formal resolution of the universal existence question.

## Reproducible baseline

The project pins [Lean 4.37.0-rc1](https://github.com/leanprover/lean4/tree/0b77e12952ad39077d80d8bd6b66d601f225c321), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c). The observed Lean commit was `0b77e12952ad39077d80d8bd6b66d601f225c321` and Lake reported `5.0.0-src+0b77e12` on arm64 macOS. The resolved commits in [lake-manifest.json](lake-manifest.json) agree with `git rev-parse HEAD` in the inspected dependency trees. The probe ran both in the parent workspace and in the standalone project with these same pins. The `master` input recorded for the transitive Mathlib dependency is resolved by the manifest to the exact commit above.

## Frame and conference equivalence

The key reusable step is the [rectangular Gram factorization](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Analysis/Matrix/GramFactorization.lean). With `[RCLike 𝕜] [Fintype m] [Finite n]` and `B : Matrix n n 𝕜`, the conclusion of `Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le` is

```lean
B.PosSemidef → B.rank ≤ Fintype.card m → ∃ V : Matrix m n 𝕜, B = Vᴴ * V
```

Instantiate `m := Fin d`. The neighboring `Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self` gives the biconditional. The following table lists supporting declarations and the local obligations they help discharge. The notation for theorem types here omits implied instances. The probe at the end prints the exact types.

| Module | Relevant API and mathematical role |
| --- | --- |
| `Mathlib.LinearAlgebra.Matrix.Hermitian` | `Matrix.IsHermitian A` means `Aᴴ = A`. Use `IsHermitian.ext`, `IsHermitian.apply`, `IsHermitian.fromBlocks` and `IsHermitian.reindex` in the matrix namespace. |
| `Mathlib.LinearAlgebra.Matrix.PosDef` | With `open scoped ComplexOrder`, `Matrix.posSemidef_conjTranspose_mul_self G` and `Matrix.PosSemidef.smul` support the identity `G = (1/2) • (Gᴴ * G)`. |
| [TauCeti.LinearAlgebra.Trace.Idempotent](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Trace/Idempotent.lean) | `TauCeti.LinearMap.trace_eq_mul_finrank_range` takes `f * f = a • f` and returns `LinearMap.trace K M f = a * ↑(Module.finrank K f.range)` for a finite-dimensional endomorphism over a field. It covers `a = 2` directly. |
| `Mathlib.LinearAlgebra.Trace`, `Mathlib.LinearAlgebra.Matrix.Rank` | `Matrix.trace_toLin'_eq A` identifies the trace. `Matrix.finrank_range_mulVecLin A` gives `Module.finrank R A.mulVecLin.range = A.rank`. This equality needs the lemma since rank is defined via column span. `Matrix.toLinAlgEquiv'` transports multiplication and scalar identities. |
| `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.LinearAlgebra.Matrix.PosDef` | `Matrix.trace_mul_comm` and `Matrix.trace_mul_cycle` allow cyclic shifts of rectangular factors. `Matrix.trace_conjTranspose_mul_self_eq_zero_iff` says `(Dᴴ * D).trace = 0 ↔ D = 0`. With `D = V * Vᴴ - (2 : ℂ) • 1` the trace can be reduced to traces of `G` and `G * G`. Rectangular factors cannot simply be canceled without a rank argument. |
| `TauCeti.LinearAlgebra.Matrix.Rank`, `TauCeti.LinearAlgebra.Matrix.Range` | Alternative cancellation method. `Matrix.rank_eq_card_iff_mulVec_injective B` characterizes full column rank. `Matrix.mul_left_cancel_of_mulVec_injective` cancels such a factor. `Matrix.rank_conjTranspose_mul_self` and `Matrix.rank_self_mul_conjTranspose` in Mathlib give the needed rank identities. |
| [Mathlib.LinearAlgebra.Matrix.Charpoly.Basic](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean) | For `A : Matrix m n R`, `B : Matrix n m R` and `card n ≤ card m`, `Matrix.charpoly_mul_comm_of_le` returns `(A*B).charpoly = X^(card m - card n) * (B*A).charpoly`. Use `A = Vᴴ` and `B = V` with `Matrix.smul_one_eq_diagonal` and `Matrix.charpoly_diagonal` to express multiplicities. |
| `Mathlib.Analysis.Matrix.Spectrum` | `Matrix.IsHermitian.spectral_theorem` gives unitary diagonalization with real eigenvalues embedded in the scalar field. `rank_eq_card_non_zero_eigs` and `trace_eq_sum_eigenvalues` under the same namespace give rank and trace formulas. |
| `Mathlib.Analysis.InnerProductSpace.GramMatrix`, `Mathlib.Analysis.InnerProductSpace.PiL2` | `Matrix.gram_eq_conjTranspose_mul` uses an orthonormal coordinate basis. `EuclideanSpace.inner_eq_star_dotProduct x y` returns `inner 𝕜 x y = y.ofLp ⬝ᵥ star x.ofLp`. Conjugation is on the first argument. `inner_self_eq_norm_sq_to_K` identifies diagonal entries. The Euclidean space norm differs from the default sup norm on plain functions. |
| `Mathlib.Analysis.Complex.Norm`, `Mathlib.Basic.Complex.Basic` | `Complex.normSq_eq_norm_sq`, `Complex.mul_conj` and `Complex.norm_mul_self_eq_normSq` move between complex products, real squared moduli and norms. |

## Structured constructions

- [Mathlib.LinearAlgebra.Matrix.Circulant](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Matrix/Circulant.lean) uses `circulant v i j = v (i - j)`. In this orientation the shift for row indices `i,j` in `A * Aᴴ` is `j - i`, with the reindexing `Equiv.subLeft i` in `Fintype.sum_equiv`. `Matrix.conjTranspose_circulant` returns `circulant (star fun i => v (-i))`. `Matrix.circulant_mul_comm` applies to any finite additive commutative group and commuting entries. `Matrix.circulant_mul`, `circulant_single_one`, `circulant_inj` and `circulant_col_zero_eq` give product, identity and recovery rules. `ZMod d` requires `[NeZero d]` for finiteness.
- `Mathlib.Data.Matrix.Block` and `Mathlib.LinearAlgebra.Matrix.ConjTranspose` give `Matrix.fromBlocks_multiply`, `fromBlocks_conjTranspose`, `fromBlocks_one`, `fromBlocks_smul`, `fromBlocks_inj`. `Matrix.fromBlocks` uses sum types. `Matrix.reindexAlgEquiv ℂ ℂ e` for a square index equivalence `e` handles changes of index. For rectangular products use `Matrix.reindexLinearEquiv_mul` or `Matrix.submatrix_mul_equiv`, and `Matrix.conjTranspose_reindex` for the adjoint.
- `Mathlib.LinearAlgebra.Matrix.Kronecker` with `open scoped Kronecker` contains `Matrix.mul_kronecker_mul` oriented `(A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D)`. Also available are `Matrix.conjTranspose_kronecker`, `kronecker_apply`, `one_kronecker_one`, `add_kronecker`, `kronecker_add`, `smul_kronecker` and `kronecker_smul`. `Mathlib.LinearAlgebra.Matrix.HadamardMatrix` supplies `Matrix.IsHadamard.of_mul_conjTranspose`, requiring entrywise unitarity, the scaled identity and regularity of the order scalar. `Matrix.IsHadamard.kronecker` preserves that predicate. The condition on the diagonal of a conference matrix needs its own treatment.
- `Mathlib.Analysis.Fourier.ZMod` defines `ZMod.dft` as a complex-linear equivalence. `ZMod.dft_apply Φ k` uses `∑ j, ZMod.stdAddChar (-(j * k)) • Φ j`, with no forward scaling. `ZMod.dft_dft Φ` gives `fun j => (N : ℂ) • Φ (-j)` and `ZMod.invDFT_apply'` normalizes the inverse by `(N : ℂ)⁻¹`. `TauCeti.Analysis.Fourier.ZMod` has reduction and integrality lemmas `ZMod.dft_comp_natCast_val` and `ZMod.dft_apply_mem`.
- `Mathlib.FieldTheory.Finite.GaloisField` gives `GaloisField p n` for `[Fact p.Prime]`. `GaloisField.card p n hn` returns `Nat.card (GaloisField p n) = p ^ n` for `hn : n ≠ 0`. Use `Fintype.ofFinite`, `Nat.card_eq_fintype_card` and `ringChar.eq (GaloisField p n) p` to interface with cardinality and characteristic.
- `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic` supplies `quadraticChar_sum_zero` for odd characteristic, `quadraticChar_sq_one` and `quadraticChar_dichotomy` for nonzero arguments and `quadraticChar_neg_one` for the sign. `Mathlib.NumberTheory.GaussSum` includes `gaussSum_sq` for a nontrivial quadratic multiplicative character and a primitive additive character. The [Tau Ceti quadratic character file](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean) already evaluates the correlation sum needed for the finite-field kernel. Its `TauCeti.sum_quadraticChar_mul_sub` has the following type under `[Field F] [Fintype F] [DecidableEq F]`.

```lean
(hF : ringChar F ≠ 2) → (c : F) →
  ∑ u : F, quadraticChar F (u * (c - u)) =
    quadraticChar F (-1) * if c = 0 then (Fintype.card F : ℤ) - 1 else -1
```

## Analysis and machine certification

| Topic | Pinned declarations, scope and remaining obligations |
| --- | --- |
| Banach fixed point | [Mathlib.Topology.MetricSpace.Contracting](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/MetricSpace/Contracting.lean) has `ContractingWith.exists_fixedPoint'` on a complete set with a self-map, contraction of the restricted map, an initial point in the set, and finite extended distance to its image. It returns a fixed point, convergence and an error estimate. `LipschitzOnWith.mapsToRestrict` transfers the bound and `IsClosed.isComplete` covers a closed ball. `ContractingWith.fixedPoint_unique'` gives uniqueness on a metric space. |
| Brouwer | `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint` has `TauCeti.brouwerFixedPoint_compactConvex_continuousOn`. For a nonempty compact convex set with finite-dimensional span, continuity on the set and a self-map suffice for a fixed point. This result alone gives neither a Jacobian estimate nor uniqueness. |
| Uniform matrix norm | `Mathlib.Analysis.Matrix.Normed` with `open scoped Matrix.Norms.Operator` gives `Matrix.linfty_opNorm_def` as the supremum of row sums of nonnegative norms and `Matrix.linfty_opNorm_mulVec A v : ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖`. `Matrix.linfty_opNorm_eq_opNorm` and `Matrix.linfty_opNorm_toMatrix` identify the corresponding operator norm. |
| Invertibility | `isUnit_one_sub_of_norm_lt_one` from `Mathlib.Analysis.SpecificLimits.Normed` applied to `1 - M * J` gives invertibility of `M * J` after simplifying. `isUnit_of_mul_isUnit_left` applies to a Dedekind-finite monoid. `Matrix.mulVec_injective_iff_isUnit` identifies the injectivity required to recover a zero from a preconditioned fixed point. |
| Derivatives | `Mathlib.Analysis.Calculus.MeanValue` supplies `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` and `Convex.lipschitzOnWith_of_nnNorm_fderiv_le` on a convex set with a certified derivative bound. `Mathlib.Analysis.Calculus.Implicit` and `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv` supply `HasStrictFDerivAt.implicitFunctionDataOfComplemented` and `HasStrictFDerivAt.localInverse` under surjectivity with complemented kernel or a continuous linear equivalence, respectively. Both are local statements. |
| Polynomial Jacobian | `TauCeti.Analysis.MvPolynomial.Jacobian` provides `MvPolynomial.hasFDerivAt_eval`, `TauCeti.fderiv_eval_family` and `TauCeti.surjective_fderiv_eval_family_iff`. The derivative of evaluation on a polynomial family is the linear map of the formal Jacobian. For rational phases one must also establish that the denominators are nonzero and track any scaling of the equations. |
| Arithmetic | `Mathlib.Data.Rat.Cast.Lemmas` and `Mathlib.Data.Rat.Cast.Order` handle casts and comparison of rational numbers. `Mathlib.Algebra.QuadraticAlgebra.Basic` and `Mathlib.NumberTheory.Zsqrtd.GaussianInt` provide optional representations. `ring`, `field_simp`, `norm_num` and `decide +kernel` can verify identities or finite integer inequalities. Correct reduction of the original equations to those inequalities is a separate proof obligation. |

The searches did not locate a packaged result at the project pin giving the rational-phase autocorrelation Jacobian, the specific remainder constants in the question, the numerical data for individual witnesses, or a general propagation theorem addressing FR-09. A generic fixed-point theorem does not certify any particular data.

## Other formalizations inspected on 2026-12-29

These entries describe source inspection. They are not additional trusted imports or independent audits.

- [Tau Ceti at cbc82c39](https://github.com/TauCetiProject/TauCeti/tree/cbc82c39a3769b1e927ea5aa21a847019f72402d) used Lean 4.38.0-rc2. [Matrix.Coherence](https://github.com/TauCetiProject/TauCeti/blob/cbc82c39a3769b1e927ea5aa21a847019f72402d/TauCeti/Analysis/Matrix/Coherence.lean) contains `Matrix.welch_bound` and `Matrix.welch_bound_eq_iff`, including the equality characterization for unit columns when there are at least two columns. [Equiangular.Basic](https://github.com/TauCetiProject/TauCeti/blob/cbc82c39a3769b1e927ea5aa21a847019f72402d/TauCeti/Analysis/InnerProductSpace/Equiangular/Basic.lean) defines `TauCeti.IsEquiangular`. Its [Seidel converse](https://github.com/TauCetiProject/TauCeti/blob/cbc82c39a3769b1e927ea5aa21a847019f72402d/TauCeti/Analysis/InnerProductSpace/Equiangular/OfSeidelMatrix.lean) concerns real sign graphs. The newer [Krawczyk module](https://github.com/TauCetiProject/TauCeti/blob/cbc82c39a3769b1e927ea5aa21a847019f72402d/TauCeti/Numerics/Interval/Krawczyk.lean) contains `TauCeti.krawczyk_of_hasFDerivWithinAt` and `TauCeti.krawczyk_of_linearResidual`. Given an interval Jacobian enclosure and strict interior inclusion, they prove invertibility and existence of a unique enclosed zero. These modules are absent from the FR-09 pin.
- [ATLAS MathlibExt](https://github.com/facebookresearch/atlas-lean/tree/2c163d1726640a0c4d5b9d63562abacdad0382d8/library/MathlibExt) used Lean 4.36.0. A workspace copy has four ported files for Hahn series, Puiseux, Hensel factorization and distinct eigenbases. [DistinctEigenbasis](https://github.com/facebookresearch/atlas-lean/blob/2c163d1726640a0c4d5b9d63562abacdad0382d8/library/MathlibExt/LinearAlgebra/Eigenspace/DistinctEigenbasis.lean) requires as many distinct eigenvalues as dimension. A repeated two-point spectrum needs a different argument. GitHub code search in ATLAS returned no hits even for some common terms, so its index did not justify an absence claim.
- [OpenAI mathematics](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) used Lean 4.34.1 at inspection. [PlanarPacking.Intervals](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis/PlanarPacking/Intervals.lean) provides scaled integer `RBox` and `CBox` containment and operation checks in `OAI.SharpPlanar.IntegerIntervals`. [FastVectorArithmetic](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Programs/FastVectorArithmetic.lean) uses rational balls for three-dimensional vectors. Both are specialized to other problems. Matrix multiplication complexity results in this repository do not establish the geometric conditions here.
- Matt Palmer's [Paley conference formalization](https://github.com/mattppal/paley-conference/blob/main/PaleyConference/Conference.lean), Lean 4.32.0, includes `PaleyConference.paleyConferenceMatrix_mul_transpose_of_char` for every odd-characteristic field and `paleyConferenceMatrix_isSymm_of_mod_four` for order parameter `q ≡ 1 mod 4`. The former is a real transpose product identity and does not give Hermitian symmetry in the other congruence class. [A skew-symmetric quaternary conference matrix of order 98](https://github.com/skyho0526/skew-quaternary-conference-matrix-98), Lean 4.36.0, uses skew transpose symmetry. That symmetry over complex phases does not in general imply skew adjointness. [yudaikobayashi's work on flat ETFs](https://github.com/yudaikobayashi/maximal-complex-etf-flat) addresses `d²−d+1` vectors.
- [LeanCert](https://github.com/alerad/leancert/blob/main/LeanCert/Validity/Krawczyk.lean), Lean 4.37.1, gives `LeanCert.Validity.verify_unique_system_root` with hypothesis `krawczykCheck F X cert cfg = true` for a finite family of supported expressions. Its [checker](https://github.com/alerad/leancert/blob/main/LeanCert/Engine/RootFinding/Krawczyk.lean) tests a rational determinant, a preconditioned interval Jacobian bound and interval inclusions. Porting or repinning, proving the expression semantics, and kernel reduction of the checks would all be needed here.
- [Bastiaan Braams's lean-NASC](https://github.com/bjbraams/lean-NASC/blob/main/NASC/VerifiedComputation/Enclosures.lean), Lean 4.36.0, has `NASC.existsUnique_zero_of_krawczyk_subset_interior` using averaged Jacobians. [Harald Schilly's interval Newton development](https://github.com/haraldschilly/math-convex-analysis/blob/main/ConvexAnalysis/IntervalNewton.lean), Lean 4.38.0-rc2, supplies `ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior` with slope enclosures. [Newton–Kantorovich](https://github.com/victorliu5296/newton-kantorovich-theorem/blob/main/NewtonKantorovichTheorem/NewtonKantorovich1Constant.lean), Lean 4.10.0-rc2, includes `newton_seq_converges` and `zero_unique` with a continuous-linear-equivalence derivative setup. [girving/interval](https://github.com/girving/interval), Lean 4.35.0, supplies conservative real and complex interval arithmetic. No compatibility with the project revision is inferred from a version number alone.

## Search log and checks

On 2026-12-29 the local investigation used `rg` on `.lake/packages/mathlib/Mathlib`, `.lake/packages/TauCeti/TauCeti` and the workspace ATLAS subset. Search families included `equiangular|tight.?frame|conference.?matrix|GramFactor|idempotent|trace_eq_mul_finrank_range`, `circulant|Kronecker|Hadamard|quadraticChar|gaussSum|Fourier|autocorrelation`, and `Contracting|Krawczyk|BrouwerFixedPoint|Kantorovich|Jacobian|linfty_opNorm`. The GitHub code search included Mathlib, Tau Ceti, OpenAI mathematics and ATLAS with analogous queries. Public repository searches included `Lean conference matrix`, `Lean equiangular`, `Fallon Iverson equiangular`, `Hermitian conference matrix`, `Lean interval arithmetic`, `Lean Newton Kantorovich`, `MathlibExt` and `mathlib-extension`. Search-engine results, direct source retrieval, and upstream toolchain files were cross-checked where available. GitHub search is indexed and incomplete. Branch links can change over time.

At the inspected pins, 82 declaration checks and five transitive axiom queries succeeded. The five axiom queries each returned exactly `propext`, `Classical.choice` and `Quot.sound`. These checks concern library declarations only. A project audit must separately inspect every theorem actually used, and should track generated and private declarations. The installed `leanchecker` replays declarations in Lean's kernel against imports. `lean4lean` is a separate implementation. According to the [pinned Lake help](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/lean/lake/Lake/CLI/Help.lean), `lake check --paranoid` includes multiple checkers and expects Linux bubblewrap for sandboxed checks. A replay through Lean's own kernel is distinct from external kernel validation.

To reproduce the library probe from the standalone project after obtaining the pinned dependencies and Mathlib cache, save the following final code block as `Probe.lean` outside the library source tree. Run `lake build TauCeti.Analysis.Matrix.GramFactorization TauCeti.LinearAlgebra.Trace.Idempotent`, then `lake env lean Probe.lean`. This diagnostic imports all of Mathlib for convenience.

```lean
import Mathlib
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Trace.Idempotent

open Matrix
open scoped ComplexOrder Kronecker
#check Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le
#check Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self
#check Matrix.posSemidef_conjTranspose_mul_self
#check Matrix.PosSemidef.smul
#check Matrix.IsHermitian.pow
#check Matrix.toLinAlgEquiv'
#check TauCeti.LinearMap.trace_eq_mul_finrank_range
#check Matrix.trace_toLin'_eq
#check Matrix.rank
#check Matrix.finrank_range_mulVecLin
#check Matrix.rank_eq_finrank_range_toLin
#check Matrix.rank_eq_card_iff_mulVec_injective
#check Matrix.trace_mul_comm
#check Matrix.trace_conjTranspose_mul_self_eq_zero_iff
#check Matrix.IsIdempotentElem.eq_zero_of_trace_eq_zero
#check Matrix.charpoly_mul_comm_of_le
#check Matrix.charpoly_diagonal
#check Matrix.smul_one_eq_diagonal
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.IsHermitian.rank_eq_card_non_zero_eigs
#check Matrix.IsHermitian.trace_eq_sum_eigenvalues
#check Matrix.conjTranspose_circulant
#check Matrix.circulant_mul_comm
#check Matrix.fromBlocks_multiply
#check Matrix.fromBlocks_conjTranspose
#check Matrix.fromBlocks_inj
#check Matrix.fromBlocks_one
#check Matrix.mul_kronecker_mul
#check Matrix.conjTranspose_kronecker
#check Matrix.IsHadamard.of_mul_conjTranspose
#check Matrix.IsHadamard.kronecker
#check Matrix.reindexAlgEquiv
#check Matrix.reindexLinearEquiv
#check Matrix.reindex_apply
#check Matrix.conjTranspose_reindex
#check Complex.normSq_eq_norm_sq
#check Complex.mul_conj
#check Complex.norm_mul_self_eq_normSq
#check EuclideanSpace.inner_eq_star_dotProduct
#check EuclideanSpace.norm_eq
#check inner_self_eq_norm_sq_to_K
#check Matrix.gram_eq_conjTranspose_mul
#check quadraticChar_sum_zero
#check quadraticChar_dichotomy
#check quadraticChar_sq_one
#check quadraticChar_neg_one
#check GaloisField.card
#check GaloisField
#check ZMod.dft_apply
#check ZMod.dft_dft
#check ZMod.invDFT_apply'
#check ContractingWith.exists_fixedPoint'
#check ContractingWith.fixedPoint_isFixedPt
#check ContractingWith.fixedPoint_unique'
#check LipschitzOnWith.mapsToRestrict
#check Convex.norm_image_sub_le_of_norm_fderiv_le
#check Convex.lipschitzOnWith_of_nnNorm_fderiv_le
#check isUnit_one_sub_of_norm_lt_one
#check Matrix.mulVec_injective_iff_isUnit
#check Matrix.linfty_opNorm_mulVec
#print axioms Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le
#print axioms TauCeti.LinearMap.trace_eq_mul_finrank_range
#print axioms Matrix.charpoly_mul_comm_of_le
#print axioms Matrix.circulant_mul_comm
#print axioms ContractingWith.exists_fixedPoint'
open scoped Matrix.Norms.Operator
#check Matrix.linfty_opNorm_def
#check Matrix.linfty_opNorm_eq_opNorm
#check Matrix.linfty_opNorm_toMatrix
#check Matrix.reindexLinearEquiv_mul
#check Matrix.submatrix_mul_equiv
#check isUnit_of_mul_isUnit_left
#check ringChar.eq
#check GaloisField.finrank
#check gaussSum_sq
#check Matrix.IsHadamard
#check IsClosed.isComplete
#check Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
#check HasStrictFDerivAt.localInverse
#check HasStrictFDerivAt.implicitFunctionDataOfComplemented
#check Matrix.trace_mul_cycle
#check Matrix.fromBlocks_smul
#check Matrix.fromBlocks_add
#check Matrix.IsHermitian.fromBlocks
#check Matrix.posSemidef_self_mul_conjTranspose
#check QuadraticAlgebra
#check GaussianInt
#check Matrix.mulVec_mulVec
```
