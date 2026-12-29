import Mathlib
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false

-- NLA.Statements.TR06
section

/-! TR-06: finite mean angular condition number of identifiable real tensor
rank decompositions. The original source and exact pre-implementation
specification are retained under `docs/lean/statements/TR-06/`. This is a
statement, not a proof of integrability. -/
set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory

namespace NLA.Statements.TR06

/-- Ordinary entry indices in a tensor product of finite real vector spaces. -/
abbrev Entry {d : ℕ} (dims : Fin d → ℕ) := ∀ j : Fin d, Fin (dims j)
abbrev Tensor {d : ℕ} (dims : Fin d → ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  EuclideanSpace 𝕜 (Entry dims)

/-- The actual outer product in ordinary entry coordinates. -/
def Outer {d : ℕ} {dims : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (factors : ∀ j : Fin d, Fin (dims j) → 𝕜) : Tensor dims 𝕜 :=
  WithLp.toLp 2 (fun ix : Entry dims => ∏ j : Fin d, factors j (ix j))

/-- Nonzero rank-one tensors, with no normalization or probabilistic law on
its factors. -/
def RankOne {d : ℕ} {dims : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Tensor dims 𝕜) : Prop :=
  a ≠ 0 ∧ ∃ factors : ∀ j : Fin d, Fin (dims j) → 𝕜, a = Outer factors

/-- An actual length-`r` decomposition into nonzero rank-one summands. -/
def Decomposition {d : ℕ} {dims : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {r : ℕ} (A : Tensor dims 𝕜) (summands : Fin r → Tensor dims 𝕜) : Prop :=
  (∀ i : Fin r, RankOne (summands i)) ∧ ∑ i : Fin r, summands i = A

/-- Rank is the smallest possible number of nonzero rank-one summands. -/
def ExactRank {d : ℕ} {dims : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℕ) (A : Tensor dims 𝕜) : Prop :=
  (∃ summands : Fin r → Tensor dims 𝕜, Decomposition A summands) ∧
    ∀ s : ℕ, s < r →
      ¬∃ summands : Fin s → Tensor dims 𝕜, Decomposition A summands

/-- Uniqueness of the unordered collection of actual summand tensors. -/
def UniqueSummands {d : ℕ} {dims : Fin d → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℕ) (A : Tensor dims 𝕜) : Prop :=
  ∀ f g : Fin r → Tensor dims 𝕜,
    Decomposition A f → Decomposition A g →
      ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r, f i = g (σ i)

/-- The original generic *complex* identifiability condition, expressed by
a proper algebraic exceptional locus on the complex rank-`r` variety. A
single polynomial nonvanishing at some rank-`r` tensor defines a principal
Zariski-open subset contained in the generic identifiable locus. -/
def GenericComplexIdentifiable {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ P : MvPolynomial (Entry dims) ℂ,
    (∃ A : Tensor dims ℂ, ExactRank r A ∧
      MvPolynomial.eval (fun ix => A ix) P ≠ 0) ∧
    ∀ A : Tensor dims ℂ, ExactRank r A →
      MvPolynomial.eval (fun ix => A ix) P ≠ 0 →
        UniqueSummands r A

/-- First variation of an outer product under arbitrary variations of its
factor vectors. This spans the tangent space to the nonzero rank-one cone. -/
def OuterVariation {d : ℕ} {dims : Fin d → ℕ}
    (factors variations : ∀ j : Fin d, Fin (dims j) → ℝ) :
    Tensor dims ℝ :=
  WithLp.toLp 2 (fun ix : Entry dims =>
    ∑ j : Fin d,
      ∏ k : Fin d,
        if k = j then variations k (ix k) else factors k (ix k))

/-- Intrinsic tangent directions at an actual rank-one summand. -/
def RankOneTangent {d : ℕ} {dims : Fin d → ℕ}
    (a v : Tensor dims ℝ) : Prop :=
  ∃ factors variations : ∀ j : Fin d, Fin (dims j) → ℝ,
    a = Outer factors ∧ v = OuterVariation factors variations

/-- The derivative of the addition map on the product of rank-one cones
is injective. Together with uniqueness, this describes the smooth
identifiable real rank-`r` locus. -/
def RegularDecomposition {d : ℕ} {dims : Fin d → ℕ} {r : ℕ}
    (f : Fin r → Tensor dims ℝ) : Prop :=
  ∀ v : Fin r → Tensor dims ℝ,
    (∀ i : Fin r, RankOneTangent (f i) (v i)) →
      (∑ i : Fin r, v i) = 0 → ∀ i : Fin r, v i = 0

/-- The concrete smooth identifiable locus `M_r` of real rank-`r`
tensors. A regular unique decomposition gives a local inverse branch of
the addition map, up to permutation of the summands. -/
def SmoothIdentifiable {d : ℕ} (dims : Fin d → ℕ) (r : ℕ)
    (A : Tensor dims ℝ) : Prop :=
  ExactRank r A ∧ UniqueSummands r A ∧
    ∃ f : Fin r → Tensor dims ℝ,
      Decomposition A f ∧ RegularDecomposition f

/-- The derivative of individual normalization `a ↦ a/‖a‖`, in ambient
Frobenius coordinates. It is applied to each summand before taking the
inverse-map operator norm. -/
noncomputable def NormalizeVariation {d : ℕ} {dims : Fin d → ℕ}
    (a v : Tensor dims ℝ) : Tensor dims ℝ :=
  (‖a‖⁻¹) • v - ((inner ℝ a v / ‖a‖ ^ 3)) • a

/-- Product Frobenius norm of the normalized first variations. -/
noncomputable def AngularProductVariation {d : ℕ} {dims : Fin d → ℕ} {r : ℕ}
    (f v : Fin r → Tensor dims ℝ) : EuclideanSpace ℝ (Fin r × Entry dims) :=
  WithLp.toLp 2 (fun ix : Fin r × Entry dims =>
    NormalizeVariation (f ix.1) (v ix.1) ix.2)

/-- The operator norm of `D(p^{×r} ∘ Ψ)` computed intrinsically: for every
tangent tuple `v`, the derivative of addition is `∑vᵢ`, and the derivative
of individual normalization is the numerator. On the regular locus the
addition derivative is injective, so these quotients are exactly the
inverse derivative's operator norm. The extended supremum handles any
singular exceptional points without falsely returning zero. -/
noncomputable def AngularCondition {d : ℕ} {dims : Fin d → ℕ} (r : ℕ)
    (A : Tensor dims ℝ) : ℝ≥0∞ :=
  sSup {z : ℝ≥0∞ | ∃ (f v : Fin r → Tensor dims ℝ),
    Decomposition A f ∧
    (∀ i : Fin r, RankOneTangent (f i) (v i)) ∧
    (∑ i : Fin r, v i) ≠ 0 ∧
    z = ENNReal.ofReal
      (‖AngularProductVariation f v‖ / ‖∑ i : Fin r, v i‖)}

/-- Dimension of the regular rank-`r` tensor manifold under generic
identifiability: each nonzero rank-one cone has dimension
`1 + ∑(nⱼ−1)`. -/
def ManifoldDimension {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) : ℕ :=
  r * (1 + ∑ j : Fin d, (dims j - 1))

/-- Euclidean Hausdorff measure of the correct intrinsic dimension,
restricted to the concrete smooth identifiable locus. On a smooth
embedded manifold this is its induced Frobenius Riemannian volume. -/
noncomputable def InducedVolume {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) :
    Measure (Tensor dims ℝ) :=
  (Measure.euclideanHausdorffMeasure (ManifoldDimension dims r)).restrict
    {A | SmoothIdentifiable dims r A}

noncomputable def GaussianWeight {d : ℕ} {dims : Fin d → ℕ}
    (A : Tensor dims ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(‖A‖ ^ 2) / 2))

/-- The actual normalizer of the volume-Gaussian law, not the law of
independent random rank-one summands. -/
noncomputable def Normalizer {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A : Tensor dims ℝ, GaussianWeight A ∂InducedVolume dims r

/-- Exact numerator of the angular expectation. -/
noncomputable def AngularIntegral {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A : Tensor dims ℝ,
    AngularCondition r A * GaussianWeight A ∂InducedVolume dims r

/-- Strict finite expectation under the normalized volume-Gaussian law. -/
def FiniteAngularMean {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) : Prop :=
  0 < Normalizer dims r ∧ Normalizer dims r < ⊤ ∧
    AngularIntegral dims r / Normalizer dims r < ⊤

/-- Every admissible generically complex-identifiable format and rank
`r≥3` has finite mean angular inverse-derivative condition number. -/
def Target : Prop :=
  ∀ (d : ℕ) (dims : Fin d → ℕ) (r : ℕ),
    3 ≤ d → (∀ j : Fin d, 2 ≤ dims j) → 3 ≤ r →
      GenericComplexIdentifiable dims r → FiniteAngularMean dims r


end NLA.Statements.TR06

end

-- NLA.TR06.Definitions
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof: Matthew J. Colbrook.
AI-assisted statement draft; no complete proof or verification is claimed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory Set

namespace NLA.TR06

abbrev TensorIndex (d : ℕ) (n : Fin d → ℕ) := (j : Fin d) → Fin (n j)
abbrev Tensor (𝕜 : Type*) (d : ℕ) (n : Fin d → ℕ) :=
  EuclideanSpace 𝕜 (TensorIndex d n)

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}

/-- The product is over tensor modes, and the ambient norm is Euclidean. -/
def pureTensor (u : (j : Fin d) → Fin (n j) → 𝕜) : Tensor 𝕜 d n :=
  WithLp.toLp 2 (fun q => ∏ j, u j (q j))

/-- Actual nonzero rank-one tensors, with factor rescaling already quotiented
out by equality of the tensor coordinates. -/
def RankOne (A : Tensor 𝕜 d n) : Prop :=
  A ≠ 0 ∧ ∃ u : (j : Fin d) → Fin (n j) → 𝕜, pureTensor u = A

def Decomposes {r : ℕ} (a : Fin r → Tensor 𝕜 d n) (A : Tensor 𝕜 d n) : Prop :=
  (∀ i, RankOne (a i)) ∧ ∑ i, a i = A

def ExactRank (r : ℕ) (A : Tensor 𝕜 d n) : Prop :=
  (∃ a : Fin r → Tensor 𝕜 d n, Decomposes a A) ∧
  ∀ m < r, ¬ ∃ a : Fin m → Tensor 𝕜 d n, Decomposes a A

/-- Uniqueness of actual tensor summands up to their order. -/
def Identifiable (r : ℕ) (A : Tensor 𝕜 d n) : Prop :=
  ∀ a b : Fin r → Tensor 𝕜 d n, Decomposes a A → Decomposes b A →
    ∃ σ : Equiv.Perm (Fin r), ∀ i, b i = a (σ i)

/-- A nonvacuous principal Zariski-open witness for generic COMPLEX
identifiability. Its equivalence to the source formulation remains an explicit
statement-review and proof obligation. No analytic consequence is a field. -/
def GenericComplexIdentifiable (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ p : MvPolynomial (TensorIndex d n) ℂ,
    (∃ A : Tensor ℂ d n, ExactRank r A ∧ MvPolynomial.eval (fun q => A q) p ≠ 0) ∧
    ∀ A : Tensor ℂ d n, ExactRank r A → MvPolynomial.eval (fun q => A q) p ≠ 0 →
      Identifiable r A

/-- Dimension expected from generically finite ordered addition. The assertion
that this is the geometric dimension is a proof obligation, not a definition. -/
def expectedDimension (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : ℕ :=
  r * (1 + ∑ j, (n j - 1))

def identifiableRealSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Set (Tensor ℝ d n) :=
  {A | ExactRank r A ∧ Identifiable r A}

/-- Flattening the summand and tensor indices gives the l2 product Frobenius
norm, not the supremum norm of an unadorned function space. -/
abbrev AngularOutput (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  EuclideanSpace ℝ (Fin r × TensorIndex d n)

def normalizedTuple {r : ℕ} (a : Fin r → Tensor ℝ d n) : AngularOutput d n r :=
  WithLp.toLp 2 (fun q => a q.1 q.2 / ‖a q.1‖)

/-- Order-free normalized distance. On identifiable exact-rank inputs the
infimum reduces to the finite minimum over permutations; that reduction must
be proved. Outside that domain this definition is not advertised as a metric. -/
def angularDistance (r : ℕ) (A B : Tensor ℝ d n) : ℝ≥0∞ :=
  ⨅ (a : Fin r → Tensor ℝ d n) (_ : Decomposes a A)
    (b : Fin r → Tensor ℝ d n) (_ : Decomposes b B),
    edist (normalizedTuple a) (normalizedTuple b)

/-- Extended pointwise slope within the actual identifiable real rank-r set.
Its equality to the original intrinsic derivative norm is REQUIRED separately;
this definition alone does not establish correspondence with TR-06. -/
def angularSlope (r : ℕ) (A : Tensor ℝ d n) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε),
    ⨆ (B : Tensor ℝ d n) (_ : B ∈ identifiableRealSet d n r)
      (_ : B ≠ A) (_ : dist A B < ε), angularDistance r A B / edist A B

def tensorVolume (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (μHE[expectedDimension d n r]).restrict (identifiableRealSet d n r)

def gaussianWeight (A : Tensor ℝ d n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖A‖ ^ 2 / 2))

def unnormalizedInput (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (tensorVolume d n r).withDensity gaussianWeight

def normalization (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  unnormalizedInput d n r Set.univ

def inputMeasure (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (normalization d n r)⁻¹ • unnormalizedInput d n r

/-- Chart version of the intrinsic operator norm: the input differential uses
its induced ambient Frobenius norm. Injectivity of dφ is a hypothesis of the
correspondence theorem, not hidden in this definition. -/
def derivativeRatio {k r : ℕ}
    (dφ : EuclideanSpace ℝ (Fin k) →L[ℝ] Tensor ℝ d n)
    (dg : EuclideanSpace ℝ (Fin k) →L[ℝ] AngularOutput d n r) : ℝ≥0∞ :=
  ⨆ v : EuclideanSpace ℝ (Fin k), ENNReal.ofReal (‖dg v‖ / ‖dφ v‖)

/-- The actual continuous linear operator on the input tangent subspace,
obtained by inverting the injective chart differential onto its range. -/
def inducedDerivative {k r : ℕ}
    (dφ : EuclideanSpace ℝ (Fin k) →L[ℝ] Tensor ℝ d n)
    (dg : EuclideanSpace ℝ (Fin k) →L[ℝ] AngularOutput d n r)
    (hinj : Function.Injective dφ) :
    LinearMap.range dφ.toLinearMap →L[ℝ] AngularOutput d n r :=
  dg.comp (LinearEquiv.ofInjective dφ.toLinearMap hinj).toContinuousLinearEquiv.symm.toContinuousLinearMap

end NLA.TR06

namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- A genuine local embedded smooth chart with a smooth ordered decomposition.
Existence of these charts almost everywhere must be proved from the algebraic
hypothesis. This structure is not a parameter of the main integrability theorem.
The chart target is open in the WHOLE identifiable set, excluding the hidden
extra-sheet problem for merely immersed images. -/
structure DecompositionChart (d : ℕ) (n : Fin d → ℕ) (r : ℕ) where
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (identifiableRealSet d n r)
  summands : EuclideanSpace ℝ (Fin (expectedDimension d n r)) → Fin r → Tensor ℝ d n
  decomposes : ∀ u ∈ chart.source, Decomposes (summands u) (chart u).val
  input_smooth : ContDiffOn ℝ 1 (fun u => (chart u).val) chart.source
  summands_smooth : ∀ i, ContDiffOn ℝ 1 (fun u => summands u i) chart.source
  output_smooth : ContDiffOn ℝ 1 (fun u => normalizedTuple (summands u)) chart.source
  input_injective_derivative : ∀ u ∈ chart.source,
    Function.Injective (fderiv ℝ (fun v => (chart v).val) u)

def regularSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Set (Tensor ℝ d n) :=
  {A | ∃ c : DecompositionChart d n r, ∃ u ∈ c.chart.source, (c.chart u).val = A}

/-- Euclidean induced-volume candidate on the chart-regular locus. Agreement
with chart Jacobian volume is an advertised mandatory proof obligation. -/
def regularVolume (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (μHE[expectedDimension d n r]).restrict (regularSet d n r)

def regularNormalization (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A, gaussianWeight A ∂(regularVolume d n r)

def regularInputMeasure (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (regularNormalization d n r)⁻¹ • (regularVolume d n r).withDensity gaussianWeight

end NLA.TR06

namespace NLA.TR06

/-- Source genericity: an algebraic exceptional set, given by an arbitrary
family of equations, proper RELATIVE to the complex exact-rank-r tensors.
The nonzero witness is part of properness, not an analytic hypothesis. -/
def SourceGenericComplexIdentifiable (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ P : Set (MvPolynomial (TensorIndex d n) ℂ),
    (∃ A : Tensor ℂ d n, ExactRank r A ∧
      ∃ p ∈ P, MvPolynomial.eval (fun q => A q) p ≠ 0) ∧
    ∀ A : Tensor ℂ d n, ExactRank r A →
      (∃ p ∈ P, MvPolynomial.eval (fun q => A q) p ≠ 0) → Identifiable r A

/-- The original smooth identifiable input manifold, presented by genuine
embedded smooth charts. No inverse decomposition is included in this notion. -/
structure SourceSmoothChart (d : ℕ) (n : Fin d → ℕ) (r : ℕ) where
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (identifiableRealSet d n r)
  input_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => (chart u).val) chart.source
  input_injective_derivative : ∀ u ∈ chart.source,
    Function.Injective (fderiv ℝ (fun v => (chart v).val) u)

def sourceSmoothSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Set (Tensor ℝ d n) :=
  {A | ∃ c : SourceSmoothChart d n r, ∃ u ∈ c.chart.source, (c.chart u).val = A}

/-- Smooth ordered decompositions over a smooth embedded input chart. A
separate required theorem identifies each branch with a genuine local inverse
of addition on an OPEN subset of the whole ordered rank-one product. -/
structure SmoothDecompositionChart (d : ℕ) (n : Fin d → ℕ) (r : ℕ)
    extends SourceSmoothChart d n r where
  summands : EuclideanSpace ℝ (Fin (expectedDimension d n r)) → Fin r → Tensor ℝ d n
  decomposes : ∀ u ∈ chart.source, Decomposes (summands u) (chart u).val
  summands_smooth : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => summands u i) chart.source
  output_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => normalizedTuple (summands u)) chart.source

def smoothRegularSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Set (Tensor ℝ d n) :=
  {A | ∃ c : SmoothDecompositionChart d n r, ∃ u ∈ c.chart.source, (c.chart u).val = A}

abbrev OrderedRankOne (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  {a : Fin r → Tensor ℝ d n // ∀ i, RankOne (a i)}

/-- Exact local inverse of the source addition map. Both source and target are
open in their actual subspace topologies; the source is not restricted in
advance to already-identifiable tuples. The neighborhood clause identifies the
inverse with the reviewed smooth summand branch near the chosen coordinate. -/
def IsLocalAdditionInverse {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) : Prop :=
  ∃ e : OpenPartialHomeomorph (OrderedRankOne d n r) (sourceSmoothSet d n r),
    (∀ a ∈ e.source, (e a).val = ∑ i, a.val i) ∧
    ∃ W : Set (EuclideanSpace ℝ (Fin (expectedDimension d n r))),
      IsOpen W ∧ u ∈ W ∧ W ⊆ c.chart.source ∧
      ∀ v ∈ W, ∃ a : OrderedRankOne d n r,
        a ∈ e.source ∧ a.val = c.summands v ∧ (e a).val = (c.chart v).val

/-- The original angular derivative norm, represented in all smooth local
charts with the actual induced tangent norm. The supremum avoids a global
ordering choice. At points with no smooth inverse chart it is zero; using that
convention requires the separate full-measure smooth-regular-locus theorem. -/
def sourceAngular (d : ℕ) (n : Fin d → ℕ) (r : ℕ) (A : Tensor ℝ d n) : ℝ≥0∞ :=
  ⨆ (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (_ : (c.chart u).val = A),
    ENNReal.ofReal ‖inducedDerivative
      (fderiv ℝ (fun v => (c.chart v).val) u)
      (fderiv ℝ (fun v => normalizedTuple (c.summands v)) u)
      (c.input_injective_derivative u hu)‖

def sourceVolume (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (μHE[expectedDimension d n r]).restrict (sourceSmoothSet d n r)

def sourceNormalization (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A, gaussianWeight A ∂(sourceVolume d n r)

def sourceInputMeasure (d : ℕ) (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor ℝ d n) :=
  (sourceNormalization d n r)⁻¹ • (sourceVolume d n r).withDensity gaussianWeight

end NLA.TR06

end
end

-- NLA.Proofs.TR06.ModelSemantics
section

/-! Exact algebraic semantics shared by the published intrinsic boundary and
retained chart model. Neither statement presentation is changed. -/
set_option autoImplicit false
namespace NLA.Proofs.TR06.Model
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem outer_eq_pureTensor (u : (j : Fin d) → Fin (n j) → 𝕜) :
    NLA.Statements.TR06.Outer u = NLA.TR06.pureTensor u := rfl

theorem rankOne_iff (A : NLA.TR06.Tensor 𝕜 d n) :
    NLA.Statements.TR06.RankOne A ↔ NLA.TR06.RankOne A := by
  constructor
  · rintro ⟨hne,u,hu⟩
    exact ⟨hne,u,hu.symm⟩
  · rintro ⟨hne,u,hu⟩
    exact ⟨hne,u,hu.symm⟩

theorem decomposes_iff (A : NLA.TR06.Tensor 𝕜 d n)
    (a : Fin r → NLA.TR06.Tensor 𝕜 d n) :
    NLA.Statements.TR06.Decomposition A a ↔ NLA.TR06.Decomposes a A := by
  unfold NLA.Statements.TR06.Decomposition NLA.TR06.Decomposes
  simp_rw [rankOne_iff]

theorem exactRank_iff (A : NLA.TR06.Tensor 𝕜 d n) :
    NLA.Statements.TR06.ExactRank r A ↔ NLA.TR06.ExactRank r A := by
  unfold NLA.Statements.TR06.ExactRank NLA.TR06.ExactRank
  simp_rw [decomposes_iff]

/-- The retained presentations use opposite permutation orientations. -/
theorem identifiable_iff (A : NLA.TR06.Tensor 𝕜 d n) :
    NLA.Statements.TR06.UniqueSummands r A ↔ NLA.TR06.Identifiable r A := by
  constructor
  · intro h a b ha hb
    obtain ⟨σ,hσ⟩ := h a b ((decomposes_iff A a).mpr ha) ((decomposes_iff A b).mpr hb)
    refine ⟨σ.symm,fun i => ?_⟩
    simpa only [σ.apply_symm_apply] using (hσ (σ.symm i)).symm
  · intro h a b ha hb
    obtain ⟨σ,hσ⟩ := h a b ((decomposes_iff A a).mp ha) ((decomposes_iff A b).mp hb)
    refine ⟨σ.symm,fun i => ?_⟩
    simpa only [σ.apply_symm_apply] using (hσ (σ.symm i)).symm

theorem generic_iff :
    NLA.Statements.TR06.GenericComplexIdentifiable n r ↔
      NLA.TR06.GenericComplexIdentifiable d n r := by
  unfold NLA.Statements.TR06.GenericComplexIdentifiable NLA.TR06.GenericComplexIdentifiable
  simp_rw [exactRank_iff,identifiable_iff]

theorem dimension_eq (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    NLA.Statements.TR06.ManifoldDimension n r = NLA.TR06.expectedDimension d n r := rfl

theorem gaussianWeight_eq (A : NLA.TR06.Tensor ℝ d n) :
    NLA.Statements.TR06.GaussianWeight A = NLA.TR06.gaussianWeight A := rfl

/-- Every intrinsic regular point is at least an actual identifiable tensor.
No open embedded-chart or full-measure assertion is inferred here. -/
theorem smoothIdentifiable_subset_sampling :
    {A : NLA.TR06.Tensor ℝ d n | NLA.Statements.TR06.SmoothIdentifiable n r A} ⊆
      NLA.TR06.identifiableRealSet d n r := by
  intro A hA
  exact ⟨(exactRank_iff A).mp hA.1,(identifiable_iff A).mp hA.2.1⟩

end NLA.Proofs.TR06.Model

end

-- NLA.Proofs.TR06.ModelOuterDerivative
section

/-! The actual derivative of the tensor outer product is the frozen variation. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators
variable {d : ℕ} {n : Fin d → ℕ}
abbrev FactorSpace (d : ℕ) (n : Fin d → ℕ) := (j : Fin d) → Fin (n j) → ℝ

/-- Ordinary factor-entry projection, without changing the tensor norm. -/
def factorEntry (q : NLA.TR06.TensorIndex d n) (j : Fin d) : FactorSpace d n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n j) => ℝ) (q j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun k : Fin d => Fin (n k) → ℝ) j)

def outerDerivative (u : FactorSpace d n) :
    FactorSpace d n →L[ℝ] NLA.TR06.Tensor ℝ d n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : NLA.TR06.TensorIndex d n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun q => ∑ j : Fin d,
      (∏ k ∈ Finset.univ.erase j, u k (q k)) • factorEntry q j))

theorem outerDerivative_apply (u v : FactorSpace d n) :
    outerDerivative u v = NLA.Statements.TR06.OuterVariation u v := by
  ext q
  simp only [outerDerivative,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply,sum_apply,
    smul_apply,factorEntry,ContinuousLinearMap.proj_apply,
    smul_eq_mul,NLA.Statements.TR06.OuterVariation]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k : Fin d => if k=j then v k (q k) else u k (q k)) (Finset.mem_univ j)]
  simp only [ite_true]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  simp [hkj]

theorem hasFDerivAt_pureTensor (u : FactorSpace d n) :
    HasFDerivAt NLA.TR06.pureTensor (outerDerivative u) u := by
  have hentry (q : NLA.TR06.TensorIndex d n) (j : Fin d) :
      HasFDerivAt (fun x : FactorSpace d n => x j (q j)) (factorEntry q j) u :=
    (factorEntry q j).hasFDerivAt
  have h : HasFDerivAt (fun x : FactorSpace d n =>
      fun q : NLA.TR06.TensorIndex d n => ∏ j : Fin d, x j (q j))
      (ContinuousLinearMap.pi (fun q => ∑ j : Fin d,
        (∏ k ∈ Finset.univ.erase j, u k (q k)) • factorEntry q j)) u := by
    apply hasFDerivAt_pi.mpr
    intro q
    exact HasFDerivAt.finsetProd (fun j _ => hentry q j)
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp u h

theorem fderiv_pureTensor_apply (u v : FactorSpace d n) :
    fderiv ℝ NLA.TR06.pureTensor u v = NLA.Statements.TR06.OuterVariation u v := by
  rw [(hasFDerivAt_pureTensor u).fderiv,outerDerivative_apply]

end NLA.Proofs.TR06.Model

end
end

-- NLA.TR06.RankOneCharts
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal Topology
open Filter Set

namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ}

/-- At a nonzero tensor pivot every factor's pivot coordinate is nonzero. -/
theorem pureTensor_factor_pivot_ne_zero
    (u : (j : Fin d) → Fin (n j) → ℝ) (q₀ : TensorIndex d n)
    (h : pureTensor u q₀ ≠ 0) (j : Fin d) : u j (q₀ j) ≠ 0 := by
  change (∏ k, u k (q₀ k)) ≠ 0 at h
  exact (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)

/-- A coordinate slice divided by a nonzero tensor pivot recovers the normalized
factor, independently of all factor-rescaling choices. -/
theorem pureTensor_slice_div_pivot
    (u : (j : Fin d) → Fin (n j) → ℝ) (q₀ : TensorIndex d n)
    (h : pureTensor u q₀ ≠ 0) (j : Fin d) (i : Fin (n j)) :
    pureTensor u (Function.update q₀ j i) / pureTensor u q₀ =
      u j i / u j (q₀ j) := by
  change (∏ k, u k ((Function.update q₀ j i) k)) / (∏ k, u k (q₀ k)) = _
  rw [← Finset.prod_div_distrib]
  calc
    ∏ k, u k ((Function.update q₀ j i) k) / u k (q₀ k) =
        ∏ k : Fin d, if k = j then u j i / u j (q₀ j) else 1 := by
      apply Finset.prod_congr rfl
      intro k hk
      by_cases hkj : k = j
      · subst k
        simp
      · simp [hkj,
          pureTensor_factor_pivot_ne_zero u q₀ h k]
    _ = u j i / u j (q₀ j) := by simp

/-- The canonical factor coordinates of a rank-one tensor on a nonzero pivot
chart. Their pivot entries equal one. -/
def pivotFactors (q₀ : TensorIndex d n) (A : Tensor ℝ d n)
    (j : Fin d) (i : Fin (n j)) : ℝ :=
  A (Function.update q₀ j i) / A q₀

theorem pivotFactors_pivot (q₀ : TensorIndex d n) (A : Tensor ℝ d n)
    (h : A q₀ ≠ 0) (j : Fin d) : pivotFactors q₀ A j (q₀ j) = 1 := by
  simp [pivotFactors, h]

/-- Exact Segre pivot reconstruction, with no floating-point or root choices.
The amplitude is the actual tensor pivot and each factor is normalized there. -/
theorem rankOne_pivot_reconstruction (q₀ : TensorIndex d n) (A : Tensor ℝ d n)
    (hA : RankOne A) (hp : A q₀ ≠ 0) :
    A = (A q₀) • pureTensor (pivotFactors q₀ A) := by
  obtain ⟨_, u, rfl⟩ := hA
  ext q
  change (∏ j, u j (q j)) =
    (∏ j, u j (q₀ j)) * ∏ j, pivotFactors q₀ (pureTensor u) j (q j)
  have hslice (j : Fin d) : pivotFactors q₀ (pureTensor u) j (q j) =
      u j (q j) / u j (q₀ j) :=
    pureTensor_slice_div_pivot u q₀ hp j (q j)
  simp_rw [hslice]
  rw [Finset.prod_div_distrib]
  exact (mul_div_cancel₀ (∏ j, u j (q j)) hp).symm

/-- Scalar multiplication can be absorbed into any chosen tensor mode. -/
theorem pureTensor_smul_factor
    (u : (j : Fin d) → Fin (n j) → ℝ) (j₀ : Fin d) (amplitude : ℝ) :
    pureTensor (Function.update u j₀ (fun i => amplitude * u j₀ i)) = amplitude • pureTensor u := by
  ext q
  change (∏ j, (Function.update u j₀ (fun i => amplitude * u j₀ i)) j (q j)) =
    amplitude * ∏ j, u j (q j)
  calc
    _ = ∏ j, (if j = j₀ then amplitude else 1) * u j (q j) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : j = j₀
      · subst j; simp
      · simp [h]
    _ = amplitude * ∏ j, u j (q j) := by rw [Finset.prod_mul_distrib]; simp

/-- Free normalized-factor coordinates exclude the pivot entry in each mode. -/
abbrev PivotIndex (q₀ : TensorIndex d n) :=
  (j : Fin d) × {i : Fin (n j) // i ≠ q₀ j}

abbrev PivotData (q₀ : TensorIndex d n) := ℝ × (PivotIndex q₀ → ℝ)

def expandedPivotFactors (q₀ : TensorIndex d n) (w : PivotIndex q₀ → ℝ)
    (j : Fin d) (i : Fin (n j)) : ℝ :=
  if h : i = q₀ j then 1 else w ⟨j, ⟨i, h⟩⟩

def tensorFromPivotData (q₀ : TensorIndex d n) (p : PivotData q₀) : Tensor ℝ d n :=
  p.1 • pureTensor (expandedPivotFactors q₀ p.2)

def tensorToPivotData (q₀ : TensorIndex d n) (A : Tensor ℝ d n) : PivotData q₀ :=
  (A q₀, fun t => pivotFactors q₀ A t.1 t.2.val)

theorem expandedPivotFactors_pivot (q₀ : TensorIndex d n) (w : PivotIndex q₀ → ℝ)
    (j : Fin d) : expandedPivotFactors q₀ w j (q₀ j) = 1 := by
  simp [expandedPivotFactors]

theorem pureTensor_expandedPivotFactors_pivot (q₀ : TensorIndex d n)
    (w : PivotIndex q₀ → ℝ) : pureTensor (expandedPivotFactors q₀ w) q₀ = 1 := by
  change (∏ j, expandedPivotFactors q₀ w j (q₀ j)) = 1
  simp [expandedPivotFactors_pivot]

theorem tensorFromPivotData_pivot (q₀ : TensorIndex d n) (p : PivotData q₀) :
    tensorFromPivotData q₀ p q₀ = p.1 := by
  change p.1 * pureTensor (expandedPivotFactors q₀ p.2) q₀ = p.1
  rw [pureTensor_expandedPivotFactors_pivot, mul_one]

theorem tensorFromPivotData_rankOne (q₀ : TensorIndex d n) (j₀ : Fin d)
    (p : PivotData q₀) (hp : p.1 ≠ 0) : RankOne (tensorFromPivotData q₀ p) := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have := congrArg (fun A : Tensor ℝ d n => A q₀) hzero
    exact hp (by simpa [tensorFromPivotData_pivot] using this)
  · exact ⟨Function.update (expandedPivotFactors q₀ p.2) j₀
      (fun i => p.1 * expandedPivotFactors q₀ p.2 j₀ i),
      pureTensor_smul_factor _ j₀ p.1⟩

theorem tensorToPivotData_from (q₀ : TensorIndex d n) (p : PivotData q₀)
    (hp : p.1 ≠ 0) : tensorToPivotData q₀ (tensorFromPivotData q₀ p) = p := by
  apply Prod.ext
  · exact tensorFromPivotData_pivot q₀ p
  · funext t
    change tensorFromPivotData q₀ p (Function.update q₀ t.1 t.2.val) /
      tensorFromPivotData q₀ p q₀ = p.2 t
    rw [tensorFromPivotData_pivot]
    change (p.1 * pureTensor (expandedPivotFactors q₀ p.2)
      (Function.update q₀ t.1 t.2.val)) / p.1 = p.2 t
    have hpure : pureTensor (expandedPivotFactors q₀ p.2) q₀ ≠ 0 := by
      rw [pureTensor_expandedPivotFactors_pivot]; exact one_ne_zero
    have hslice := pureTensor_slice_div_pivot (expandedPivotFactors q₀ p.2)
      q₀ hpure t.1 t.2.val
    simp only [pureTensor_expandedPivotFactors_pivot, div_one,
      expandedPivotFactors_pivot] at hslice
    rw [hslice]
    simp [expandedPivotFactors, t.2.property, hp]

theorem tensorFromPivotData_to (q₀ : TensorIndex d n) (A : Tensor ℝ d n)
    (hA : RankOne A) (hp : A q₀ ≠ 0) :
    tensorFromPivotData q₀ (tensorToPivotData q₀ A) = A := by
  have hf : expandedPivotFactors q₀ (tensorToPivotData q₀ A).2 = pivotFactors q₀ A := by
    funext j i
    by_cases hi : i = q₀ j
    · subst i
      simp [expandedPivotFactors, pivotFactors_pivot, hp]
    · simp [expandedPivotFactors, tensorToPivotData, hi]
  change (A q₀) • pureTensor (expandedPivotFactors q₀ (tensorToPivotData q₀ A).2) = A
  rw [hf]
  exact (rankOne_pivot_reconstruction q₀ A hA hp).symm

theorem continuous_tensorFromPivotData (q₀ : TensorIndex d n) :
    Continuous (tensorFromPivotData q₀) := by
  change Continuous (fun p : PivotData q₀ =>
    WithLp.toLp 2 (fun q : TensorIndex d n => p.1 * ∏ j, expandedPivotFactors q₀ p.2 j (q j)))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro q
  apply continuous_fst.mul
  refine continuous_finsetProd (f := fun j (x : PivotData q₀) => expandedPivotFactors q₀ x.2 j (q j)) Finset.univ ?_
  intro j hj
  unfold expandedPivotFactors
  split_ifs <;> fun_prop

theorem continuousOn_tensorToPivotData (q₀ : TensorIndex d n) :
    ContinuousOn (tensorToPivotData q₀) {A | A q₀ ≠ 0} := by
  apply (PiLp.continuous_apply 2 _ q₀).continuousOn.prodMk
  apply continuousOn_pi.2
  intro t
  exact (PiLp.continuous_apply 2 _ (Function.update q₀ t.1 t.2.val)).continuousOn.div
    (PiLp.continuous_apply 2 _ q₀).continuousOn (fun A hA => hA)

/-- An actual coordinate homeomorphism of the nonzero-pivot rank-one locus
with a nonzero amplitude and freely varying normalized factor coordinates. -/
def rankOnePivotHomeomorph (q₀ : TensorIndex d n) (j₀ : Fin d) :
    {A : Tensor ℝ d n // RankOne A ∧ A q₀ ≠ 0} ≃ₜ
      {p : PivotData q₀ // p.1 ≠ 0} where
  toFun A := ⟨tensorToPivotData q₀ A.val, A.property.2⟩
  invFun p := ⟨tensorFromPivotData q₀ p.val,
    tensorFromPivotData_rankOne q₀ j₀ p.val p.property,
    by rw [tensorFromPivotData_pivot]; exact p.property⟩
  left_inv A := by
    apply Subtype.ext
    exact tensorFromPivotData_to q₀ A.val A.property.1 A.property.2
  right_inv p := by
    apply Subtype.ext
    exact tensorToPivotData_from q₀ p.val p.property
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hcont : ContinuousOn (tensorToPivotData q₀)
        {A : Tensor ℝ d n | RankOne A ∧ A q₀ ≠ 0} :=
      (continuousOn_tensorToPivotData q₀).mono (fun A hA => hA.2)
    exact hcont.domRestrict
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_tensorFromPivotData q₀).comp continuous_subtype_val

theorem isOpen_rankOnePivotSet (q₀ : TensorIndex d n) :
    IsOpen {A : {A : Tensor ℝ d n // RankOne A} | A.val q₀ ≠ 0} := by
  exact isOpen_ne_fun ((PiLp.continuous_apply 2 _ q₀).comp continuous_subtype_val)
    continuous_const

theorem isOpen_nonzeroPivotData (q₀ : TensorIndex d n) :
    IsOpen {p : PivotData q₀ | p.1 ≠ 0} :=
  isOpen_ne_fun continuous_fst continuous_const

theorem card_pivotIndex (q₀ : TensorIndex d n) :
    Fintype.card (PivotIndex q₀) = ∑ j, (n j - 1) := by
  simp only [PivotIndex, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.card_subtype_compl]
  simp

theorem contDiff_tensorFromPivotData (q₀ : TensorIndex d n)
    (smoothness : WithTop ℕ∞) : ContDiff ℝ smoothness (tensorFromPivotData q₀) := by
  apply (contDiff_piLp 2).2
  intro q
  change ContDiff ℝ smoothness (fun p : PivotData q₀ =>
    p.1 * ∏ j, expandedPivotFactors q₀ p.2 j (q j))
  apply contDiff_fst.mul
  apply contDiff_prod
  intro j hj
  unfold expandedPivotFactors
  split_ifs <;> fun_prop

theorem contDiffOn_tensorToPivotData (q₀ : TensorIndex d n)
    (smoothness : WithTop ℕ∞) :
    ContDiffOn ℝ smoothness (tensorToPivotData q₀) {A | A q₀ ≠ 0} := by
  apply (contDiff_piLp_apply 2 (i := q₀)).contDiffOn.prodMk
  apply contDiffOn_pi.2
  intro t
  exact (contDiff_piLp_apply 2 (i := Function.update q₀ t.1 t.2.val)).contDiffOn.div
    (contDiff_piLp_apply 2 (i := q₀)).contDiffOn (fun A hA => hA)

theorem finrank_pivotData (q₀ : TensorIndex d n) :
    Module.finrank ℝ (PivotData q₀) = 1 + ∑ j, (n j - 1) := by
  change Module.finrank ℝ (ℝ × (PivotIndex q₀ → ℝ)) = _
  rw [Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, card_pivotIndex]

theorem finrank_orderedPivotData {r : ℕ} (q₀ : Fin r → TensorIndex d n) :
    Module.finrank ℝ ((i : Fin r) → PivotData (q₀ i)) = expectedDimension d n r := by
  rw [Module.finrank_pi_fintype]
  simp [expectedDimension]

abbrev OrderedPivotData {r : ℕ} (q₀ : Fin r → TensorIndex d n) :=
  (i : Fin r) → PivotData (q₀ i)

def orderedTensorToPivotData {r : ℕ} (q₀ : Fin r → TensorIndex d n)
    (a : Fin r → Tensor ℝ d n) : OrderedPivotData q₀ :=
  fun i => tensorToPivotData (q₀ i) (a i)

def orderedTensorFromPivotData {r : ℕ} (q₀ : Fin r → TensorIndex d n)
    (p : OrderedPivotData q₀) : Fin r → Tensor ℝ d n :=
  fun i => tensorFromPivotData (q₀ i) (p i)

def orderedRankOnePivotHomeomorph {r : ℕ} (q₀ : Fin r → TensorIndex d n)
    (j₀ : Fin d) :
    {a : OrderedRankOne d n r // ∀ i, a.val i (q₀ i) ≠ 0} ≃ₜ
      {p : OrderedPivotData q₀ // ∀ i, (p i).1 ≠ 0} where
  toFun a := ⟨orderedTensorToPivotData q₀ a.val.val, a.property⟩
  invFun p := ⟨⟨orderedTensorFromPivotData q₀ p.val,
      fun i => tensorFromPivotData_rankOne (q₀ i) j₀ (p.val i) (p.property i)⟩,
    by intro i; exact (tensorFromPivotData_pivot (q₀ i) (p.val i)).trans_ne (p.property i)⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact tensorFromPivotData_to (q₀ i) (a.val.val i) (a.val.property i) (a.property i)
  right_inv p := by
    apply Subtype.ext
    funext i
    exact tensorToPivotData_from (q₀ i) (p.val i) (p.property i)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hcoord : Continuous (fun a : {a : OrderedRankOne d n r // ∀ i, a.val i (q₀ i) ≠ 0} =>
        (⟨a.val.val i, a.val.property i, a.property i⟩ :
          {A : Tensor ℝ d n // RankOne A ∧ A (q₀ i) ≠ 0})) := by
      apply Continuous.subtype_mk
      exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact continuous_subtype_val.comp ((rankOnePivotHomeomorph (q₀ i) j₀).continuous.comp hcoord)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_tensorFromPivotData (q₀ i)).comp
      ((continuous_apply i).comp continuous_subtype_val)

theorem isOpen_orderedRankOnePivotSet {r : ℕ} (q₀ : Fin r → TensorIndex d n) :
    IsOpen {a : OrderedRankOne d n r | ∀ i, a.val i (q₀ i) ≠ 0} := by
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun ((PiLp.continuous_apply 2 _ (q₀ i)).comp
    ((continuous_apply i).comp continuous_subtype_val)) continuous_const

theorem isOpen_orderedNonzeroPivotData {r : ℕ} (q₀ : Fin r → TensorIndex d n) :
    IsOpen {p : OrderedPivotData q₀ | ∀ i, (p i).1 ≠ 0} := by
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun (continuous_fst.comp (continuous_apply i)) continuous_const

theorem contDiff_orderedTensorFromPivotData {r : ℕ}
    (q₀ : Fin r → TensorIndex d n) (smoothness : WithTop ℕ∞) :
    ContDiff ℝ smoothness (orderedTensorFromPivotData q₀) := by
  apply contDiff_pi.2
  intro i
  exact (contDiff_tensorFromPivotData (q₀ i) smoothness).comp
    (contDiff_pi.mp contDiff_id i)

theorem contDiffOn_orderedTensorToPivotData {r : ℕ}
    (q₀ : Fin r → TensorIndex d n) (smoothness : WithTop ℕ∞) :
    ContDiffOn ℝ smoothness (orderedTensorToPivotData q₀)
      {a | ∀ i, a i (q₀ i) ≠ 0} := by
  apply contDiffOn_pi.2
  intro i
  exact (contDiffOn_tensorToPivotData (q₀ i) smoothness).comp
    (contDiff_apply ℝ (fun _ : Fin r => Tensor ℝ d n) i).contDiffOn
    (fun a ha => ha i)

theorem isOpen_orderedTensorPivotSet {r : ℕ} (q₀ : Fin r → TensorIndex d n) :
    IsOpen {a : Fin r → Tensor ℝ d n | ∀ i, a i (q₀ i) ≠ 0} := by
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun ((PiLp.continuous_apply 2 _ (q₀ i)).comp
    (continuous_apply i)) continuous_const

def chartPivotMap {r : ℕ} (c : SmoothDecompositionChart d n r)
    (q₀ : Fin r → TensorIndex d n)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) : OrderedPivotData q₀ :=
  orderedTensorToPivotData q₀ (c.summands v)

def pivotSum {r : ℕ} (q₀ : Fin r → TensorIndex d n) (p : OrderedPivotData q₀) :
    Tensor ℝ d n := ∑ i, tensorFromPivotData (q₀ i) (p i)

theorem contDiff_pivotSum {r : ℕ} (q₀ : Fin r → TensorIndex d n)
    (smoothness : WithTop ℕ∞) : ContDiff ℝ smoothness (pivotSum q₀) := by
  apply ContDiff.sum
  intro i hi
  exact (contDiff_tensorFromPivotData (q₀ i) smoothness).comp
    (contDiff_pi.mp contDiff_id i)

theorem chart_summands_contDiffAt {r : ℕ} (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    ContDiffAt ℝ 1 c.summands u := by
  have hsum : ContDiffOn ℝ 1 c.summands c.chart.source :=
    contDiffOn_pi.2 (fun i => (c.summands_smooth i).of_le (by simp))
  exact hsum.contDiffAt (c.chart.open_source.mem_nhds hu)

theorem chartPivotMap_contDiffAt {r : ℕ} (c : SmoothDecompositionChart d n r)
    (q₀ : Fin r → TensorIndex d n)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (hp : ∀ i, c.summands u i (q₀ i) ≠ 0) :
    ContDiffAt ℝ 1 (chartPivotMap c q₀) u := by
  exact ((contDiffOn_orderedTensorToPivotData q₀ 1).contDiffAt
    ((isOpen_orderedTensorPivotSet q₀).mem_nhds hp)).comp u
    (chart_summands_contDiffAt c u hu)

theorem pivotSum_chartPivotMap_eventuallyEq {r : ℕ}
    (c : SmoothDecompositionChart d n r) (q₀ : Fin r → TensorIndex d n)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (hp : ∀ i, c.summands u i (q₀ i) ≠ 0) :
    (fun v => pivotSum q₀ (chartPivotMap c q₀ v)) =ᶠ[𝓝 u] fun v => (c.chart v).val := by
  have hnear : ∀ᶠ v in 𝓝 u, ∀ i, c.summands v i (q₀ i) ≠ 0 :=
    (chart_summands_contDiffAt c u hu).continuousAt.preimage_mem_nhds
      ((isOpen_orderedTensorPivotSet q₀).mem_nhds hp)
  filter_upwards [c.chart.open_source.mem_nhds hu, hnear] with v hv hpv
  change (∑ i, tensorFromPivotData (q₀ i) (tensorToPivotData (q₀ i) (c.summands v i))) = _
  calc
    _ = ∑ i, c.summands v i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact tensorFromPivotData_to (q₀ i) (c.summands v i) ((c.decomposes v hv).1 i) (hpv i)
    _ = (c.chart v).val := (c.decomposes v hv).2

theorem chartPivotMap_injective_derivative {r : ℕ}
    (c : SmoothDecompositionChart d n r) (q₀ : Fin r → TensorIndex d n)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (hp : ∀ i, c.summands u i (q₀ i) ≠ 0) :
    Function.Injective (fderiv ℝ (chartPivotMap c q₀) u) := by
  have hchain := fderiv_comp u
    ((contDiff_pivotSum q₀ 1).differentiable (by norm_num)).differentiableAt
    ((chartPivotMap_contDiffAt c q₀ u hu hp).differentiableAt (by norm_num))
  have heq := (pivotSum_chartPivotMap_eventuallyEq c q₀ u hu hp).fderiv_eq (𝕜 := ℝ)
  simp only [Function.comp_def] at hchain
  rw [hchain] at heq
  intro x y hxy
  apply c.input_injective_derivative u hu
  rw [← heq]
  exact congrArg (fderiv ℝ (pivotSum q₀) (chartPivotMap c q₀ u)) hxy

theorem chartPivotMap_exists_localHomeomorph {r : ℕ}
    (c : SmoothDecompositionChart d n r) (q₀ : Fin r → TensorIndex d n)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (hp : ∀ i, c.summands u i (q₀ i) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
        (OrderedPivotData q₀),
      u ∈ e.source ∧ (e : _ → _) = chartPivotMap c q₀ := by
  have hcont := chartPivotMap_contDiffAt c q₀ u hu hp
  have hinj := chartPivotMap_injective_derivative c q₀ u hu hp
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (expectedDimension d n r))) =
      Module.finrank ℝ (OrderedPivotData q₀) := by
    rw [finrank_euclideanSpace_fin, finrank_orderedPivotData]
  let L := ((fderiv ℝ (chartPivotMap c q₀) u).toLinearMap.linearEquivOfInjective
    hinj hdim).toContinuousLinearEquiv
  have hderiv : HasFDerivAt (chartPivotMap c q₀) (L : _ →L[ℝ] _) u :=
    hcont.differentiableAt (by norm_num) |>.hasFDerivAt
  exact ⟨hcont.toOpenPartialHomeomorph _ hderiv (by norm_num),
    hcont.mem_toOpenPartialHomeomorph_source hderiv (by norm_num), rfl⟩

theorem sourceSmoothSet_subset_identifiable {r : ℕ} :
    sourceSmoothSet d n r ⊆ identifiableRealSet d n r := by
  rintro A ⟨c, u, hu, rfl⟩
  exact (c.chart u).property

theorem sourceSmoothSet_relatively_open {r : ℕ} :
    IsOpen {A : identifiableRealSet d n r | A.val ∈ sourceSmoothSet d n r} := by
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨c, u, hu, heq⟩
  have heq' : c.chart u = A := Subtype.ext heq
  have htarget : A ∈ c.chart.target := heq' ▸ c.chart.map_source hu
  filter_upwards [c.chart.open_target.mem_nhds htarget] with B hB
  exact ⟨c, c.chart.symm B, c.chart.map_target hB,
    congrArg Subtype.val (c.chart.right_inv hB)⟩

theorem isOpenEmbedding_sourceSmoothInclusion {r : ℕ} :
    Topology.IsOpenEmbedding
      (Set.inclusion (sourceSmoothSet_subset_identifiable (d := d) (n := n) (r := r))) := by
  apply Topology.IsOpenEmbedding.inclusion
  exact sourceSmoothSet_relatively_open

theorem isOpenEmbedding_restrict_open_source
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (W : Set X) (hW : IsOpen W) (hsub : W ⊆ e.source) :
    Topology.IsOpenEmbedding (fun v : W => e v.val) := by
  exact e.isOpenEmbedding_restrict.comp
    (Topology.IsOpenEmbedding.inclusion hsub (hW.preimage continuous_subtype_val))

/-- Smooth summand coordinates are locally an open embedding into the entire
ordered rank-one product. The proof uses explicit Segre coordinates and the
inverse function theorem, rather than an unformalized invariance-of-domain claim. -/
theorem smooth_summands_local_open_embedding {r : ℕ}
    (c : SmoothDecompositionChart d n r) (j₀ : Fin d)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    ∃ W : Set (EuclideanSpace ℝ (Fin (expectedDimension d n r))),
      ∃ _hW : IsOpen W, ∃ _huW : u ∈ W, ∃ hsub : W ⊆ c.chart.source,
        Topology.IsOpenEmbedding (fun v : W =>
          (⟨c.summands v.val, (c.decomposes v.val (hsub v.property)).1⟩ :
            OrderedRankOne d n r)) := by
  have hnonzero (i : Fin r) : c.summands u i ≠ 0 := (c.decomposes u hu).1 i |>.1
  have hpiv (i : Fin r) : ∃ q : TensorIndex d n, c.summands u i q ≠ 0 := by
    by_contra h
    push Not at h
    apply hnonzero i
    ext q
    exact h q
  choose q₀ hp using hpiv
  obtain ⟨e, hue, he⟩ := chartPivotMap_exists_localHomeomorph c q₀ u hu hp
  let V : Set (OrderedPivotData q₀) := {p | ∀ i, (p i).1 ≠ 0}
  have hV : IsOpen V := isOpen_orderedNonzeroPivotData q₀
  let e₁ := e.restrOpen c.chart.source c.chart.open_source
  let e₂ := e₁.trans (OpenPartialHomeomorph.ofSet V hV)
  have he₁ (v) : e₁ v = chartPivotMap c q₀ v := by
    change e v = _
    exact congrFun he v
  have he₂ (v) : e₂ v = chartPivotMap c q₀ v := he₁ v
  have hu₂ : u ∈ e₂.source := by
    change u ∈ e.source ∩ c.chart.source ∧ e₁ u ∈ V
    exact ⟨⟨hue, hu⟩, by rw [he₁]; exact hp⟩
  have hsub : e₂.source ⊆ c.chart.source := fun v hv => hv.1.2
  have hmaps (v : e₂.source) : e₂ v.val ∈ V := by
    change e₁ v.val ∈ V
    exact v.property.2
  let F : e₂.source → V := fun v => ⟨e₂ v.val, hmaps v⟩
  have hF : Topology.IsOpenEmbedding F :=
    Topology.IsOpenEmbedding.of_comp F hV.isOpenEmbedding_subtypeVal
      e₂.isOpenEmbedding_restrict
  let H := orderedRankOnePivotHomeomorph q₀ j₀
  let decoder : V → OrderedRankOne d n r := fun p => (H.symm p).val
  have hdecoder : Topology.IsOpenEmbedding decoder :=
    (isOpen_orderedRankOnePivotSet q₀).isOpenEmbedding_subtypeVal.comp H.symm.isOpenEmbedding
  have hbranch : (fun v : e₂.source => decoder (F v)) =
      (fun v : e₂.source =>
        (⟨c.summands v.val, (c.decomposes v.val (hsub v.property)).1⟩ : OrderedRankOne d n r)) := by
    funext v
    apply Subtype.ext
    funext i
    change tensorFromPivotData (q₀ i) (e₂ v.val i) = c.summands v.val i
    rw [he₂]
    exact tensorFromPivotData_to (q₀ i) (c.summands v.val i)
      ((c.decomposes v.val (hsub v.property)).1 i)
      (by have hh := hmaps v; rw [he₂] at hh; exact hh i)
  refine ⟨e₂.source, e₂.open_source, hu₂, hsub, ?_⟩
  rw [← hbranch]
  exact hdecoder.comp hF

/-- Every smooth decomposition branch is the actual local inverse of tensor
addition on an open subset of the entire ordered rank-one product. -/
theorem smooth_chart_is_local_addition_inverse {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (hd : 3 ≤ d) (_hn : ∀ j, 2 ≤ n j) (_hr : 3 ≤ r)
    (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    IsLocalAdditionInverse c u := by
  let j₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨W, hW, huW, hsub, hb⟩ := smooth_summands_local_open_embedding c j₀ u hu
  let b : W → OrderedRankOne d n r := fun v =>
    ⟨c.summands v.val, (c.decomposes v.val (hsub v.property)).1⟩
  let f : W → sourceSmoothSet d n r := fun v =>
    ⟨(c.chart v.val).val, ⟨c.toSourceSmoothChart, v.val, hsub v.property, rfl⟩⟩
  have hf : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_comp f isOpenEmbedding_sourceSmoothInclusion
      (isOpenEmbedding_restrict_open_source c.chart W hW hsub)
  let : Nonempty W := ⟨⟨u, huW⟩⟩
  let eB := hb.toOpenPartialHomeomorph b
  let eF := hf.toOpenPartialHomeomorph f
  let e := eB.symm.trans eF
  refine ⟨e, ?_, W, hW, huW, hsub, ?_⟩
  · intro a ha
    change a ∈ eB.target ∧ eB.symm a ∈ eF.source at ha
    have hbwa : b (eB.symm a) = a := eB.right_inv ha.1
    change (f (eB.symm a)).val = ∑ i, a.val i
    calc
      (f (eB.symm a)).val = ∑ i, (b (eB.symm a)).val i :=
        (c.decomposes (eB.symm a).val (hsub (eB.symm a).property)).2.symm
      _ = ∑ i, a.val i := by rw [hbwa]
  · intro v hv
    let w : W := ⟨v, hv⟩
    have hwB : w ∈ eB.source := by simp [eB]
    have hwF : w ∈ eF.source := by simp [eF]
    have hleft : eB.symm (b w) = w := eB.left_inv hwB
    refine ⟨b w, ?_, rfl, ?_⟩
    · change b w ∈ eB.target ∧ eB.symm (b w) ∈ eF.source
      exact ⟨eB.map_source hwB, hleft ▸ hwF⟩
    · change (f (eB.symm (b w))).val = (c.chart v).val
      rw [hleft]

end NLA.TR06








end
end

-- NLA.Proofs.TR06.ModelTangent
section

/-! Intrinsic rank-one tangents are actual pivot-decoder derivatives. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators Topology
open Filter
variable {d : ℕ} {n : Fin d → ℕ}

/-- Absorb the actual pivot amplitude into one genuine tensor factor. -/
def pivotFactorMap (q : NLA.TR06.TensorIndex d n) (j₀ : Fin d)
    (p : NLA.TR06.PivotData q) : FactorSpace d n :=
  Function.update (NLA.TR06.expandedPivotFactors q p.2) j₀
    (fun k => p.1 * NLA.TR06.expandedPivotFactors q p.2 j₀ k)

theorem pureTensor_pivotFactorMap (q : NLA.TR06.TensorIndex d n) (j₀ : Fin d)
    (p : NLA.TR06.PivotData q) :
    NLA.TR06.pureTensor (pivotFactorMap q j₀ p) = NLA.TR06.tensorFromPivotData q p :=
  NLA.TR06.pureTensor_smul_factor _ j₀ p.1

theorem contDiff_pivotFactorMap (q : NLA.TR06.TensorIndex d n) (j₀ : Fin d) :
    ContDiff ℝ 1 (pivotFactorMap q j₀) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro k
  by_cases hj : j=j₀
  · subst j
    simp only [pivotFactorMap,Function.update_self]
    unfold NLA.TR06.expandedPivotFactors
    split_ifs <;> fun_prop
  · simp only [pivotFactorMap,Function.update_of_ne hj]
    unfold NLA.TR06.expandedPivotFactors
    split_ifs <;> fun_prop

theorem rankOneTangent_decoder (q : NLA.TR06.TensorIndex d n) (j₀ : Fin d)
    (p w : NLA.TR06.PivotData q) :
    NLA.Statements.TR06.RankOneTangent (NLA.TR06.tensorFromPivotData q p)
      (fderiv ℝ (NLA.TR06.tensorFromPivotData q) p w) := by
  have hmap := (contDiff_pivotFactorMap q j₀).differentiable one_ne_zero
  have h := (hasFDerivAt_pureTensor (pivotFactorMap q j₀ p)).comp p (hmap p).hasFDerivAt
  have heq : NLA.TR06.pureTensor ∘ pivotFactorMap q j₀ = NLA.TR06.tensorFromPivotData q :=
    funext (pureTensor_pivotFactorMap q j₀)
  rw [heq] at h
  refine ⟨pivotFactorMap q j₀ p,fderiv ℝ (pivotFactorMap q j₀) p w,
    (pureTensor_pivotFactorMap q j₀ p).symm,?_⟩
  rw [h.fderiv]
  exact outerDerivative_apply _ _

/-- Every intrinsic variation comes from differentiating the actual pivot
coordinates. No tangent-range or smoothness oracle is an assumption. -/
theorem rankOneTangent_has_pivot_preimage
    (q : NLA.TR06.TensorIndex d n) (A v : NLA.TR06.Tensor ℝ d n)
    (hq : A q ≠ 0) (hv : NLA.Statements.TR06.RankOneTangent A v) :
    ∃ w : NLA.TR06.PivotData q,
      fderiv ℝ (NLA.TR06.tensorFromPivotData q) (NLA.TR06.tensorToPivotData q A) w = v := by
  obtain ⟨a,b,ha,hv⟩ := hv
  let line := fun t : ℝ => a+t • b
  let γ := fun t : ℝ => NLA.TR06.pureTensor (line t)
  have hline : HasDerivAt line b 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hγ : HasDerivAt γ v 0 := by
    have hbase : HasFDerivAt NLA.TR06.pureTensor (outerDerivative a) (line 0) := by
      simpa only [line,zero_smul,add_zero] using hasFDerivAt_pureTensor a
    have h := hbase.comp_hasDerivAt 0 hline
    convert! h using 1
    simp only [outerDerivative_apply,← hv]
  have hγ0 : γ 0 = A := by simp [γ,line,ha,NLA.Statements.TR06.Outer,NLA.TR06.pureTensor]
  have hp : ∀ᶠ t : ℝ in 𝓝 0, γ t q ≠ 0 :=
    ((PiLp.continuous_apply 2 _ q).continuousAt.comp hγ.continuousAt).eventually_ne
      (by change γ 0 q ≠ 0; rwa [hγ0])
  have hopen : IsOpen {B : NLA.TR06.Tensor ℝ d n | B q ≠ 0} :=
    isOpen_ne_fun (PiLp.continuous_apply 2 _ q) continuous_const
  have he : DifferentiableAt ℝ (NLA.TR06.tensorToPivotData q) (γ 0) :=
    ((NLA.TR06.contDiffOn_tensorToPivotData q 1).contDiffAt
      (hopen.mem_nhds (by rwa [hγ0]))).differentiableAt one_ne_zero
  have hη := he.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hd := ((NLA.TR06.contDiff_tensorFromPivotData q 1).differentiable one_ne_zero
    (NLA.TR06.tensorToPivotData q (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hη
  have hlocal : (fun t => NLA.TR06.tensorFromPivotData q
      (NLA.TR06.tensorToPivotData q (γ t))) =ᶠ[𝓝 0] γ := by
    filter_upwards [hp] with t ht
    apply NLA.TR06.tensorFromPivotData_to q (γ t)
    · refine ⟨?_,line t,rfl⟩
      intro hz
      apply ht
      simp [hz]
    · exact ht
  have hactual := hd.congr_of_eventuallyEq hlocal.symm
  refine ⟨fderiv ℝ (NLA.TR06.tensorToPivotData q) A v,?_⟩
  simpa only [hγ0] using (hγ.unique hactual).symm

theorem rankOneTangent_iff_pivotRange
    (q : NLA.TR06.TensorIndex d n) (j₀ : Fin d) (A v : NLA.TR06.Tensor ℝ d n)
    (hA : NLA.TR06.RankOne A) (hq : A q ≠ 0) :
    NLA.Statements.TR06.RankOneTangent A v ↔
      ∃ w : NLA.TR06.PivotData q,
        fderiv ℝ (NLA.TR06.tensorFromPivotData q) (NLA.TR06.tensorToPivotData q A) w = v := by
  constructor
  · exact rankOneTangent_has_pivot_preimage q A v hq
  · rintro ⟨w,rfl⟩
    have h := rankOneTangent_decoder q j₀ (NLA.TR06.tensorToPivotData q A) w
    rwa [NLA.TR06.tensorFromPivotData_to q A hA hq] at h

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.ModelRegularity
section

/-! Actual pivot derivative regularity agrees with the frozen intrinsic
addition-derivative regularity. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators Topology
open Filter
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem decoder_derivative_injective (q : NLA.TR06.TensorIndex d n)
    (p : NLA.TR06.PivotData q) (hp : p.1 ≠ 0) :
    Function.Injective (fderiv ℝ (NLA.TR06.tensorFromPivotData q) p) := by
  have hd := (NLA.TR06.contDiff_tensorFromPivotData q 1).differentiable one_ne_zero p
  have hq : NLA.TR06.tensorFromPivotData q p q ≠ 0 := by
    rwa [NLA.TR06.tensorFromPivotData_pivot]
  have hopen : IsOpen {A : NLA.TR06.Tensor ℝ d n | A q ≠ 0} :=
    isOpen_ne_fun (PiLp.continuous_apply 2 _ q) continuous_const
  have he := ((NLA.TR06.contDiffOn_tensorToPivotData q 1).contDiffAt
    (hopen.mem_nhds hq)).differentiableAt one_ne_zero
  have hlocal : (NLA.TR06.tensorToPivotData q ∘ NLA.TR06.tensorFromPivotData q) =ᶠ[𝓝 p] id := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with z hz
    exact NLA.TR06.tensorToPivotData_from q z hz
  have hcomp := he.hasFDerivAt.comp p hd.hasFDerivAt
  have hidentity := (hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq hlocal
  have hleft := hcomp.unique hidentity
  intro x y hxy
  have h := congrArg (fderiv ℝ (NLA.TR06.tensorToPivotData q)
    (NLA.TR06.tensorFromPivotData q p)) hxy
  change ((fderiv ℝ (NLA.TR06.tensorToPivotData q) (NLA.TR06.tensorFromPivotData q p)).comp
    (fderiv ℝ (NLA.TR06.tensorFromPivotData q) p)) x =
    ((fderiv ℝ (NLA.TR06.tensorToPivotData q) (NLA.TR06.tensorFromPivotData q p)).comp
      (fderiv ℝ (NLA.TR06.tensorFromPivotData q) p)) y at h
  rw [hleft] at h
  exact h

theorem fderiv_pivotSum_apply (q : Fin r → NLA.TR06.TensorIndex d n)
    (p w : NLA.TR06.OrderedPivotData q) :
    fderiv ℝ (NLA.TR06.pivotSum q) p w =
      ∑ i, fderiv ℝ (NLA.TR06.tensorFromPivotData (q i)) (p i) (w i) := by
  have h : HasFDerivAt (NLA.TR06.pivotSum q)
      (∑ i, (fderiv ℝ (NLA.TR06.tensorFromPivotData (q i)) (p i)).comp
        (ContinuousLinearMap.proj i)) p := by
    unfold NLA.TR06.pivotSum
    apply HasFDerivAt.fun_sum
    intro i _
    exact ((NLA.TR06.contDiff_tensorFromPivotData (q i) 1).differentiable
      one_ne_zero (p i)).hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) i p)
  rw [h.fderiv]
  simp only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

/-- A concrete full ordered pivot family supplies every intrinsic tangent
variation, and the actual decoder differentials are injective. -/
theorem regularDecomposition_decoder_iff (q : Fin r → NLA.TR06.TensorIndex d n)
    (j₀ : Fin d) (p : NLA.TR06.OrderedPivotData q) (hp : ∀ i, (p i).1 ≠ 0) :
    NLA.Statements.TR06.RegularDecomposition (NLA.TR06.orderedTensorFromPivotData q p) ↔
      Function.Injective (fderiv ℝ (NLA.TR06.pivotSum q) p) := by
  classical
  constructor
  · intro h x y hxy
    have hz : fderiv ℝ (NLA.TR06.pivotSum q) p (x-y) = 0 := by
      rw [map_sub,hxy,sub_self]
    have hzero := h (fun i => fderiv ℝ (NLA.TR06.tensorFromPivotData (q i)) (p i) ((x-y) i))
      (fun i => rankOneTangent_decoder (q i) j₀ (p i) ((x-y) i)) (by
        rw [← fderiv_pivotSum_apply]
        exact hz)
    apply sub_eq_zero.mp
    funext i
    apply decoder_derivative_injective (q i) (p i) (hp i)
    simpa only [map_zero,Pi.zero_apply] using hzero i
  · intro hinj v hv hsum
    have hw : ∀ i, ∃ w : NLA.TR06.PivotData (q i),
        fderiv ℝ (NLA.TR06.tensorFromPivotData (q i)) (p i) w = v i := by
      intro i
      obtain ⟨w,hw⟩ := rankOneTangent_has_pivot_preimage (q i)
        (NLA.TR06.tensorFromPivotData (q i) (p i)) (v i)
        (by rw [NLA.TR06.tensorFromPivotData_pivot]; exact hp i) (hv i)
      rw [NLA.TR06.tensorToPivotData_from (q i) (p i) (hp i)] at hw
      exact ⟨w,hw⟩
    choose w hw using hw
    have hz : fderiv ℝ (NLA.TR06.pivotSum q) p w = 0 := by
      rw [fderiv_pivotSum_apply]
      simp_rw [hw]
      exact hsum
    have hwzero : w=0 := hinj (by simpa only [map_zero] using hz)
    intro i
    rw [← hw i,hwzero]
    simp

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.ModelNormalization
section

/-! The literal individual-normalization derivative in the intrinsic boundary. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Individual normalization, as a vector-valued map. -/
def normalize (x : E) : E := ‖x‖⁻¹ • x

/-- Its actual derivative, expressed using the continuous inner-product map. -/
def normalizationDerivative (a : E) : E →L[ℝ] E :=
  ‖a‖⁻¹ • ContinuousLinearMap.id ℝ E -
    ((‖a‖^3)⁻¹ • innerSL ℝ a).smulRight a

theorem hasFDerivAt_norm_actual (a : E) (ha : a ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (‖a‖⁻¹ • innerSL ℝ a) a := by
  have h := (hasStrictFDerivAt_norm_sq a).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  have hf : (fun x : E => Real.sqrt (‖x‖^2)) = (fun x : E => ‖x‖) :=
    funext (fun x => Real.sqrt_sq (norm_nonneg x))
  rw [hf] at h
  have hc : (1 / (2 * ‖a‖)) * 2 = ‖a‖⁻¹ := by field_simp
  have he : (1 / (2 * ‖a‖)) • (2 • innerSL ℝ a) = ‖a‖⁻¹ • innerSL ℝ a := by
    ext v
    simp
    field_simp
  simpa only [Real.sqrt_sq (norm_nonneg a),he] using h

theorem hasFDerivAt_normalize (a : E) (ha : a ≠ 0) :
    HasFDerivAt normalize (normalizationDerivative a) a := by
  have h := ((hasDerivAt_inv (norm_ne_zero_iff.mpr ha)).comp_hasFDerivAt a (hasFDerivAt_norm_actual a ha)).smul
    (hasFDerivAt_id a)
  convert! h using 1
  ext v
  simp [normalizationDerivative,ContinuousLinearMap.smulRight_apply,smul_smul]
  module

variable {d : ℕ} {n : Fin d → ℕ}

theorem normalizationDerivative_eq_variation (a v : NLA.TR06.Tensor ℝ d n) :
    normalizationDerivative a v = NLA.Statements.TR06.NormalizeVariation a v := by
  simp [normalizationDerivative,NLA.Statements.TR06.NormalizeVariation,
    ContinuousLinearMap.smulRight_apply,div_eq_mul_inv,mul_comm]

theorem fderiv_normalize_apply (a v : NLA.TR06.Tensor ℝ d n) (ha : a ≠ 0) :
    fderiv ℝ normalize a v = NLA.Statements.TR06.NormalizeVariation a v := by
  rw [(hasFDerivAt_normalize a ha).fderiv,normalizationDerivative_eq_variation]

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.ModelTupleNormalization
section

/-! Exact derivative of the actual individually normalized tuple. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- No maximum norm is substituted for the actual l2 output norm. -/
def tupleNormalizationDerivative (a : Fin r → NLA.TR06.Tensor ℝ d n) :
    (Fin r → NLA.TR06.Tensor ℝ d n) →L[ℝ] NLA.TR06.AngularOutput d n r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r × NLA.TR06.TensorIndex d n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun q => (PiLp.proj 2 (fun _ : NLA.TR06.TensorIndex d n => ℝ) q.2).comp
      ((normalizationDerivative (a q.1)).comp (ContinuousLinearMap.proj q.1))))

theorem tupleNormalizationDerivative_apply
    (a v : Fin r → NLA.TR06.Tensor ℝ d n) :
    tupleNormalizationDerivative a v = NLA.Statements.TR06.AngularProductVariation a v := by
  ext q
  exact normalizationDerivative_eq_variation (a q.1) (v q.1) |>
    congrArg (fun x : NLA.TR06.Tensor ℝ d n => x q.2)

theorem hasFDerivAt_normalizedTuple (a : Fin r → NLA.TR06.Tensor ℝ d n)
    (ha : ∀ i, a i ≠ 0) :
    HasFDerivAt NLA.TR06.normalizedTuple (tupleNormalizationDerivative a) a := by
  let g := fun b : Fin r → NLA.TR06.Tensor ℝ d n =>
    fun q : Fin r × NLA.TR06.TensorIndex d n => normalize (b q.1) q.2
  have hg : HasFDerivAt g (ContinuousLinearMap.pi (fun q =>
      (PiLp.proj 2 (fun _ : NLA.TR06.TensorIndex d n => ℝ) q.2).comp
        ((normalizationDerivative (a q.1)).comp (ContinuousLinearMap.proj q.1)))) a := by
    apply hasFDerivAt_pi.mpr
    intro q
    have hp := hasFDerivAt_apply (𝕜 := ℝ) q.1 a
    have hn := (hasFDerivAt_normalize (a q.1) (ha q.1)).comp a hp
    exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (normalize (a q.1)) q.2).comp a hn
  have h := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (g a)).comp a hg
  convert! h using 1
  funext b
  ext q
  simp [NLA.TR06.normalizedTuple,g,normalize,div_eq_mul_inv,mul_comm]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The chain rule for arbitrary actual differentiable summand branches. -/
theorem fderiv_normalizedTuple_apply
    (a : H → Fin r → NLA.TR06.Tensor ℝ d n) (x w : H)
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x) (hne : ∀ i, a x i ≠ 0) :
    fderiv ℝ (fun y => NLA.TR06.normalizedTuple (a y)) x w =
      NLA.Statements.TR06.AngularProductVariation (a x)
        (fun i => fderiv ℝ (fun y => a y i) x w) := by
  have ha' : DifferentiableAt ℝ a x := differentiableAt_pi.mpr ha
  change (fderiv ℝ (NLA.TR06.normalizedTuple ∘ a) x) w = _
  rw [((hasFDerivAt_normalizedTuple (a x) hne).comp x ha'.hasFDerivAt).fderiv]
  change tupleNormalizationDerivative (a x) (fderiv ℝ a x w) = _
  rw [tupleNormalizationDerivative_apply]
  congr 1
  funext i
  exact congrArg (fun L : H →L[ℝ] NLA.TR06.Tensor ℝ d n => L w)
    (fderiv_apply ha' i).symm

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.ModelChartDerivative
section

/-! Every genuine smooth decomposition chart has exactly the intrinsic
rank-one tangent tuples as its summand derivative range. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators Topology
open Filter
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem chart_decoder_eventuallyEq (c : NLA.TR06.SmoothDecompositionChart d n r)
    (q : Fin r → NLA.TR06.TensorIndex d n)
    (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (hp : ∀ i, c.summands u i (q i) ≠ 0) :
    (fun y => NLA.TR06.orderedTensorFromPivotData q (NLA.TR06.chartPivotMap c q y))
      =ᶠ[𝓝 u] c.summands := by
  have hnear : ∀ᶠ y in 𝓝 u, ∀ i, c.summands y i (q i) ≠ 0 :=
    (NLA.TR06.chart_summands_contDiffAt c u hu).continuousAt.preimage_mem_nhds
      ((NLA.TR06.isOpen_orderedTensorPivotSet q).mem_nhds hp)
  filter_upwards [c.chart.open_source.mem_nhds hu,hnear] with y hy hpy
  funext i
  exact NLA.TR06.tensorFromPivotData_to (q i) (c.summands y i)
    ((c.decomposes y hy).1 i) (hpy i)

theorem chart_summand_derivative_decoder (c : NLA.TR06.SmoothDecompositionChart d n r)
    (q : Fin r → NLA.TR06.TensorIndex d n)
    (u w : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (hp : ∀ i, c.summands u i (q i) ≠ 0) (i : Fin r) :
    fderiv ℝ (fun y => c.summands y i) u w =
      fderiv ℝ (NLA.TR06.tensorFromPivotData (q i))
        (NLA.TR06.chartPivotMap c q u i)
        ((fderiv ℝ (NLA.TR06.chartPivotMap c q) u w) i) := by
  have hmap := (NLA.TR06.chartPivotMap_contDiffAt c q u hu hp).differentiableAt one_ne_zero
  have hentry := (hasFDerivAt_apply (𝕜 := ℝ) i (NLA.TR06.chartPivotMap c q u)).comp u
    hmap.hasFDerivAt
  have hcomp := ((NLA.TR06.contDiff_tensorFromPivotData (q i) 1).differentiable
    one_ne_zero (NLA.TR06.chartPivotMap c q u i)).hasFDerivAt.comp u hentry
  have hlocal : (fun y => NLA.TR06.tensorFromPivotData (q i)
      (NLA.TR06.chartPivotMap c q y i)) =ᶠ[𝓝 u] fun y => c.summands y i :=
    (chart_decoder_eventuallyEq c q u hu hp).mono
      (fun y hy => congrArg (fun a => a i) hy)
  have heq := hlocal.fderiv_eq (𝕜 := ℝ)
  rw [← heq]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)) →L[ℝ]
    NLA.TR06.Tensor ℝ d n => L w) hcomp.fderiv

theorem chart_tangent_range (c : NLA.TR06.SmoothDecompositionChart d n r)
    (j₀ : Fin d) (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (v : Fin r → NLA.TR06.Tensor ℝ d n) :
    (∀ i, NLA.Statements.TR06.RankOneTangent (c.summands u i) (v i)) ↔
      ∃ w : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)),
        ∀ i, fderiv ℝ (fun y => c.summands y i) u w = v i := by
  classical
  have hq : ∀ i, ∃ q : NLA.TR06.TensorIndex d n, c.summands u i q ≠ 0 := by
    intro i
    by_contra! h
    exact ((c.decomposes u hu).1 i).1 (by ext q; exact h q)
  choose q hq using hq
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r))) =
      Module.finrank ℝ (NLA.TR06.OrderedPivotData q) := by
    rw [finrank_euclideanSpace_fin,NLA.TR06.finrank_orderedPivotData]
  let L := (fderiv ℝ (NLA.TR06.chartPivotMap c q) u).toLinearMap.linearEquivOfInjective
    (NLA.TR06.chartPivotMap_injective_derivative c q u hu hq) hdim
  constructor
  · intro hv
    choose ξ hξ using fun i => rankOneTangent_has_pivot_preimage (q i)
      (c.summands u i) (v i) (hq i) (hv i)
    obtain ⟨w,hw⟩ := L.surjective ξ
    refine ⟨w,fun i => ?_⟩
    rw [chart_summand_derivative_decoder c q u w hu hq i]
    change fderiv ℝ (NLA.TR06.tensorFromPivotData (q i))
      (NLA.TR06.tensorToPivotData (q i) (c.summands u i)) ((L w) i) = v i
    rw [hw]
    exact hξ i
  · rintro ⟨w,hw⟩ i
    rw [← hw i,chart_summand_derivative_decoder c q u w hu hq i]
    have ht := rankOneTangent_decoder (q i) j₀
      (NLA.TR06.chartPivotMap c q u i) ((fderiv ℝ (NLA.TR06.chartPivotMap c q) u w) i)
    have heq : NLA.TR06.tensorFromPivotData (q i) (NLA.TR06.chartPivotMap c q u i) =
        c.summands u i := congrFun (chart_decoder_eventuallyEq c q u hu hq).self_of_nhds i
    rwa [heq] at ht

theorem chart_input_derivative_sum (c : NLA.TR06.SmoothDecompositionChart d n r)
    (u w : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) :
    fderiv ℝ (fun y => (c.chart y).val) u w =
      ∑ i, fderiv ℝ (fun y => c.summands y i) u w := by
  have hsum : HasFDerivAt (fun y => ∑ i, c.summands y i)
      (∑ i, fderiv ℝ (fun y => c.summands y i) u) u := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (((c.summands_smooth i).of_le (by simp)).contDiffAt
      (c.chart.open_source.mem_nhds hu)).differentiableAt one_ne_zero |>.hasFDerivAt
  have heq : (fun y => ∑ i, c.summands y i) =ᶠ[𝓝 u] fun y => (c.chart y).val := by
    filter_upwards [c.chart.open_source.mem_nhds hu] with y hy
    exact (c.decomposes y hy).2
  rw [← heq.fderiv_eq,hsum.fderiv]
  simp only [sum_apply]

theorem chart_regularDecomposition (c : NLA.TR06.SmoothDecompositionChart d n r)
    (j₀ : Fin d) (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) :
    NLA.Statements.TR06.RegularDecomposition (c.summands u) := by
  intro v hv hsum
  obtain ⟨w,hw⟩ := (chart_tangent_range c j₀ u hu v).mp hv
  have hz : fderiv ℝ (fun y => (c.chart y).val) u w = 0 := by
    rw [chart_input_derivative_sum c u w hu]
    simpa only [hw] using hsum
  have hwzero : w=0 := c.input_injective_derivative u hu (by simpa only [map_zero] using hz)
  intro i
  rw [← hw i,hwzero,map_zero]

theorem smoothRegular_subset_intrinsic (j₀ : Fin d) :
    NLA.TR06.smoothRegularSet d n r ⊆
      {A | NLA.Statements.TR06.SmoothIdentifiable n r A} := by
  rintro A ⟨c,u,hu,rfl⟩
  refine ⟨(exactRank_iff _).mpr (c.chart u).property.1,
    (identifiable_iff _).mpr (c.chart u).property.2,c.summands u,
    (decomposes_iff _ _).mpr (c.decomposes u hu),chart_regularDecomposition c j₀ u hu⟩

theorem chart_output_derivative (c : NLA.TR06.SmoothDecompositionChart d n r)
    (u w : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) :
    fderiv ℝ (fun y => NLA.TR06.normalizedTuple (c.summands y)) u w =
      NLA.Statements.TR06.AngularProductVariation (c.summands u)
        (fun i => fderiv ℝ (fun y => c.summands y i) u w) := by
  apply fderiv_normalizedTuple_apply
  · intro i
    exact (((c.summands_smooth i).of_le (by simp)).contDiffAt
      (c.chart.open_source.mem_nhds hu)).differentiableAt one_ne_zero
  · exact fun i => ((c.decomposes u hu).1 i).1

end NLA.Proofs.TR06.Model

end
end

