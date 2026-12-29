import TR05.Upstream.Charts
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048

-- NLA.Proofs.TR06.ControlledProjectionAtlas
section
/-
The countable atlas construction is adapted from the retained
NLA/TR06/ProjectionAtlas.lean (copyright 2026 George Stepaniants,
Apache-2.0). This Codex formalization strengthens its range witness to retain
an actual local Lipschitz projection-inverse chart. The retained original is
unchanged. Real setwise injectivity alone is not used as a complex
quasi-finiteness criterion.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Metric Module Filter

namespace NLA.Proofs.TR06
open NLA.TR06.Area NLA.TR06.Area.Proposed

/-- An actual open projection-inverse chart with a Lipschitz bound. Keeping
this witness permits a derivative-rank argument on genuine smooth curves. -/
def ControlledProjectionSet {m N : ℕ} (K : ℝ≥0) (S : Set (Euclid N))
    (σ : Fin m ↪ Fin N) : Set (Euclid N) :=
  {z | ∃ b : OpenPartialHomeomorph (Euclid m) S, ∃ u ∈ b.source,
    (b u).val = z ∧ LipschitzOnWith K (fun x => (b x).val) b.source ∧
    ∀ x ∈ b.source, coordProjection σ (b x).val = x}

def UniformControlledProjectionAtlasStatement : Prop :=
  ∀ (m N : ℕ) (S : Set (Euclid N)), m ≤ N → HasSmoothEmbeddedCharts m S →
  ∃ (K : ℝ≥0)
    (t : (Fin m ↪ Fin N) → ℕ → Set (Euclid m))
    (f : (Fin m ↪ Fin N) → ℕ → Euclid m → Euclid N),
    0 < K ∧
    (∀ σ j, MeasurableSet (t σ j)) ∧
    (∀ σ j, LipschitzOnWith K (f σ j) (t σ j)) ∧
    (∀ σ j, ∀ x ∈ t σ j, coordProjection σ (f σ j x) = x) ∧
    (∀ σ j, f σ j '' t σ j ⊆ ControlledProjectionSet K S σ) ∧
    Pairwise (Disjoint on fun q : (Fin m ↪ Fin N) × ℕ => f q.1 q.2 '' t q.1 q.2) ∧
    S = ⋃ σ, ⋃ j, f σ j '' t σ j

/-- Preserve the uniform local inverse witnesses through the disjoint countable
partition, rather than replacing them by setwise local injectivity alone. -/
theorem uniform_controlled_projection_atlas : UniformControlledProjectionAtlasStatement := by
  classical
  intro m N S _hm hS
  by_cases hne : S = ∅
  · subst S
    refine ⟨1, fun _ _ => ∅, fun _ _ _ => 0, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ => MeasurableSet.empty
    · exact fun _ _ x hx => hx.elim
    · simp
    · simp
    · intro a b hab; simp
    · simp
  obtain ⟨K, hK, hlocal⟩ := local_projection_charts m N
  choose σ c hmem hLip hπ using hlocal S hS
  obtain ⟨q, hqcount, hqcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun z : S => (c z).target) (fun z => (c z).open_target) (by
      intro z _
      exact mem_iUnion.mpr ⟨z, hmem z⟩)
  obtain ⟨z0, hz0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hqne : q.Nonempty := by
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.mp (hqcover (show (⟨z0, hz0⟩ : S) ∈ Set.univ from mem_univ _))
    exact ⟨z, hz⟩
  obtain ⟨e, he⟩ := hqcount.exists_surjective hqne
  let C : ℕ → OpenPartialHomeomorph (Euclid m) S := fun j => c (e j).val
  let p : ℕ → (Fin m ↪ Fin N) := fun j => σ (e j).val
  let g : ℕ → Euclid m → Euclid N := fun j x => (C j x).val
  have hcover : ∀ z : S, ∃ j, z ∈ (C j).target := by
    intro z
    obtain ⟨w, hwq, hw⟩ := mem_iUnion₂.mp (hqcover (mem_univ z))
    obtain ⟨j, hj⟩ := he ⟨w, hwq⟩
    refine ⟨j, ?_⟩
    simpa only [C, hj] using hw
  let W : ℕ → Set (Euclid N) := fun j => g j '' (C j).source
  have hWmeas (j : ℕ) : MeasurableSet (W j) := by
    apply (C j).open_source.measurableSet.image_of_continuousOn_injOn
      (hLip (e j).val).continuousOn
    intro x hx y hy hxy
    exact (C j).injOn hx hy (Subtype.ext hxy)
  have hWcover : S = ⋃ j, W j := by
    apply subset_antisymm
    · intro z hz
      obtain ⟨j, hj⟩ := hcover ⟨z, hz⟩
      exact mem_iUnion.mpr ⟨j, (C j).symm ⟨z, hz⟩,
        (C j).symm.map_source hj, congrArg Subtype.val ((C j).right_inv hj)⟩
    · intro z hz
      obtain ⟨j, x, -, rfl⟩ := mem_iUnion.mp hz
      exact (C j x).property
  let P := disjointed W
  have hPmeas (j : ℕ) : MeasurableSet (P j) := MeasurableSet.disjointed hWmeas j
  have hPsub (j : ℕ) : P j ⊆ W j := disjointed_subset W j
  have hPcover : S = ⋃ j, P j := by rw [iUnion_disjointed]; exact hWcover
  have hπ' (j : ℕ) : ∀ x ∈ (C j).source, coordProjection (p j) (g j x) = x :=
    hπ (e j).val
  have hπinj (j : ℕ) : Set.InjOn (coordProjection (p j)) (W j) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv : u = v := by rwa [hπ' j u hu, hπ' j v hv] at hxy
    exact congrArg (g j) huv
  let t : ℕ → Set (Euclid m) := fun j => coordProjection (p j) '' P j
  have htmeas (j : ℕ) : MeasurableSet (t j) :=
    (hPmeas j).image_of_continuousOn_injOn (coordProjectionL (p j)).continuous.continuousOn
      ((hπinj j).mono (hPsub j))
  have htsub (j : ℕ) : t j ⊆ (C j).source := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hPsub j hy
    rwa [hπ' j u hu]
  have himage (j : ℕ) : g j '' t j = P j := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨u, hu, rfl⟩ := hPsub j hz
      simpa only [hπ' j u hu] using hz
    · intro y hy
      obtain ⟨u, hu, hgu⟩ := hPsub j hy
      refine ⟨u, ⟨y, hy, ?_⟩, hgu⟩
      rw [← hgu, hπ' j u hu]
  have hloc (j : ℕ) : g j '' t j ⊆ ControlledProjectionSet K S (p j) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨C j, u, htsub j hu, rfl, hLip (e j).val, hπ' j⟩
  let T : (Fin m ↪ Fin N) → ℕ → Set (Euclid m) :=
    fun σ j => if p j = σ then t j else ∅
  have hgroup (σ : Fin m ↪ Fin N) (j : ℕ) :
      g j '' T σ j = if p j = σ then P j else ∅ := by
    dsimp [T]
    split_ifs <;> simp only [himage, image_empty]
  refine ⟨K, T, fun _ j => g j, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ j
    dsimp [T]
    split_ifs
    · exact htmeas j
    · exact MeasurableSet.empty
  · intro σ j
    apply (hLip (e j).val).mono
    dsimp [T]
    split_ifs
    · exact htsub j
    · exact empty_subset _
  · intro σ j x hx
    dsimp [T] at hx
    split_ifs at hx with h
    · subst σ
      exact hπ' j x (htsub j hx)
    · exact hx.elim
  · intro σ j
    dsimp [T]
    split_ifs with h
    · subst σ
      exact hloc j
    · simp
  · intro a b hab
    change Disjoint (g a.2 '' T a.1 a.2) (g b.2 '' T b.1 b.2)
    rw [hgroup, hgroup]
    split_ifs with ha hb
    · apply disjoint_disjointed W
      intro hj
      apply hab
      apply Prod.ext
      · rw [hj] at ha
        exact ha.symm.trans hb
      · exact hj
    · simp
    · simp
    · simp
  · rw [hPcover]
    ext y
    simp only [mem_iUnion, hgroup]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨p j, j, by simpa using hj⟩
    · rintro ⟨σ, j, hj⟩
      split_ifs at hj with h
      · exact ⟨j, hj⟩
      · exact hj.elim


end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphEuclidean
section

set_option autoImplicit false
noncomputable section
open scoped Topology
namespace NLA.Proofs.TR06
open Set NLA.TR06 NLA.TR06.Area.Proposed

abbrev graphAmbientDimension (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  Module.finrank ℝ (NormalizedGraphAmbient d n r)

def graphEuclideanEquiv (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    NormalizedGraphAmbient d n r ≃ₗᵢ[ℝ] Euclid (graphAmbientDimension d n r) :=
  (stdOrthonormalBasis ℝ (NormalizedGraphAmbient d n r)).repr

def euclideanNormalizedGraph (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Set (Euclid (graphAmbientDimension d n r)) :=
  graphEuclideanEquiv d n r '' normalizedAnnularGraph d n r

def graphSetHomeomorph (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    normalizedAnnularGraph d n r ≃ₜ euclideanNormalizedGraph d n r :=
  (graphEuclideanEquiv d n r).toHomeomorph.image _

@[simp] theorem graphSetHomeomorph_val {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (z : normalizedAnnularGraph d n r) :
    (graphSetHomeomorph d n r z).val = graphEuclideanEquiv d n r z.val := rfl

theorem euclideanNormalizedGraph_hasSmoothEmbeddedCharts {d : ℕ} {n : Fin d → ℕ}
    {r : ℕ} (hd : 0 < d) :
    HasSmoothEmbeddedCharts (expectedDimension d n r) (euclideanNormalizedGraph d n r) := by
  intro z
  let h := graphSetHomeomorph d n r
  obtain ⟨e,u,hu,he,hsm,_hproj,hinj,_hc⟩ :=
    NormalizedGraphCharts.exists_normalizedGraph_chart hd (h.symm z)
  let c := e.transHomeomorph h
  refine ⟨c, ?_, ?_, ?_⟩
  · change h.symm z ∈ e.target
    rw [← he]
    exact e.map_source hu
  · change ContDiffOn ℝ 1
      (fun v => graphEuclideanEquiv d n r (e v).val) e.source
    exact (graphEuclideanEquiv d n r).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hsm.of_le (by simp))
  · intro v hv
    change Function.Injective (fderiv ℝ
      (fun w => graphEuclideanEquiv d n r (e w).val) v)
    have hdif : DifferentiableAt ℝ (fun w => (e w).val) v :=
      ((hsm.of_le (by simp)).contDiffAt (e.open_source.mem_nhds hv)).differentiableAt one_ne_zero
    have hchain := ((graphEuclideanEquiv d n r).toContinuousLinearEquiv.hasFDerivAt.comp v
      hdif.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => graphEuclideanEquiv d n r (e w).val) v =
      (graphEuclideanEquiv d n r).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fun w => (e w).val) v) at hchain
    rw [hchain]
    exact (graphEuclideanEquiv d n r).injective.comp (hinj v hv)

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphAlgebra
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06.GraphAlgebra
open NLA.TR06 NLA.TR06.Segre

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

abbrev Variable (q₀ : Fin r → TensorIndex d n) := Sum (Coordinate q₀) (Fin r)
abbrev PolynomialRing (q₀ : Fin r → TensorIndex d n) := MvPolynomial (Variable q₀) ℂ

def summand (q₀ : Fin r → TensorIndex d n) (i : Fin r) (q : TensorIndex d n) :
    PolynomialRing q₀ := MvPolynomial.rename Sum.inl (summandPolynomial ℂ q₀ i q)

def radius (q₀ : Fin r → TensorIndex d n) (i : Fin r) : PolynomialRing q₀ :=
  MvPolynomial.X (Sum.inr i)

/-- Complex polynomial equations for the actual real positive radii. Complex
extraneous branches are retained in the ring, rather than discarded by fiat. -/
def radiusEquation (q₀ : Fin r → TensorIndex d n) (i : Fin r) : PolynomialRing q₀ :=
  radius q₀ i ^ 2 - ∑ q, summand q₀ i q ^ 2

def radiusIdeal (q₀ : Fin r → TensorIndex d n) : Ideal (PolynomialRing q₀) :=
  Ideal.span (Set.range (radiusEquation q₀))

abbrev QuotientRing (q₀ : Fin r → TensorIndex d n) := PolynomialRing q₀ ⧸ radiusIdeal q₀

def quotientHom (q₀ : Fin r → TensorIndex d n) : PolynomialRing q₀ →ₐ[ℂ] QuotientRing q₀ :=
  Ideal.Quotient.mkₐ ℂ (radiusIdeal q₀)

def denominator (q₀ : Fin r → TensorIndex d n) : QuotientRing q₀ :=
  ∏ i : Fin r, quotientHom q₀ (radius q₀ i)

/-- The genuine finite-type algebra of pivot coordinates and all radius
branches, restricted to nonzero radii. No graph-fiber bound is assumed. -/
abbrev Source (q₀ : Fin r → TensorIndex d n) := Localization.Away (denominator q₀)

def sourceHom (q₀ : Fin r → TensorIndex d n) : PolynomialRing q₀ →ₐ[ℂ] Source q₀ :=
  (IsScalarTower.toAlgHom ℂ (QuotientRing q₀) (Source q₀)).comp (quotientHom q₀)

def sourceRadius (q₀ : Fin r → TensorIndex d n) (i : Fin r) : Source q₀ :=
  sourceHom q₀ (radius q₀ i)

def sourceSummand (q₀ : Fin r → TensorIndex d n) (i : Fin r) (q : TensorIndex d n) : Source q₀ :=
  sourceHom q₀ (summand q₀ i q)

def sourceRadiusInverse (q₀ : Fin r → TensorIndex d n) (i : Fin r) : Source q₀ :=
  algebraMap (QuotientRing q₀) (Source q₀)
    (∏ j ∈ Finset.univ.erase i, quotientHom q₀ (radius q₀ j)) *
    IsLocalization.Away.invSelf (denominator q₀)

theorem sourceRadius_mul_inverse (q₀ : Fin r → TensorIndex d n) (i : Fin r) :
    sourceRadius q₀ i * sourceRadiusInverse q₀ i = 1 := by
  classical
  have hprod : sourceRadius q₀ i * algebraMap (QuotientRing q₀) (Source q₀)
      (∏ j ∈ Finset.univ.erase i, quotientHom q₀ (radius q₀ j)) =
      algebraMap (QuotientRing q₀) (Source q₀) (denominator q₀) := by
    change algebraMap (QuotientRing q₀) (Source q₀) (quotientHom q₀ (radius q₀ i)) * _ = _
    rw [← map_mul]
    congr 1
    exact Finset.mul_prod_erase Finset.univ (fun j : Fin r => quotientHom q₀ (radius q₀ j)) (Finset.mem_univ i)
  change sourceRadius q₀ i * (_ * _) = 1
  rw [← mul_assoc, hprod, IsLocalization.Away.mul_invSelf]

theorem sourceRadius_sq (q₀ : Fin r → TensorIndex d n) (i : Fin r) :
    sourceRadius q₀ i ^ 2 = ∑ q, sourceSummand q₀ i q ^ 2 := by
  have hQ : quotientHom q₀ (radiusEquation q₀ i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have h := congrArg (algebraMap (QuotientRing q₀) (Source q₀)) hQ
  rw [map_zero] at h
  change sourceHom q₀ (radiusEquation q₀ i) = 0 at h
  simpa only [radiusEquation, map_sub, map_pow, map_sum, sourceRadius, sourceSummand,
    sub_eq_zero] using h

abbrev OutputCoordinate (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  Sum (TensorIndex d n) (Fin r × TensorIndex d n)

/-- Exact input and individually normalized output coordinates in the genuine
radius algebra. -/
def graphCoordinate (q₀ : Fin r → TensorIndex d n) : OutputCoordinate d n r → Source q₀
  | Sum.inl q => ∑ i, sourceSummand q₀ i q
  | Sum.inr (i, q) => sourceSummand q₀ i q * sourceRadiusInverse q₀ i

instance source_finiteType (q₀ : Fin r → TensorIndex d n) : Algebra.FiniteType ℂ (Source q₀) := by
  infer_instance


end NLA.Proofs.TR06.GraphAlgebra

end
end

-- NLA.Proofs.TR06.NormalizedGraphRows
section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06
open NLA.TR06 NLA.TR06.Area.Proposed GraphAlgebra

/-- Reassemble literal input/output coordinates into the actual Hilbert product.
This map only changes the finite coordinate representation. -/
def graphCoordinateDecode {d : ℕ} {n : Fin d → ℕ} {r : ℕ} :
    (OutputCoordinate d n r → ℝ) →ₗ[ℝ] NormalizedGraphAmbient d n r where
  toFun x := WithLp.toLp 2
    ((WithLp.toLp 2 (fun q : TensorIndex d n => x (.inl q)) : Tensor ℝ d n),
     (WithLp.toLp 2 (fun iq : Fin r × TensorIndex d n => x (.inr iq)) : AngularOutput d n r))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def graphCoordinateEncode {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (z : NormalizedGraphAmbient d n r) : OutputCoordinate d n r → ℝ :=
  Sum.elim (fun q => z.ofLp.1 q) (fun iq => z.ofLp.2 iq)

@[simp] theorem graphCoordinateDecode_encode {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (z : NormalizedGraphAmbient d n r) : graphCoordinateDecode (graphCoordinateEncode z) = z := rfl

/-- Fixed real rows describing a selected Euclidean coordinate projection of
actual graph input/output coordinates. Arbitrary orthonormal bases are allowed. -/
def graphProjectionRows {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
    (σ : Fin k ↪ Fin (graphAmbientDimension d n r)) : Fin k → OutputCoordinate d n r → ℝ :=
  fun j c => coordProjection σ (graphEuclideanEquiv d n r
    (graphCoordinateDecode (fun b => if c=b then 1 else 0))) j

theorem graphProjectionRows_apply {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
    (σ : Fin k ↪ Fin (graphAmbientDimension d n r)) (x : OutputCoordinate d n r → ℝ)
    (j : Fin k) :
    ∑ c, graphProjectionRows σ j c * x c =
      coordProjection σ (graphEuclideanEquiv d n r (graphCoordinateDecode x)) j := by
  let L := (coordProjectionL σ).toLinearMap.comp
    ((graphEuclideanEquiv d n r).toLinearEquiv.toLinearMap.comp
      (graphCoordinateDecode (d := d) (n := n) (r := r)))
  have H := LinearMap.pi_apply_eq_sum_univ L x
  change coordProjection σ (graphEuclideanEquiv d n r (graphCoordinateDecode x)) =
    ∑ c, x c • coordProjection σ (graphEuclideanEquiv d n r
      (graphCoordinateDecode (fun b => if c=b then 1 else 0))) at H
  have h := congrArg (fun z : Euclid k => z j) H
  simpa only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    graphProjectionRows,mul_comm] using h.symm

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphParameter
section

set_option autoImplicit false
noncomputable section
open scoped Topology
namespace NLA.Proofs.TR06
open Set Filter NLA.TR06 NLA.TR06.Segre
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def normalizedPivotGraph (q : Fin r → TensorIndex d n) (z : Parameter ℝ q) :
    NormalizedGraphAmbient d n r := normalizedGraphPoint (sum q z) (summands q z)

def chartGraphParameter (c : SmoothDecompositionChart d n r)
    (q : Fin r → TensorIndex d n) (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) :
    Parameter ℝ q := UnramifiedDifferential.pivotParameterEquiv q (chartPivotMap c q u)

theorem chartGraphParameter_differentiableAt (c : SmoothDecompositionChart d n r)
    (q : Fin r → TensorIndex d n) (u : EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (hp : ∀ i, c.summands u i (q i) ≠ 0) :
    DifferentiableAt ℝ (chartGraphParameter c q) u :=
  (UnramifiedDifferential.pivotParameterEquiv q).differentiableAt.comp u
    ((chartPivotMap_contDiffAt c q u hu hp).differentiableAt one_ne_zero)

theorem chartGraphParameter_derivative_bijective (c : SmoothDecompositionChart d n r)
    (q : Fin r → TensorIndex d n) (u : EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (hp : ∀ i, c.summands u i (q i) ≠ 0) :
    Function.Bijective (fderiv ℝ (chartGraphParameter c q) u) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (expectedDimension d n r))) =
      Module.finrank ℝ (OrderedPivotData q) := by
    rw [finrank_euclideanSpace_fin,finrank_orderedPivotData]
  have hbij : Function.Bijective (fderiv ℝ (chartPivotMap c q) u) :=
    (fderiv ℝ (chartPivotMap c q) u).toLinearMap.linearEquivOfInjective
      (chartPivotMap_injective_derivative c q u hu hp) hdim |>.bijective
  have hchain := ((UnramifiedDifferential.pivotParameterEquiv q).hasFDerivAt.comp u
    ((chartPivotMap_contDiffAt c q u hu hp).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  change fderiv ℝ (chartGraphParameter c q) u =
    (UnramifiedDifferential.pivotParameterEquiv q).toContinuousLinearMap.comp
      (fderiv ℝ (chartPivotMap c q) u) at hchain
  rw [hchain]
  exact (UnramifiedDifferential.pivotParameterEquiv q).bijective.comp hbij

theorem normalizedPivotGraph_chart_eventuallyEq (c : SmoothDecompositionChart d n r)
    (q : Fin r → TensorIndex d n) (u : EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (hp : ∀ i, c.summands u i (q i) ≠ 0) :
    (fun v => normalizedPivotGraph q (chartGraphParameter c q v)) =ᶠ[𝓝 u]
      NormalizedGraphCharts.branchMap c := by
  filter_upwards [Model.chart_decoder_eventuallyEq c q u hu hp,
    c.chart.open_source.mem_nhds hu] with v hv hvs
  have hsum : summands q (chartGraphParameter c q v) = c.summands v := by
    funext i
    rw [chartGraphParameter,UnramifiedDifferential.summands_pivotParameterEquiv]
    exact congrFun hv i
  unfold normalizedPivotGraph NormalizedGraphCharts.branchMap
  congr 1
  · change (∑ i, summands q (chartGraphParameter c q v) i) = (c.chart v).val
    rw [hsum]
    exact (c.decomposes v hvs).2

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.GraphCharacterAlgebra
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual characters of the pivot/radius quotient and its away localization.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphCharacter
open NLA.TR06 NLA.TR06.Segre GraphAlgebra
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Actual polynomial evaluation at pivot and radius coordinates. -/
def polynomialCharacter (q₀ : Fin r → TensorIndex d n) (x : Variable q₀ → ℂ) :
    PolynomialRing q₀ →ₐ[ℂ] ℂ := MvPolynomial.aeval x

/-- The actual radius equations make polynomial evaluation descend to the
whole quotient, retaining its other branches and nilpotents. -/
def quotientCharacter (q₀ : Fin r → TensorIndex d n) (x : Variable q₀ → ℂ)
    (hx : ∀ i, polynomialCharacter q₀ x (radiusEquation q₀ i) = 0) :
    QuotientRing q₀ →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (radiusIdeal q₀) (polynomialCharacter q₀ x) (by
    intro P hP
    have hle : radiusIdeal q₀ ≤ RingHom.ker (polynomialCharacter q₀ x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hx i
    exact hle hP)

@[simp] theorem quotientCharacter_quotientHom (q₀ : Fin r → TensorIndex d n)
    (x : Variable q₀ → ℂ) (hx) (P : PolynomialRing q₀) :
    quotientCharacter q₀ x hx (quotientHom q₀ P) = polynomialCharacter q₀ x P := rfl

/-- The genuine character of the actual source localization. -/
def characterFromValues (q₀ : Fin r → TensorIndex d n) (x : Variable q₀ → ℂ)
    (hx : ∀ i, polynomialCharacter q₀ x (radiusEquation q₀ i) = 0)
    (hr : ∀ i, x (Sum.inr i) ≠ 0) : Source q₀ →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom (denominator q₀) (show IsUnit
      (quotientCharacter q₀ x hx (denominator q₀)) from isUnit_iff_ne_zero.mpr (by
    simp only [denominator, map_prod, quotientCharacter_quotientHom]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
      simpa only [polynomialCharacter,radius,MvPolynomial.aeval_X] using hr i)))

@[simp] theorem characterFromValues_sourceHom (q₀ : Fin r → TensorIndex d n)
    (x : Variable q₀ → ℂ) (hx) (hr) (P : PolynomialRing q₀) :
    characterFromValues q₀ x hx hr (sourceHom q₀ P) = polynomialCharacter q₀ x P := by
  simp only [characterFromValues, sourceHom, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem characterFromValues_radius (q₀ : Fin r → TensorIndex d n)
    (x : Variable q₀ → ℂ) (hx) (hr) (i : Fin r) :
    characterFromValues q₀ x hx hr (sourceRadius q₀ i) = x (Sum.inr i) := by
  simp [sourceRadius,polynomialCharacter,radius]

@[simp] theorem characterFromValues_variable (q₀ : Fin r → TensorIndex d n)
    (x : Variable q₀ → ℂ) (hx) (hr) (c : Variable q₀) :
    characterFromValues q₀ x hx hr (sourceHom q₀ (MvPolynomial.X c)) = x c := by
  simp [polynomialCharacter]

@[simp] theorem characterFromValues_radiusInverse (q₀ : Fin r → TensorIndex d n)
    (x : Variable q₀ → ℂ) (hx) (hr) (i : Fin r) :
    characterFromValues q₀ x hx hr (sourceRadiusInverse q₀ i) = (x (Sum.inr i))⁻¹ := by
  have h := congrArg (characterFromValues q₀ x hx hr) (sourceRadius_mul_inverse q₀ i)
  rw [map_mul,map_one,characterFromValues_radius] at h
  exact eq_inv_of_mul_eq_one_right h

end NLA.Proofs.TR06.GraphCharacter

end
end

-- NLA.Proofs.TR06.GraphCharacterReal
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
The actual positive-radius character at real, nonzero pivot data.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphCharacter
open NLA.TR06 NLA.TR06.Segre GraphAlgebra
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Actual real pivot coordinates and the positive Euclidean summand radii,
viewed as complex polynomial values. -/
def realCoordinates (q₀ : Fin r → TensorIndex d n) (z : Parameter ℝ q₀) : Variable q₀ → ℂ :=
  Sum.elim (fun c => (z c : ℂ)) (fun i => (‖summands q₀ z i‖ : ℂ))

@[simp] theorem polynomialCharacter_real_summand (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (i : Fin r) (q : TensorIndex d n) :
    polynomialCharacter q₀ (realCoordinates q₀ z) (summand q₀ i q) =
      (summands q₀ z i q : ℂ) := by
  unfold polynomialCharacter summand
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.eval (fun c => complexParameter q₀ z c)
    (summandPolynomial ℂ q₀ i q) = _
  rw [eval_summandPolynomial]
  simp only [summands,pureTensor,PiLp.smul_apply,smul_eq_mul,
    factor_complexParameter,Complex.ofReal_mul,Complex.ofReal_prod]
  rfl

/-- The actual norm satisfies every literal radius-square equation. -/
theorem realCoordinates_radiusEquation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (i : Fin r) :
    polynomialCharacter q₀ (realCoordinates q₀ z) (radiusEquation q₀ i) = 0 := by
  simp only [radiusEquation,map_sub,map_pow,map_sum,polynomialCharacter_real_summand]
  have h : (‖summands q₀ z i‖ : ℂ)^2 = ∑ q, (summands q₀ z i q : ℂ)^2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq (summands q₀ z i)
  simpa only [polynomialCharacter,radius,MvPolynomial.aeval_X,realCoordinates,Sum.elim_inr,
    sub_eq_zero] using h

theorem summands_ne_zero (q₀ : Fin r → TensorIndex d n) (z : Parameter ℝ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (i : Fin r) : summands q₀ z i ≠ 0 := by
  intro h
  have hv := congrArg (fun a : Tensor ℝ d n => a (q₀ i)) h
  exact hz i (by simpa only [summands_pivot,PiLp.zero_apply] using hv)

/-- The actual character, with its positive radius and nonzero localization
denominator proved from real nonzero amplitudes. -/
def character (q₀ : Fin r → TensorIndex d n) (z : Parameter ℝ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0) : Source q₀ →ₐ[ℂ] ℂ :=
  characterFromValues q₀ (realCoordinates q₀ z) (realCoordinates_radiusEquation q₀ z)
    (fun i => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (summands_ne_zero q₀ z hz i)))

@[simp] theorem character_source_variable (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz) (c : Coordinate q₀) :
    character q₀ z hz (sourceHom q₀ (MvPolynomial.X (Sum.inl c))) = (z c : ℂ) := by
  simp [character,realCoordinates,polynomialCharacter]

@[simp] theorem character_source_radius (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz) (i : Fin r) :
    character q₀ z hz (sourceRadius q₀ i) = (‖summands q₀ z i‖ : ℂ) := by
  simp [character,realCoordinates]

@[simp] theorem character_source_summand (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz) (i : Fin r) (q : TensorIndex d n) :
    character q₀ z hz (sourceSummand q₀ i q) = (summands q₀ z i q : ℂ) := by
  simp only [character,sourceSummand,characterFromValues_sourceHom,
    polynomialCharacter_real_summand]

@[simp] theorem character_source_radiusInverse (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz) (i : Fin r) :
    character q₀ z hz (sourceRadiusInverse q₀ i) = ((‖summands q₀ z i‖ : ℂ))⁻¹ := by
  simp [character,realCoordinates]

/-- Literal input and individually normalized output coordinates. -/
def realGraphValues (q₀ : Fin r → TensorIndex d n) (z : Parameter ℝ q₀) :
    OutputCoordinate d n r → ℝ
  | Sum.inl q => sum q₀ z q
  | Sum.inr (i,q) => summands q₀ z i q / ‖summands q₀ z i‖

/-- Evaluation of the algebraic graph coordinates is the actual real graph. -/
@[simp] theorem character_graphCoordinate (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz) (c : OutputCoordinate d n r) :
    character q₀ z hz (graphCoordinate q₀ c) = (realGraphValues q₀ z c : ℂ) := by
  cases c with
  | inl q => simp [graphCoordinate,realGraphValues,sum]
  | inr c =>
    rcases c with ⟨i,q⟩
    simp [graphCoordinate,realGraphValues,div_eq_mul_inv]

end NLA.Proofs.TR06.GraphCharacter

end
end

-- NLA.Proofs.TR06.GraphProjectionPolynomial
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Real polynomial jets of genuine complex point derivations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
noncomputable section
namespace NLA.Proofs.TR06.GraphProjection

variable {S : Type*} [CommRing S] [Algebra ℂ S]

lemma point_derivation_one (χ : S →ₐ[ℂ] ℂ) (δ : S →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a) : δ 1 = 0 := by
  have h := hmul 1 1
  simp only [mul_one,map_one,one_mul] at h
  exact (add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by simpa using h.symm))

lemma point_derivation_constant (χ : S →ₐ[ℂ] ℂ) (δ : S →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a) (c : ℂ) :
    δ (algebraMap ℂ S c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,point_derivation_one χ δ hmul,smul_zero]

lemma realLinearMap_ofReal_mul (L : ℂ →ₗ[ℝ] ℝ) (c : ℝ) (a : ℂ) :
    L ((c : ℂ)*a) = c*L a := by
  simpa only [Complex.real_smul,smul_eq_mul] using L.map_smul c a

/-- Real-coefficient polynomial evaluation has its literal real value under
an actual character agreeing with the prescribed real coordinate values. -/
theorem character_real_polynomial {ι : Type*} (φ : MvPolynomial ι ℂ →ₐ[ℂ] S)
    (χ : S →ₐ[ℂ] ℂ) (x : ι → ℝ)
    (hχ : ∀ c, χ (φ (MvPolynomial.X c)) = (x c : ℂ)) (P : MvPolynomial ι ℝ) :
    χ (φ (MvPolynomial.map Complex.ofRealHom P)) =
      (MvPolynomial.eval x P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add (MvPolynomial.map Complex.ofRealHom) P Q, map_add φ, map_add χ, MvPolynomial.eval_add, hP, hQ, Complex.ofReal_add]
  | mul_X P c hP => rw [map_mul (MvPolynomial.map Complex.ofRealHom), MvPolynomial.map_X, map_mul φ, map_mul χ, MvPolynomial.eval_mul, MvPolynomial.eval_X, hP, hχ, Complex.ofReal_mul]

/-- Every real linear component of a genuine complex point derivation on real
polynomials is the actual real affine-line derivative. This also applies to
Re and Im separately; no real-to-complex rank assertion is used. -/
theorem hasDerivAt_real_polynomial_of_point_derivation {ι : Type*}
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] S) (χ : S →ₐ[ℂ] ℂ)
    (δ : S →ₗ[ℂ] ℂ) (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) (x : ι → ℝ)
    (hχ : ∀ c, χ (φ (MvPolynomial.X c)) = (x c : ℂ))
    (P : MvPolynomial ι ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval
      (fun c => x c + t * L (δ (φ (MvPolynomial.X c)))) P)
      (L (δ (φ (MvPolynomial.map Complex.ofRealHom P)))) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.map_C,AlgHom.commutes,MvPolynomial.eval_C,
      show ∀ c : ℂ, φ (MvPolynomial.C c) = algebraMap ℂ S c from fun c => φ.commutes c,
      point_derivation_constant χ δ hmul,map_zero] using (hasDerivAt_const (0 : ℝ) c)
  | add P Q hP hQ =>
    convert! hP.add hQ using 1 <;> try rfl
    · ext t; simp only [MvPolynomial.eval_add,Pi.add_apply]
    · rw [map_add (MvPolynomial.map Complex.ofRealHom) P Q, map_add φ, map_add δ, map_add L]
  | mul_X P c hP =>
    have hc : HasDerivAt (fun t : ℝ => x c + t * L (δ (φ (MvPolynomial.X c))))
        (L (δ (φ (MvPolynomial.X c)))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L (δ (φ (MvPolynomial.X c))))).const_add (x c)
    convert! hP.mul hc using 1
    · ext t; simp only [MvPolynomial.eval_mul,MvPolynomial.eval_X,Pi.mul_apply]
    · rw [map_mul (MvPolynomial.map Complex.ofRealHom), MvPolynomial.map_X, map_mul φ, hmul, map_add L]
      simp only [character_real_polynomial φ χ x hχ,hχ,realLinearMap_ofReal_mul,
        zero_mul,add_zero]
      ring

/-- Actual polynomial point derivations are determined by their generator values. -/
theorem point_derivation_polynomial_zero_of_variables {ι : Type*}
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] S) (χ : S →ₐ[ℂ] ℂ)
    (δ : S →ₗ[ℂ] ℂ) (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a)
    (hX : ∀ c, δ (φ (MvPolynomial.X c)) = 0) (P : MvPolynomial ι ℂ) :
    δ (φ P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    change δ (φ (algebraMap ℂ (MvPolynomial ι ℂ) c)) = 0
    rw [φ.commutes c]
    exact point_derivation_constant χ δ hmul c
  | add P Q hP hQ => simp only [map_add,hP,hQ,add_zero]
  | mul_X P c hP => simp only [map_mul,hmul,hP,hX,mul_zero,add_zero]

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphProjectionDerivation
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual generator detection of point derivations in the pivot/radius algebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphProjection
open NLA.TR06 NLA.TR06.Segre GraphAlgebra GraphCharacter
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Values on the actual pivot/radius polynomial generators detect every
point derivation of the actual quotient localization. -/
theorem point_derivation_zero_of_variables (q₀ : Fin r → TensorIndex d n)
    (χ : Source q₀ →ₐ[ℂ] ℂ) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a)
    (hvar : ∀ c : Variable q₀, δ (sourceHom q₀ (MvPolynomial.X c)) = 0) : δ = 0 := by
  have hpoly (P : PolynomialRing q₀) : δ (sourceHom q₀ P) = 0 := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      change δ (sourceHom q₀ (algebraMap ℂ (PolynomialRing q₀) c)) = 0
      rw [(sourceHom q₀).commutes c]
      exact point_derivation_constant χ δ hmul c
    | add P Q hP hQ => simp only [map_add,hP,hQ,add_zero]
    | mul_X P c hP => simp only [map_mul,hmul,hP,hvar,mul_zero,add_zero]
  have hquot (a : QuotientRing q₀) : δ (algebraMap (QuotientRing q₀) (Source q₀) a) = 0 := by
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    change δ (sourceHom q₀ P) = 0
    exact hpoly P
  apply LinearMap.ext
  intro s
  obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj (Submonoid.powers (denominator q₀)) s
  have h := congrArg δ ht
  rw [hmul,hquot,hquot,mul_zero,zero_add] at h
  have hu : χ (algebraMap (QuotientRing q₀) (Source q₀) t) ≠ 0 := by
    exact IsUnit.ne_zero ((IsLocalization.map_units (Source q₀) t).map χ.toRingHom)
  exact (mul_eq_zero.mp h).resolve_left hu

/-- The literal radius relation determines the infinitesimal radius from
actual summand derivatives at the actual positive-radius character. -/
theorem point_derivation_radius_relation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (i : Fin r) :
    (‖summands q₀ z i‖ : ℂ) * δ (sourceRadius q₀ i) =
      ∑ q, (summands q₀ z i q : ℂ) * δ (sourceSummand q₀ i q) := by
  have h := congrArg δ (sourceRadius_sq q₀ i)
  simp only [pow_two,hmul,map_sum,character_source_radius,character_source_summand] at h
  have hsum : (∑ q, ((summands q₀ z i q : ℂ) * δ (sourceSummand q₀ i q) +
      (summands q₀ z i q : ℂ) * δ (sourceSummand q₀ i q))) =
      2 * ∑ q, (summands q₀ z i q : ℂ) * δ (sourceSummand q₀ i q) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hsum] at h
  linear_combination h / 2

/-- At the actual positive-radius character, pivot directions alone detect
all point derivations: the actual radius equations force the radius directions. -/
theorem point_derivation_zero_of_pivot_variables (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (hX : ∀ c : Coordinate q₀, δ (sourceHom q₀ (MvPolynomial.X (Sum.inl c))) = 0) : δ = 0 := by
  let φ : MvPolynomial (Coordinate q₀) ℂ →ₐ[ℂ] Source q₀ :=
    (sourceHom q₀).comp (MvPolynomial.rename Sum.inl)
  have hpoly (P : MvPolynomial (Coordinate q₀) ℂ) : δ (φ P) = 0 :=
    point_derivation_polynomial_zero_of_variables φ (character q₀ z hz) δ hmul
      (by simpa only [φ,AlgHom.comp_apply,MvPolynomial.rename_X] using hX) P
  have hs (i : Fin r) (q : TensorIndex d n) : δ (sourceSummand q₀ i q) = 0 :=
    hpoly (summandPolynomial ℂ q₀ i q)
  apply point_derivation_zero_of_variables q₀ (character q₀ z hz) δ hmul
  intro c
  cases c with
  | inl c => exact hX c
  | inr i =>
    have h := point_derivation_radius_relation q₀ z hz δ hmul i
    simp only [hs,mul_zero,Finset.sum_const_zero] at h
    have hn : (‖summands q₀ z i‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (summands_ne_zero q₀ z hz i))
    exact (mul_eq_zero.mp h).resolve_left hn

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphProjectionJet
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual real summand jets of complex point derivations on the radius algebra.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphProjection
open NLA.TR06 NLA.TR06.Segre GraphAlgebra GraphCharacter
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def pivotHom (q₀ : Fin r → TensorIndex d n) :
    MvPolynomial (Coordinate q₀) ℂ →ₐ[ℂ] Source q₀ :=
  (sourceHom q₀).comp (MvPolynomial.rename Sum.inl)

def direction (q₀ : Fin r → TensorIndex d n) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (L : ℂ →ₗ[ℝ] ℝ) : Parameter ℝ q₀ :=
  WithLp.toLp 2 (fun c => L (δ (sourceHom q₀ (MvPolynomial.X (Sum.inl c)))))

lemma map_real_factorPolynomial (q₀ : Fin r → TensorIndex d n) (i : Fin r)
    (j : Fin d) (u : Fin (n j)) :
    MvPolynomial.map Complex.ofRealHom (factorPolynomial ℝ q₀ i j u) =
      factorPolynomial ℂ q₀ i j u := by
  unfold factorPolynomial
  split_ifs <;> simp

lemma map_real_summandPolynomial (q₀ : Fin r → TensorIndex d n) (i : Fin r)
    (q : TensorIndex d n) :
    MvPolynomial.map Complex.ofRealHom (summandPolynomial ℝ q₀ i q) =
      summandPolynomial ℂ q₀ i q := by
  simp only [summandPolynomial,map_mul,MvPolynomial.map_X,map_prod,map_real_factorPolynomial]

/-- Each summand coordinate derivative is the corresponding real linear
component of the actual complex point derivation. -/
theorem hasDerivAt_summand_of_point_derivation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) (i : Fin r) (q : TensorIndex d n) :
    HasDerivAt (fun t : ℝ => summands q₀ (z + t • direction q₀ δ L) i q)
      (L (δ (sourceSummand q₀ i q))) 0 := by
  have hχ (c : Coordinate q₀) : character q₀ z hz (pivotHom q₀ (MvPolynomial.X c)) =
      (z c : ℂ) := by simp [pivotHom]
  have h := hasDerivAt_real_polynomial_of_point_derivation (pivotHom q₀)
    (character q₀ z hz) δ hmul L (fun c => z c) hχ (summandPolynomial ℝ q₀ i q)
  have hf (t : ℝ) : MvPolynomial.eval
      (fun c => z c + t * L (δ (pivotHom q₀ (MvPolynomial.X c))))
      (summandPolynomial ℝ q₀ i q) = summands q₀ (z + t • direction q₀ δ L) i q := by
    have he : (fun c => z c + t * L (δ (pivotHom q₀ (MvPolynomial.X c)))) =
        (fun c => (z + t • direction q₀ δ L) c) := by
      funext c
      simp only [pivotHom,AlgHom.comp_apply,MvPolynomial.rename_X,direction,
        PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [he,eval_summandPolynomial]
  have he : pivotHom q₀ (MvPolynomial.map Complex.ofRealHom
      (summandPolynomial ℝ q₀ i q)) = sourceSummand q₀ i q := by
    rw [map_real_summandPolynomial]
    rfl
  simpa only [hf,he] using h

/-- The actual radius relation holds on each real linear component. -/
theorem component_radius_relation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) (i : Fin r) :
    ‖summands q₀ z i‖ * L (δ (sourceRadius q₀ i)) =
      ∑ q, summands q₀ z i q * L (δ (sourceSummand q₀ i q)) := by
  have h := congrArg L (point_derivation_radius_relation q₀ z hz δ hmul i)
  simpa only [map_sum,realLinearMap_ofReal_mul] using h

/-- The infinitesimal radius prescribed by the algebra is the derivative of
the actual positive Euclidean norm, proved from its actual squared norm. -/
theorem hasDerivAt_radius_of_point_derivation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) (i : Fin r) :
    HasDerivAt (fun t : ℝ => ‖summands q₀ (z + t • direction q₀ δ L) i‖)
      (L (δ (sourceRadius q₀ i))) 0 := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun q _ =>
    (hasDerivAt_summand_of_point_derivation q₀ z hz δ hmul L i q).pow 2)
  have hf : (fun t : ℝ => ∑ q, (summands q₀ (z+t•direction q₀ δ L) i q)^2) =
      (fun t : ℝ => ‖summands q₀ (z+t•direction q₀ δ L) i‖^2) := by
    funext t
    exact (EuclideanSpace.real_norm_sq_eq _).symm
  simp only [Pi.pow_apply] at hs
  rw [hf] at hs
  have hn : ‖summands q₀ z i‖ ≠ 0 := norm_ne_zero_iff.mpr (summands_ne_zero q₀ z hz i)
  have hs' := hs.sqrt (by simpa using pow_ne_zero 2 hn)
  have hfun : (fun t : ℝ => Real.sqrt (‖summands q₀ (z+t•direction q₀ δ L) i‖^2)) =
      (fun t : ℝ => ‖summands q₀ (z+t•direction q₀ δ L) i‖) := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hs'
  convert! hs' using 1
  norm_num only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _),pow_one]
  have hr := component_radius_relation q₀ z hz δ hmul L i
  have hsum : (∑ q, 2 * summands q₀ z i q * L (δ (sourceSummand q₀ i q))) =
      2 * ∑ q, summands q₀ z i q * L (δ (sourceSummand q₀ i q)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsum]
  field_simp
  nlinarith [hr]

/-- The actual normalized coordinate times its actual radius is its summand. -/
lemma graphCoordinate_mul_radius (q₀ : Fin r → TensorIndex d n) (i : Fin r)
    (q : TensorIndex d n) :
    graphCoordinate q₀ (Sum.inr (i,q)) * sourceRadius q₀ i = sourceSummand q₀ i q := by
  simp only [graphCoordinate,mul_assoc,mul_comm (sourceRadiusInverse q₀ i),
    sourceRadius_mul_inverse,mul_one]

/-- The normalized algebraic coordinate has exactly the actual real
normalization derivative in every real-linear component. -/
theorem hasDerivAt_normalized_of_point_derivation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) (i : Fin r) (q : TensorIndex d n) :
    HasDerivAt (fun t : ℝ => realGraphValues q₀ (z+t•direction q₀ δ L) (Sum.inr (i,q)))
      (L (δ (graphCoordinate q₀ (Sum.inr (i,q))))) 0 := by
  have ha := hasDerivAt_summand_of_point_derivation q₀ z hz δ hmul L i q
  have hr := hasDerivAt_radius_of_point_derivation q₀ z hz δ hmul L i
  have hn : ‖summands q₀ z i‖ ≠ 0 := norm_ne_zero_iff.mpr (summands_ne_zero q₀ z hz i)
  have h := congrArg δ (graphCoordinate_mul_radius q₀ i q)
  rw [hmul,character_graphCoordinate,character_source_radius] at h
  have hL := congrArg L h
  simp only [realGraphValues,map_add,realLinearMap_ofReal_mul] at hL
  have hd := ha.div hr (by simpa using hn)
  convert! hd using 1
  simp only [zero_smul,add_zero]
  field_simp [hn] at hL ⊢
  nlinarith [hL]

/-- Every actual graph-coordinate jet agrees with the corresponding real
component of the actual complex algebraic point derivation. -/
theorem hasDerivAt_graphCoordinate_of_point_derivation (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) (c : OutputCoordinate d n r) :
    HasDerivAt (fun t : ℝ => realGraphValues q₀ (z+t•direction q₀ δ L) c)
      (L (δ (graphCoordinate q₀ c))) 0 := by
  cases c with
  | inl q =>
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      hasDerivAt_summand_of_point_derivation q₀ z hz δ hmul L i q)
    convert! h using 1
    · funext t
      exact map_sum (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : TensorIndex d n => ℝ) q)
        (fun i : Fin r => summands q₀ (z+t•direction q₀ δ L) i) Finset.univ
    · simp only [graphCoordinate,map_sum]
  | inr c => exact hasDerivAt_normalized_of_point_derivation q₀ z hz δ hmul L c.1 c.2

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphQuasiFiniteCotangent
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Vanishing of actual relative point derivations kills the cotangent fiber.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open TensorProduct
namespace NLA.Proofs.TR06.GraphQuasiFinite

/-- Actual relative derivations detect every linear functional on the actual
cotangent fiber. No topological local-injectivity hypothesis is used. -/
theorem cotangent_fiber_subsingleton_of_derivations
    {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    (hD : ∀ D : Derivation R S K, D = 0) :
    Subsingleton (K ⊗[S] KaehlerDifferential R S) := by
  apply (Module.subsingleton_dual_iff K).mp
  apply subsingleton_of_forall_eq (0 : Module.Dual K (K ⊗[S] KaehlerDifferential R S))
  intro f
  let L : KaehlerDifferential R S →ₗ[S] K :=
    (f.restrictScalars S).comp (TensorProduct.mk S K (KaehlerDifferential R S) 1)
  have hL : L = 0 := by
    apply (KaehlerDifferential.linearMapEquivDerivation R S).injective
    exact (hD ((KaehlerDifferential.linearMapEquivDerivation R S) L)).trans
      (map_zero (KaehlerDifferential.linearMapEquivDerivation R S)).symm
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul a x =>
    have hx : f (1 ⊗ₜ[S] x) = 0 := LinearMap.congr_fun hL x
    have heq : a ⊗ₜ[S] x = a • (1 ⊗ₜ[S] x : K ⊗[S] KaehlerDifferential R S) := by
      simp only [smul_tmul', smul_eq_mul, mul_one]
    rw [heq, map_smul, hx, smul_zero]
    rfl

/-- Local Nakayama, already proved for actual finitely generated modules in
Mathlib, turns zero residue cotangent fiber into genuine unramifiedness. -/
theorem isUnramifiedAt_of_cotangent_fiber_subsingleton
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] (q : Ideal S) [q.IsPrime]
    (hfiber : Subsingleton (q.ResidueField ⊗[S] KaehlerDifferential R S)) :
    Algebra.IsUnramifiedAt R q := by
  let p : PrimeSpectrum S := ⟨q,inferInstance⟩
  have hnot : p ∉ Module.support S (KaehlerDifferential R S) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr hfiber
  have hmem : p ∈ Algebra.unramifiedLocus R S := by
    rw [Algebra.unramifiedLocus_eq_compl_support]
    exact hnot
  exact hmem

/-- Actual finite-type unramifiedness implies actual local quasi-finiteness. -/
theorem quasiFiniteAt_of_cotangent_fiber_subsingleton
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] (q : Ideal S) [q.IsPrime]
    (hfiber : Subsingleton (q.ResidueField ⊗[S] KaehlerDifferential R S)) :
    Algebra.QuasiFiniteAt R q := by
  let : Algebra.IsUnramifiedAt R q := isUnramifiedAt_of_cotangent_fiber_subsingleton q hfiber
  infer_instance

end NLA.Proofs.TR06.GraphQuasiFinite

end
end

-- NLA.Proofs.TR06.GraphQuasiFiniteCharacter
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Explicit character residue-field identification and pointwise quasi-finiteness.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace NLA.Proofs.TR06.GraphQuasiFinite

attribute [local instance] RingHom.ker_isPrime

/-- A genuinely surjective character identifies its actual residue field with
the target field, as an algebra over the source ring. -/
def residueCharacterEquiv {S K : Type*} [CommRing S] [Field K] [Algebra S K]
    (hsurj : Function.Surjective (algebraMap S K)) :
    (RingHom.ker (algebraMap S K)).ResidueField ≃ₐ[S] K := by
  let q := RingHom.ker (algebraMap S K)
  have hu : q.primeCompl ≤ (IsUnit.submonoid K).comap (algebraMap S K) := by
    intro s hs
    change IsUnit ((algebraMap S K) s)
    exact isUnit_iff_ne_zero.mpr hs
  let f : q.ResidueField →ₐ[S] K :=
    Ideal.ResidueField.liftₐ q (Algebra.ofId S K) le_rfl hu
  apply AlgEquiv.ofBijective f
  refine ⟨RingHom.injective f.toRingHom, ?_⟩
  intro a
  obtain ⟨s,hs⟩ := hsurj a
  refine ⟨algebraMap S q.ResidueField s, ?_⟩
  exact (f.commutes s).trans hs

/-- Relative derivation vanishing at an actual surjective character forces
actual unramifiedness at its actual kernel prime. -/
theorem isUnramifiedAt_character_of_derivations
    {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    [Algebra.EssFiniteType R S]
    (hsurj : Function.Surjective (algebraMap S K))
    (hD : ∀ D : Derivation R S K, D = 0) :
    Algebra.IsUnramifiedAt R (RingHom.ker (algebraMap S K)) := by
  have hf := cotangent_fiber_subsingleton_of_derivations hD
  let e := (residueCharacterEquiv hsurj).toLinearEquiv.rTensor (KaehlerDifferential R S)
  have hr : Subsingleton ((RingHom.ker (algebraMap S K)).ResidueField ⊗[S]
      KaehlerDifferential R S) := e.subsingleton_congr.mpr hf
  exact isUnramifiedAt_of_cotangent_fiber_subsingleton _ hr

/-- The actual local quasi-finiteness consequence, under the same genuine
finite-type and character hypotheses. -/
theorem quasiFiniteAt_character_of_derivations
    {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    [Algebra.EssFiniteType R S]
    (hsurj : Function.Surjective (algebraMap S K))
    (hD : ∀ D : Derivation R S K, D = 0) :
    Algebra.QuasiFiniteAt R (RingHom.ker (algebraMap S K)) := by
  let : Algebra.IsUnramifiedAt R (RingHom.ker (algebraMap S K)) :=
    isUnramifiedAt_character_of_derivations hsurj hD
  infer_instance

end NLA.Proofs.TR06.GraphQuasiFinite

end
end

-- NLA.Proofs.TR06.GraphQuasiFinite
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual complex point derivations, with canonical base-character compatibility,
imply local quasi-finiteness. Real setwise local injectivity is not a premise.
-/

set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.GraphQuasiFinite

attribute [local instance] RingHom.ker_isPrime

/-- The exact point-derivation criterion for an actual complex character.
The base character and its compatibility are explicit. -/
theorem isUnramifiedAt_of_point_derivations
    {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType R S]
    (χ : S →ₐ[ℂ] ℂ) (ψ : R →ₐ[ℂ] ℂ)
    (hcompat : χ.comp (IsScalarTower.toAlgHom ℂ R S) = ψ)
    (hzero : ∀ δ : S →ₗ[ℂ] ℂ,
      (∀ a b, δ (a*b) = χ a * δ b + χ b * δ a) →
      (∀ b : R, δ (algebraMap R S b) = 0) → δ = 0) :
    Algebra.IsUnramifiedAt R (RingHom.ker χ.toRingHom) := by
  let : Algebra S ℂ := χ.toRingHom.toAlgebra
  let : Algebra R ℂ := ψ.toRingHom.toAlgebra
  let : IsScalarTower ℂ S ℂ := IsScalarTower.of_algebraMap_eq
    (fun c => (χ.commutes c).symm)
  let : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq
    (fun c => (ψ.commutes c).symm)
  let : IsScalarTower R S ℂ := IsScalarTower.of_algebraMap_eq
    (fun b => (AlgHom.congr_fun hcompat b).symm)
  have hsurj : Function.Surjective (algebraMap S ℂ) := by
    intro c
    exact ⟨algebraMap ℂ S c, χ.commutes c⟩
  apply isUnramifiedAt_character_of_derivations hsurj
  intro D
  let δ : S →ₗ[ℂ] ℂ := D.toLinearMap.restrictScalars ℂ
  have hδ : δ = 0 := hzero δ (by
    intro a b
    change D (a*b) = χ a * D b + χ b * D a
    exact D.leibniz a b) (by
    intro b
    exact D.map_algebraMap b)
  apply Derivation.ext
  intro s
  exact LinearMap.congr_fun hδ s

/-- Actual complex relative tangent-rank information yields genuine algebraic
quasi-finiteness at the character prime, including singular/nonreduced source
algebras. No real topological isolation or fiber-finiteness assumption is used. -/
theorem quasiFiniteAt_of_point_derivations
    {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType R S]
    (χ : S →ₐ[ℂ] ℂ) (ψ : R →ₐ[ℂ] ℂ)
    (hcompat : χ.comp (IsScalarTower.toAlgHom ℂ R S) = ψ)
    (hzero : ∀ δ : S →ₗ[ℂ] ℂ,
      (∀ a b, δ (a*b) = χ a * δ b + χ b * δ a) →
      (∀ b : R, δ (algebraMap R S b) = 0) → δ = 0) :
    Algebra.QuasiFiniteAt R (RingHom.ker χ.toRingHom) := by
  let : Algebra.IsUnramifiedAt R (RingHom.ker χ.toRingHom) :=
    isUnramifiedAt_of_point_derivations χ ψ hcompat hzero
  infer_instance

end NLA.Proofs.TR06.GraphQuasiFinite

end
end

-- NLA.Proofs.TR06.GraphProjectionFiniteType
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual polynomial-coordinate actions and their pointwise quasi-finiteness.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NLA.Proofs.TR06.GraphProjection
attribute [local instance] RingHom.ker_isPrime

/-- The point-derivation criterion for the actual action of the selected
polynomial-coordinate ring on a genuine finite-type complex algebra. -/
theorem quasiFiniteAt_aeval_of_point_derivations
    {S ι : Type*} [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    (f : ι → S) (χ : S →ₐ[ℂ] ℂ)
    (hzero : ∀ δ : S →ₗ[ℂ] ℂ,
      (∀ a b, δ (a*b) = χ a*δ b + χ b*δ a) →
      (∀ j, δ (f j)=0) → δ=0) :
    (MvPolynomial.aeval f : MvPolynomial ι ℂ →ₐ[ℂ] S).toRingHom.QuasiFiniteAt (RingHom.ker χ.toRingHom) := by
  let R := MvPolynomial ι ℂ
  let φ : R →ₐ[ℂ] S := MvPolynomial.aeval f
  let : Algebra R S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq
    (fun c => (φ.commutes c).symm)
  let : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  let ψ : R →ₐ[ℂ] ℂ := χ.comp φ
  have hcompat : χ.comp (IsScalarTower.toAlgHom ℂ R S) = ψ := by rfl
  apply GraphQuasiFinite.quasiFiniteAt_of_point_derivations χ ψ hcompat
  intro δ hmul hbase
  apply hzero δ hmul
  intro j
  have h := hbase (MvPolynomial.X j)
  change δ (φ (MvPolynomial.X j)) = 0 at h
  have hX : φ (MvPolynomial.X j) = f j := MvPolynomial.aeval_X f j
  rw [hX] at h
  exact h

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphProjection
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual selected normalized-graph coordinate projections are quasi-finite at
actual real characters when their genuine projected derivative is injective.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphProjection
open NLA.TR06 NLA.TR06.Segre GraphAlgebra GraphCharacter
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
attribute [local instance] RingHom.ker_isPrime

/-- The actual selected coordinate map on real pivot parameters. -/
def projectedValues (q₀ : Fin r → TensorIndex d n)
    (σ : Fin k ↪ OutputCoordinate d n r) (z : Parameter ℝ q₀) : Fin k → ℝ :=
  fun j => realGraphValues q₀ z (σ j)

/-- The projection polynomial ring acts through the actual graph coordinates. -/
def projectionHom (q₀ : Fin r → TensorIndex d n)
    (σ : Fin k ↪ OutputCoordinate d n r) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Source q₀ :=
  MvPolynomial.aeval (fun j => graphCoordinate q₀ (σ j))

theorem differentiableAt_realGraphValues (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (c : OutputCoordinate d n r) :
    DifferentiableAt ℝ (fun y => realGraphValues q₀ y c) z := by
  cases c with
  | inl q =>
    have h := (UnramifiedDifferential.contDiff_real_pivot_polynomial
      (sumPolynomial ℝ q₀ q) 1).differentiable one_ne_zero z
    simpa only [realGraphValues,eval_sumPolynomial] using h
  | inr c =>
    rcases c with ⟨i,q⟩
    have hs : Differentiable ℝ (fun y : Parameter ℝ q₀ => summands q₀ y i) := by
      apply (differentiable_piLp (p := 2)).mpr
      intro s
      have h := (UnramifiedDifferential.contDiff_real_pivot_polynomial
        (summandPolynomial ℝ q₀ i s) 1).differentiable one_ne_zero
      simpa only [eval_summandPolynomial] using h
    have hc : DifferentiableAt ℝ (fun y : Parameter ℝ q₀ => summands q₀ y i q) z := by
      simpa only [eval_summandPolynomial] using
        (UnramifiedDifferential.contDiff_real_pivot_polynomial
          (summandPolynomial ℝ q₀ i q) 1).differentiable one_ne_zero z
    have hn : DifferentiableAt ℝ (fun y : Parameter ℝ q₀ => ‖summands q₀ y i‖) z := ((Model.hasFDerivAt_norm_actual (summands q₀ z i)
      (summands_ne_zero q₀ z hz i)).comp z (hs z).hasFDerivAt).differentiableAt
    have hi : DifferentiableAt ℝ (fun y : Parameter ℝ q₀ => (‖summands q₀ y i‖)⁻¹) z :=
      (hasDerivAt_inv (norm_ne_zero_iff.mpr (summands_ne_zero q₀ z hz i))).differentiableAt.comp z hn
    convert! hc.mul hi using 1

theorem differentiableAt_projectedValues (q₀ : Fin r → TensorIndex d n)
    (σ : Fin k ↪ OutputCoordinate d n r) (z : Parameter ℝ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0) : DifferentiableAt ℝ (projectedValues q₀ σ) z :=
  differentiableAt_pi.mpr (fun j => differentiableAt_realGraphValues q₀ z hz (σ j))

/-- Genuine real projected derivative injectivity kills every actual complex
point derivation annihilating the selected graph coordinates. The real and
imaginary components produce two actual real derivative-kernel directions. -/
theorem point_derivation_zero_of_projected_fderiv_injective
    (q₀ : Fin r → TensorIndex d n) (σ : Fin k ↪ OutputCoordinate d n r)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (projectedValues q₀ σ) z))
    (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (hbase : ∀ j, δ (graphCoordinate q₀ (σ j)) = 0) : δ = 0 := by
  have hdir (L : ℂ →ₗ[ℝ] ℝ) : direction q₀ δ L = 0 := by
    have hline : HasDerivAt (fun t : ℝ => projectedValues q₀ σ (z+t•direction q₀ δ L))
        (fun j => L (δ (graphCoordinate q₀ (σ j)))) 0 :=
      hasDerivAt_pi.mpr (fun j =>
        hasDerivAt_graphCoordinate_of_point_derivation q₀ z hz δ hmul L (σ j))
    have hp : HasDerivAt (fun t : ℝ => z+t•direction q₀ δ L) (direction q₀ δ L) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (direction q₀ δ L)).const_add z
    have hf : HasFDerivAt (projectedValues q₀ σ) (fderiv ℝ (projectedValues q₀ σ) z)
        (z+(0:ℝ)•direction q₀ δ L) := by
      simpa using (differentiableAt_projectedValues q₀ σ z hz).hasFDerivAt
    have hc := hf.comp_hasDerivAt 0 hp
    change HasDerivAt (fun t : ℝ => projectedValues q₀ σ (z+t•direction q₀ δ L))
      (fderiv ℝ (projectedValues q₀ σ) z (direction q₀ δ L)) 0 at hc
    have he := hc.unique hline
    have hv : fderiv ℝ (projectedValues q₀ σ) z (direction q₀ δ L) = 0 := by
      rw [he]
      funext j
      rw [hbase,map_zero]
      rfl
    exact hinj (by simpa only [map_zero] using hv)
  apply point_derivation_zero_of_pivot_variables q₀ z hz δ hmul
  intro c
  apply Complex.ext
  · exact congrArg (fun v : Parameter ℝ q₀ => v c) (hdir Complex.reLm)
  · exact congrArg (fun v : Parameter ℝ q₀ => v c) (hdir Complex.imLm)

/-- The actual selected projection is genuinely algebraically quasi-finite
at the actual positive-radius real point. Its derivative premise is local
geometric information to be supplied by the separate graph projection atlas. -/
theorem quasiFiniteAt_projection_of_fderiv_injective
    (q₀ : Fin r → TensorIndex d n) (σ : Fin k ↪ OutputCoordinate d n r)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (projectedValues q₀ σ) z)) :
    (projectionHom q₀ σ).toRingHom.QuasiFiniteAt (RingHom.ker (character q₀ z hz).toRingHom) := by
  exact quasiFiniteAt_aeval_of_point_derivations
    (fun j => graphCoordinate q₀ (σ j)) (character q₀ z hz)
    (fun δ hmul hbase => point_derivation_zero_of_projected_fderiv_injective
      q₀ σ z hz hinj δ hmul hbase)

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphProjectionLinear
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Arbitrary real row projections of the actual normalized-graph coordinate ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphProjection
open NLA.TR06 NLA.TR06.Segre GraphAlgebra GraphCharacter
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
attribute [local instance] RingHom.ker_isPrime

/-- Actual real row coordinates, allowing arbitrary Euclidean orthonormal
coordinate choices before selecting a finite coordinate projection. -/
def rowProjectedValues (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) (z : Parameter ℝ q₀) : Fin k → ℝ :=
  fun j => ∑ c, rows j c * realGraphValues q₀ z c

/-- The exact same real rows act by complex linear combinations of the actual
algebraic graph coordinates. -/
def rowProjectionCoordinate (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) (j : Fin k) : Source q₀ :=
  ∑ c, (rows j c : ℂ) • graphCoordinate q₀ c

def rowProjectionHom (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Source q₀ :=
  MvPolynomial.aeval (rowProjectionCoordinate q₀ rows)

@[simp] theorem character_rowProjectionCoordinate (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) (z : Parameter ℝ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (j : Fin k) :
    character q₀ z hz (rowProjectionCoordinate q₀ rows j) = (rowProjectedValues q₀ rows z j : ℂ) := by
  simp only [rowProjectionCoordinate,map_sum,map_smul,character_graphCoordinate,
    smul_eq_mul,rowProjectedValues,Complex.ofReal_sum,Complex.ofReal_mul]

/-- The true row-projected real graph is differentiable at all actual nonzero
amplitude data. -/
theorem differentiableAt_rowProjectedValues (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) (z : Parameter ℝ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0) : DifferentiableAt ℝ (rowProjectedValues q₀ rows) z := by
  apply differentiableAt_pi.mpr
  intro j
  exact DifferentiableAt.fun_sum (fun c _ =>
    (differentiableAt_realGraphValues q₀ z hz c).const_mul (rows j c))

/-- Exact real-row jets of every real-linear component of an actual complex
point derivation. -/
theorem hasDerivAt_rowProjection_of_point_derivation
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0) (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (L : ℂ →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => rowProjectedValues q₀ rows (z+t•direction q₀ δ L))
      (fun j => L (δ (rowProjectionCoordinate q₀ rows j))) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
    (hasDerivAt_graphCoordinate_of_point_derivation q₀ z hz δ hmul L c).const_mul (rows j c))
  simpa only [rowProjectedValues,rowProjectionCoordinate,map_sum,map_smul,
    smul_eq_mul,realLinearMap_ofReal_mul] using h

/-- Actual projected derivative injectivity forces zero of every genuine
complex relative point derivation, for arbitrary fixed real row maps. -/
theorem point_derivation_zero_of_rowProjected_fderiv_injective
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (rowProjectedValues q₀ rows) z))
    (δ : Source q₀ →ₗ[ℂ] ℂ)
    (hmul : ∀ a b, δ (a*b) = character q₀ z hz a * δ b + character q₀ z hz b * δ a)
    (hbase : ∀ j, δ (rowProjectionCoordinate q₀ rows j) = 0) : δ = 0 := by
  have hdir (L : ℂ →ₗ[ℝ] ℝ) : direction q₀ δ L = 0 := by
    have hline := hasDerivAt_rowProjection_of_point_derivation q₀ rows z hz δ hmul L
    have hp : HasDerivAt (fun t : ℝ => z+t•direction q₀ δ L) (direction q₀ δ L) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (direction q₀ δ L)).const_add z
    have hf : HasFDerivAt (rowProjectedValues q₀ rows) (fderiv ℝ (rowProjectedValues q₀ rows) z)
        (z+(0:ℝ)•direction q₀ δ L) := by
      simpa using (differentiableAt_rowProjectedValues q₀ rows z hz).hasFDerivAt
    have hc := hf.comp_hasDerivAt 0 hp
    change HasDerivAt (fun t : ℝ => rowProjectedValues q₀ rows (z+t•direction q₀ δ L))
      (fderiv ℝ (rowProjectedValues q₀ rows) z (direction q₀ δ L)) 0 at hc
    have he := hc.unique hline
    have hv : fderiv ℝ (rowProjectedValues q₀ rows) z (direction q₀ δ L) = 0 := by
      rw [he]
      funext j
      rw [hbase,map_zero]
      rfl
    exact hinj (by simpa only [map_zero] using hv)
  apply point_derivation_zero_of_pivot_variables q₀ z hz δ hmul
  intro c
  apply Complex.ext
  · exact congrArg (fun v : Parameter ℝ q₀ => v c) (hdir Complex.reLm)
  · exact congrArg (fun v : Parameter ℝ q₀ => v c) (hdir Complex.imLm)

/-- The actual finite-type coordinate projection is quasi-finite at its actual
real character, whenever the genuine real row-projected derivative is injective.
The derivative premise is discharged by the separate geometric projection atlas. -/
theorem quasiFiniteAt_rowProjection_of_fderiv_injective
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ)
    (z : Parameter ℝ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (rowProjectedValues q₀ rows) z)) :
    (rowProjectionHom q₀ rows).toRingHom.QuasiFiniteAt (RingHom.ker (character q₀ z hz).toRingHom) := by
  exact quasiFiniteAt_aeval_of_point_derivations
    (rowProjectionCoordinate q₀ rows) (character q₀ z hz)
    (fun δ hmul hbase => point_derivation_zero_of_rowProjected_fderiv_injective
      q₀ rows z hz hinj δ hmul hbase)

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphCharacterOrdered
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual graph characters in retained ordered-pivot and Hilbert graph coordinates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NLA.Proofs.TR06.GraphCharacter
open NLA.TR06 NLA.TR06.Segre GraphAlgebra UnramifiedDifferential
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Literal input/output coordinates of the genuine Hilbert graph ambient. -/
def ambientValues (w : NormalizedGraphAmbient d n r) : OutputCoordinate d n r → ℝ
  | Sum.inl q => w.ofLp.1 q
  | Sum.inr iq => w.ofLp.2 iq

/-- The actual character in the original ordered-pivot data interface. -/
def orderedCharacter (q₀ : Fin r → TensorIndex d n) (p : OrderedPivotData q₀)
    (hp : ∀ i, (p i).1 ≠ 0) : Source q₀ →ₐ[ℂ] ℂ :=
  character q₀ (pivotParameterEquiv q₀ p) hp

/-- No coordinate, norm, ordering or branch change is hidden in the passage
from the algebraic character to the actual Hilbert graph point. -/
theorem realGraphValues_ordered (q₀ : Fin r → TensorIndex d n) (p : OrderedPivotData q₀) :
    realGraphValues q₀ (pivotParameterEquiv q₀ p) =
      ambientValues (normalizedGraphPoint (pivotSum q₀ p) (orderedTensorFromPivotData q₀ p)) := by
  funext c
  cases c with
  | inl q => simp only [realGraphValues,sum_pivotParameterEquiv,ambientValues,normalizedGraphPoint]
  | inr iq =>
    rcases iq with ⟨i,q⟩
    simp only [realGraphValues,summands_pivotParameterEquiv,ambientValues,normalizedGraphPoint,
      normalizedTuple,orderedTensorFromPivotData]

/-- Actual character evaluation agrees with the genuine normalized graph. -/
theorem orderedCharacter_graphCoordinate (q₀ : Fin r → TensorIndex d n) (p : OrderedPivotData q₀)
    (hp : ∀ i, (p i).1 ≠ 0) (c : OutputCoordinate d n r) :
    orderedCharacter q₀ p hp (graphCoordinate q₀ c) =
      (ambientValues (normalizedGraphPoint (pivotSum q₀ p) (orderedTensorFromPivotData q₀ p)) c : ℂ) := by
  change character q₀ (pivotParameterEquiv q₀ p) hp (graphCoordinate q₀ c) = _
  rw [character_graphCoordinate,realGraphValues_ordered]

end NLA.Proofs.TR06.GraphCharacter

end
end

-- NLA.Proofs.TR06.GraphProjectionOrdered
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual row projections in the retained ordered-pivot/Hilbert graph interface.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06.GraphProjection
open NLA.TR06 NLA.TR06.Segre GraphAlgebra GraphCharacter UnramifiedDifferential
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
attribute [local instance] RingHom.ker_isPrime

/-- The exact row map on genuine original ordered-pivot normalized graph points. -/
def orderedRowValues (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) (p : OrderedPivotData q₀) : Fin k → ℝ :=
  fun j => ∑ c, rows j c *
    ambientValues (normalizedGraphPoint (pivotSum q₀ p) (orderedTensorFromPivotData q₀ p)) c

@[simp] theorem rowProjectedValues_pivotParameterEquiv (q₀ : Fin r → TensorIndex d n)
    (rows : Fin k → OutputCoordinate d n r → ℝ) (p : OrderedPivotData q₀) :
    rowProjectedValues q₀ rows (pivotParameterEquiv q₀ p) = orderedRowValues q₀ rows p := by
  funext j
  simp only [rowProjectedValues,orderedRowValues,realGraphValues_ordered]

/-- The genuine projected derivative premise transfers through the exact
continuous linear parameter equivalence, without a metric claim. -/
theorem rowProjected_fderiv_injective_of_ordered
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ)
    (p : OrderedPivotData q₀) (hp : ∀ i, (p i).1 ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (orderedRowValues q₀ rows) p)) :
    Function.Injective (fderiv ℝ (rowProjectedValues q₀ rows) (pivotParameterEquiv q₀ p)) := by
  let e := pivotParameterEquiv q₀
  have hdiff := differentiableAt_rowProjectedValues q₀ rows (e p) (by simpa [e] using hp)
  have hcomp := hdiff.hasFDerivAt.comp p e.hasFDerivAt
  have hfun : (fun p : OrderedPivotData q₀ => rowProjectedValues q₀ rows (e p)) =
      orderedRowValues q₀ rows := by
    funext p
    exact rowProjectedValues_pivotParameterEquiv q₀ rows p
  change HasFDerivAt (fun p : OrderedPivotData q₀ => rowProjectedValues q₀ rows (e p))
    ((fderiv ℝ (rowProjectedValues q₀ rows) (e p)).comp e.toContinuousLinearMap) p at hcomp
  rw [hfun] at hcomp
  have hc : Function.Injective ((fderiv ℝ (rowProjectedValues q₀ rows) (e p)).comp e.toContinuousLinearMap) := by
    rw [← hcomp.fderiv]
    exact hinj
  intro x y hxy
  apply e.symm.injective
  apply hc
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hxy

/-- Actual quasi-finiteness for the original ordered-pivot normalized graph
projection, with the genuine derivative premise reserved for the geometric atlas. -/
theorem quasiFiniteAt_orderedRowProjection_of_fderiv_injective
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ)
    (p : OrderedPivotData q₀) (hp : ∀ i, (p i).1 ≠ 0)
    (hinj : Function.Injective (fderiv ℝ (orderedRowValues q₀ rows) p)) :
    (rowProjectionHom q₀ rows).toRingHom.QuasiFiniteAt (RingHom.ker (orderedCharacter q₀ p hp).toRingHom) := by
  exact quasiFiniteAt_rowProjection_of_fderiv_injective q₀ rows (pivotParameterEquiv q₀ p)
    (by simpa using hp) (rowProjected_fderiv_injective_of_ordered q₀ rows p hp hinj)

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.ControlledProjectionDerivative
section

set_option autoImplicit false
noncomputable section
open scoped Topology NNReal
open Set Filter
namespace NLA.Proofs.TR06
open NLA.TR06.Area.Proposed

/-- A pointwise local norm comparison differentiates along actual real lines. -/
theorem fderiv_norm_le_of_local_comparison
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} {C : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hnear : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ C * ‖g y - g x‖) (v : E) :
    ‖fderiv ℝ f x v‖ ≤ C * ‖fderiv ℝ g x v‖ := by
  have hc0 : ContinuousAt (fun t : ℝ => x+t•v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hc : Tendsto (fun t : ℝ => x+t•v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using hc0.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto
    (hf.hasFDerivAt.hasLineDerivAt v |>.tendsto_slope_zero_right.norm)
    (tendsto_const_nhds.mul (hg.hasFDerivAt.hasLineDerivAt v |>.tendsto_slope_zero_right.norm))
  filter_upwards [hc.eventually hnear] with t ht
  simp only [norm_smul]
  calc
    ‖t⁻¹‖ * ‖f (x+t•v)-f x‖ ≤ ‖t⁻¹‖ * (C * ‖g (x+t•v)-g x‖) :=
      mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = C * (‖t⁻¹‖ * ‖g (x+t•v)-g x‖) := by ring

/-- An actual open Lipschitz projection-inverse witness forces the genuine
selected projection derivative to be injective on every smooth chart tangent. -/
theorem controlled_projection_chart_derivative_injective {m N : ℕ}
    {K : ℝ≥0} {S : Set (Euclid N)} (σ : Fin m ↪ Fin N)
    (c : OpenPartialHomeomorph (Euclid m) S) (u : Euclid m) (hu : u ∈ c.source)
    (hsm : DifferentiableAt ℝ (fun v => (c v).val) u)
    (hinj : Function.Injective (fderiv ℝ (fun v => (c v).val) u))
    (hctl : (c u).val ∈ ControlledProjectionSet K S σ) :
    Function.Injective (fderiv ℝ (fun v => coordProjection σ (c v).val) u) := by
  obtain ⟨b,w,hw,hbw,hLip,hπ⟩ := hctl
  have hcu : c u ∈ b.target := by
    have heq : b w = c u := Subtype.ext hbw
    rw [← heq]
    exact b.map_source hw
  have hnear : ∀ᶠ v in 𝓝 u, c v ∈ b.target :=
    (c.continuousOn.continuousAt (c.open_source.mem_nhds hu)).preimage_mem_nhds
      (b.open_target.mem_nhds hcu)
  have hnorm : ∀ᶠ v in 𝓝 u, ‖(c v).val-(c u).val‖ ≤
      (K : ℝ) * ‖coordProjection σ (c v).val-coordProjection σ (c u).val‖ := by
    filter_upwards [hnear] with v hv
    have hv' := b.symm.map_source hv
    have hu' := b.symm.map_source hcu
    have H := hLip.norm_sub_le hv' hu'
    have hpv : coordProjection σ (c v).val = b.symm (c v) := by
      simpa only [b.right_inv hv] using hπ _ hv'
    have hpu : coordProjection σ (c u).val = b.symm (c u) := by
      simpa only [b.right_inv hcu] using hπ _ hu'
    simp only [b.right_inv hv,b.right_inv hcu] at H
    rwa [← hpv,← hpu] at H
  have hdiff : DifferentiableAt ℝ (fun v => coordProjection σ (c v).val) u :=
    (coordProjectionL σ).differentiableAt.comp u hsm
  intro v w h
  apply hinj
  apply sub_eq_zero.mp
  have H := fderiv_norm_le_of_local_comparison hsm hdiff hnorm (v-w)
  have hz : fderiv ℝ (fun v => coordProjection σ (c v).val) u (v-w) = 0 := by
    simpa only [map_sub,sub_eq_zero] using h
  rw [hz,norm_zero,mul_zero] at H
  simpa only [map_sub] using norm_eq_zero.mp (le_antisymm H (norm_nonneg _))

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphQuasiFiniteRows
section

/-! Literal selected rows and the full chart-to-pivot tangent transport. -/
set_option autoImplicit false
noncomputable section
open scoped Topology BigOperators
namespace NLA.Proofs.TR06
open Set Filter NLA.TR06 NLA.TR06.Segre NLA.TR06.Area.Proposed
open GraphAlgebra GraphCharacter GraphProjection NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}

theorem normalizedPivotGraph_rows
    (σ : Fin k ↪ Fin (graphAmbientDimension d n r))
    (q : Fin r → TensorIndex d n) (p : Parameter ℝ q) :
    rowProjectedValues q (graphProjectionRows σ) p =
      (coordProjection σ (graphEuclideanEquiv d n r (normalizedPivotGraph q p))).ofLp := by
  have hdecode : graphCoordinateDecode (realGraphValues q p) = normalizedPivotGraph q p := by
    rfl
  funext j
  rw [rowProjectedValues,graphProjectionRows_apply,hdecode]

theorem chart_rowProjected_derivative_injective
    (σ : Fin k ↪ Fin (graphAmbientDimension d n r))
    (c : SmoothDecompositionChart d n r) (q : Fin r → TensorIndex d n)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (hu : u ∈ c.chart.source) (hp : ∀ i, c.summands u i (q i) ≠ 0)
    (hinj : Function.Injective (fderiv ℝ
      (fun v => coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))) u)) :
    Function.Injective (fderiv ℝ (rowProjectedValues q (graphProjectionRows σ))
      (chartGraphParameter c q u)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
  have hbranch : DifferentiableAt ℝ (branchMap c) u :=
    ((contDiffOn_branchMap c).of_le (by simp) |>.contDiffAt
      (c.chart.open_source.mem_nhds hu)).differentiableAt one_ne_zero
  have hproject : DifferentiableAt ℝ
      (fun v => coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))) u :=
    (coordProjectionL σ).differentiableAt.comp u
      ((graphEuclideanEquiv d n r).toContinuousLinearEquiv.differentiableAt.comp u hbranch)
  have hflat := (e.hasFDerivAt.comp u hproject.hasFDerivAt).fderiv
  change fderiv ℝ
      (fun v => (coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))).ofLp) u =
    e.toContinuousLinearMap.comp
      (fderiv ℝ (fun v => coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))) u) at hflat
  have hflatInj : Function.Injective (fderiv ℝ
      (fun v => (coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))).ofLp) u) := by
    rw [hflat]
    exact e.injective.comp hinj
  have hlocal : (fun v => rowProjectedValues q (graphProjectionRows σ)
      (chartGraphParameter c q v)) =ᶠ[𝓝 u]
      (fun v => (coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))).ofLp) := by
    filter_upwards [normalizedPivotGraph_chart_eventuallyEq c q u hu hp] with v hv
    rw [normalizedPivotGraph_rows,hv]
  have hamp : ∀ i, chartGraphParameter c q u ⟨i,none⟩ ≠ 0 := by
    intro i
    exact hp i
  have hcomp := ((differentiableAt_rowProjectedValues q (graphProjectionRows σ)
    (chartGraphParameter c q u) hamp).hasFDerivAt.comp u
      (chartGraphParameter_differentiableAt c q u hu hp).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => rowProjectedValues q (graphProjectionRows σ)
      (chartGraphParameter c q v)) u =
    (fderiv ℝ (rowProjectedValues q (graphProjectionRows σ))
      (chartGraphParameter c q u)).comp (fderiv ℝ (chartGraphParameter c q) u) at hcomp
  have hcomposition : Function.Injective
      ((fderiv ℝ (rowProjectedValues q (graphProjectionRows σ))
        (chartGraphParameter c q u)).comp (fderiv ℝ (chartGraphParameter c q) u)) := by
    rw [← hcomp,hlocal.fderiv_eq]
    exact hflatInj
  have hsurj := (chartGraphParameter_derivative_bijective c q u hu hp).surjective
  intro x y hxy
  obtain ⟨v,rfl⟩ := hsurj x
  obtain ⟨w,rfl⟩ := hsurj y
  exact congrArg (fderiv ℝ (chartGraphParameter c q) u) (hcomposition hxy)

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphQuasiFiniteControlled
section

/-! Actual controlled graph points give genuine algebraic quasi-finite
characters for the exact selected real rows. -/
set_option autoImplicit false
noncomputable section
open scoped Topology BigOperators NNReal
namespace NLA.Proofs.TR06
open Set Filter NLA.TR06 NLA.TR06.Segre NLA.TR06.Area.Proposed
open GraphAlgebra GraphCharacter GraphProjection NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
attribute [local instance] RingHom.ker_isPrime

/-- The actual open projection-inverse witness controls the tangent of any
whole-graph smooth chart, in the ambient Hilbert product's Euclidean coordinates. -/
theorem controlled_normalizedGraph_chart_derivative_injective
    {K : ℝ≥0} (σ : Fin k ↪ Fin (graphAmbientDimension d n r))
    (e : OpenPartialHomeomorph (Euclid k) (normalizedAnnularGraph d n r))
    (u : Euclid k) (hu : u ∈ e.source)
    (hsm : DifferentiableAt ℝ (fun v => (e v).val) u)
    (hinj : Function.Injective (fderiv ℝ (fun v => (e v).val) u))
    (hctl : graphEuclideanEquiv d n r (e u).val ∈
      ControlledProjectionSet K (euclideanNormalizedGraph d n r) σ) :
    Function.Injective (fderiv ℝ
      (fun v => coordProjection σ (graphEuclideanEquiv d n r (e v).val)) u) := by
  let c := e.transHomeomorph (graphSetHomeomorph d n r)
  have hce : DifferentiableAt ℝ (fun v => (c v).val) u :=
    (graphEuclideanEquiv d n r).toContinuousLinearEquiv.differentiableAt.comp u hsm
  have hcj : Function.Injective (fderiv ℝ (fun v => (c v).val) u) := by
    have hchain := ((graphEuclideanEquiv d n r).toContinuousLinearEquiv.hasFDerivAt.comp u
      hsm.hasFDerivAt).fderiv
    change fderiv ℝ (fun v => (c v).val) u =
      (graphEuclideanEquiv d n r).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fun v => (e v).val) u) at hchain
    rw [hchain]
    exact (graphEuclideanEquiv d n r).injective.comp hinj
  exact controlled_projection_chart_derivative_injective σ c u hu hce hcj hctl

/-- Every actual controlled point has nonzero genuine pivot data whose exact
normalized graph point is that point and whose actual row map is quasi-finite.
No finite-fiber or algebraic regularity premise is assumed. -/
theorem controlled_normalizedGraph_exists_quasiFinite_character
    (hd : 0 < d) {K : ℝ≥0}
    (σ : Fin (expectedDimension d n r) ↪ Fin (graphAmbientDimension d n r))
    (z : normalizedAnnularGraph d n r)
    (hctl : graphEuclideanEquiv d n r z.val ∈
      ControlledProjectionSet K (euclideanNormalizedGraph d n r) σ) :
    ∃ (q : Fin r → TensorIndex d n) (p : Parameter ℝ q)
      (hp : ∀ i, p ⟨i,none⟩ ≠ 0),
      normalizedPivotGraph q p = z.val ∧
      Function.Injective (fderiv ℝ (rowProjectedValues q (graphProjectionRows σ)) p) ∧
      (rowProjectionHom q (graphProjectionRows σ)).toRingHom.QuasiFiniteAt
        (RingHom.ker (character q p hp).toRingHom) := by
  classical
  obtain ⟨e,u,hu,he,hsm,_hinput,hfull,c,hsub,hformula⟩ :=
    exists_normalizedGraph_chart hd z
  have hdiff : DifferentiableAt ℝ (fun v => (e v).val) u :=
    ((hsm.of_le (by simp)).contDiffAt (e.open_source.mem_nhds hu)).differentiableAt one_ne_zero
  have hproj := controlled_normalizedGraph_chart_derivative_injective σ e u hu hdiff
    (hfull u hu) (by simpa only [he] using hctl)
  have hlocal : (fun v => (e v).val) =ᶠ[𝓝 u] branchMap c := by
    filter_upwards [e.open_source.mem_nhds hu] with v hv
    exact hformula v hv
  have hrowslocal :
      (fun v => coordProjection σ (graphEuclideanEquiv d n r (e v).val)) =ᶠ[𝓝 u]
      (fun v => coordProjection σ (graphEuclideanEquiv d n r (branchMap c v))) :=
    hlocal.mono (fun _ h => congrArg (fun a => coordProjection σ (graphEuclideanEquiv d n r a)) h)
  rw [hrowslocal.fderiv_eq] at hproj
  have hpivot : ∀ i, ∃ q : TensorIndex d n, c.summands u i q ≠ 0 := by
    intro i
    by_contra! h
    exact ((c.decomposes u (hsub hu)).1 i).1 (by ext q; exact h q)
  choose q hpivot using hpivot
  let p := chartGraphParameter c q u
  have hp : ∀ i, p ⟨i,none⟩ ≠ 0 := fun i => hpivot i
  have hpinj := chart_rowProjected_derivative_injective σ c q u (hsub hu) hpivot hproj
  refine ⟨q,p,hp,?_,hpinj,quasiFiniteAt_rowProjection_of_fderiv_injective q
    (graphProjectionRows σ) p hp hpinj⟩
  have hparam := (normalizedPivotGraph_chart_eventuallyEq c q u (hsub hu) hpivot).self_of_nhds
  exact hparam.trans ((hformula u hu).symm.trans (congrArg Subtype.val he))

end NLA.Proofs.TR06

end
end

-- NLA.TR06.QuasiFiniteCharactersDefinitions
section
/-
Proposed bounded algebraic statements, before implementation or independent approval.
No theorem asserting these propositions is declared here.
Formalization: George Stepaniants, Department of Computing and Mathematical
Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Function Set TopologicalSpace

universe u v w

namespace NLA.TR06.Proposed

/-- The actual prime kernel of a field-valued character. -/
def characterPrime {R : Type u} {S : Type v} {K : Type w}
    [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K]
    (f : S →ₐ[R] K) : PrimeSpectrum S :=
  ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩

/-- Local character restriction is injective wherever the denominator is nonzero.
Surjectivity of the away map is sufficient; no injectivity assertion is omitted
from a Zariski Main input, whose bijectivity supplies this weaker premise. -/
def AwayCharacterRestrictionStatement : Prop :=
  ∀ (R : Type u) (S : Type v) (K : Type w) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] (A : Subalgebra R S) (r : A),
    Surjective (Localization.awayMap A.val.toRingHom r) →
    Set.InjOn (fun f : S →ₐ[R] K => f.comp A.val) {f | f r.val ≠ 0}

/-- Uniformly many field-valued characters at quasi-finite source primes.
The bound is chosen before the R-algebra action on the fixed target field K.
The set q is a finite subset, so infinite-cardinality conventions play no role. -/
def UniformQuasiFiniteCharacterBoundStatement : Prop :=
  ∀ (R : Type u) (S : Type v) (K : Type w) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra.FiniteType R S]
    [NoetherianSpace (PrimeSpectrum S)],
  ∃ B : ℕ, ∀ aK : Algebra R K, letI := aK;
    ∀ q : Finset (S →ₐ[R] K),
      (∀ f ∈ q, Algebra.QuasiFiniteAt R (characterPrime f).asIdeal) → q.card ≤ B




end NLA.TR06.Proposed

end
end

-- NLA.TR06.AlgebraFiber
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
namespace NLA.TR06

variable {R A K : Type*} [CommRing R] [CommRing A] [Field K]
  [Algebra R A] [Algebra R K] {N : ℕ}

/-- Evaluation on a spanning family embeds the space of R-linear maps into
K^N, even when the original R-module is not free. -/
def generatorEvaluation (g : Fin N → A) : (A →ₗ[R] K) →ₗ[K] (Fin N → K) where
  toFun h j := h (g j)
  map_add' h₁ h₂ := by ext j; rfl
  map_smul' c h := by ext j; rfl

theorem generatorEvaluation_injective (g : Fin N → A)
    (hg : Submodule.span R (Set.range g) = ⊤) :
    Function.Injective (generatorEvaluation (R := R) (K := K) g) := by
  intro h₁ h₂ heq
  exact LinearMap.ext_on_range hg (fun j => congrFun heq j)

/-- Uniform finite-subset character bound from a finite module generating
family. No freeness of A over R, finite field extension, or geometric fiber
identification is assumed. The R-algebra action on K may vary between uses. -/
theorem card_algHom_finset_le_of_span_eq_top (g : Fin N → A)
    (hg : Submodule.span R (Set.range g) = ⊤) (q : Finset (A →ₐ[R] K)) :
    q.card ≤ N := by
  classical
  have hind := (linearIndependent_algHom_toLinearMap R A K).comp
    (fun h : q => h.val) Subtype.val_injective
  have hev := hind.map' (generatorEvaluation (R := R) (K := K) g)
    (LinearMap.ker_eq_bot.mpr (generatorEvaluation_injective (R := R) (K := K) g hg))
  have hcard := hev.fintype_card_le_finrank
  simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hcard

end NLA.TR06

end
end

-- NLA.TR06.QuasiFiniteCharacters
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.

Exact intermediate statements were independently reviewed before implementation.
This bounds algebraic characters, not yet the normalized tensor graph fibers.
-/

set_option autoImplicit false
noncomputable section
open Function Set TopologicalSpace

namespace NLA.TR06.Proposed

/-- A character on an away localization is determined by its restriction to the
finite envelope whenever its denominator value is nonzero. -/
theorem away_character_restriction : AwayCharacterRestrictionStatement := by
  intro R S K _ _ _ _ _ A r hsurj f hf g _hg hfg
  ext s
  obtain ⟨b, n, hb⟩ := Localization.awayMap_surjective_iff.mp hsurj s
  change b.val = r.val ^ n * s at hb
  have hr : f r.val = g r.val := congrArg (fun h : A →ₐ[R] K => h r) hfg
  have hbg : f b.val = g b.val := congrArg (fun h : A →ₐ[R] K => h b) hfg
  have hmul : (f r.val)^n * f s = (f r.val)^n * g s := by
    calc
      _ = f b.val := by rw [hb, map_mul, map_pow]
      _ = g b.val := hbg
      _ = _ := by rw [hb, map_mul, map_pow, ← hr]
  exact mul_left_cancel₀ (pow_ne_zero n hf) hmul

/-- Finite-type source characters at quasi-finite primes have a single finite
bound independent of the target field's R-algebra action. -/
theorem uniform_quasiFinite_character_bound : UniformQuasiFiniteCharacterBoundStatement := by
  classical
  intro R S K _ _ _ _ _ _
  let Q : Set (PrimeSpectrum S) := {p | Algebra.QuasiFiniteAt R p.asIdeal}
  have hexists (p : Q) : ∃ A : Subalgebra R S, A.toSubmodule.FG ∧ ∃ r : A,
      r.val ∉ p.val.asIdeal ∧ Function.Bijective (Localization.awayMap A.val.toRingHom r) := by
    let : Algebra.QuasiFiniteAt R p.val.asIdeal := p.property
    exact Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective p.val.asIdeal
  choose A hA r hr hbij using hexists
  let U : Q → Set (PrimeSpectrum S) := fun p => PrimeSpectrum.basicOpen (r p).val
  obtain ⟨I, hI⟩ := (NoetherianSpace.isCompact Q).elim_finite_subcover U
    (fun _ => PrimeSpectrum.isOpen_basicOpen) (by
      intro p hp
      refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr (hr ⟨p, hp⟩))
  have hgen (p : Q) : ∃ n : ℕ, ∃ g : Fin n → A p,
      Submodule.span R (Set.range g) = ⊤ := by
    let : Module.Finite R (A p) := ⟨(Submodule.fg_top (A p).toSubmodule).mpr (hA p)⟩
    exact Module.Finite.exists_fin
  choose n gen hgen using hgen
  refine ⟨∑ p ∈ I, n p, ?_⟩
  intro aK
  let := aK
  intro q hq
  let t : Q → Finset (S →ₐ[R] K) := fun p => q.filter (fun f => f (r p).val ≠ 0)
  have htcard (p : Q) : (t p).card ≤ n p := by
    have hinj : Set.InjOn (fun f : S →ₐ[R] K => f.comp (A p).val) (↑(t p) : Set (S →ₐ[R] K)) :=
      (away_character_restriction R S K (A p) (r p) (hbij p).surjective).mono
        (fun f hf => (Finset.mem_filter.mp hf).2)
    rw [← Finset.card_image_of_injOn hinj]
    exact NLA.TR06.card_algHom_finset_le_of_span_eq_top (gen p) (hgen p) _
  have hcover : q ⊆ I.biUnion t := by
    intro f hf
    have hker : characterPrime f ∈ Q := hq f hf
    obtain ⟨p, hp, hU⟩ := mem_iUnion₂.mp (hI hker)
    have hnonzero : f (r p).val ≠ 0 := by
      have H := (PrimeSpectrum.mem_basicOpen (r p).val (characterPrime f)).mp hU
      change (r p).val ∉ RingHom.ker f.toRingHom at H
      exact fun hz => H (RingHom.mem_ker.mpr hz)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hf, hnonzero⟩⟩
  calc
    q.card ≤ (I.biUnion t).card := Finset.card_le_card hcover
    _ ≤ ∑ p ∈ I, (t p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ I, n p := Finset.sum_le_sum fun p _ => htcard p


end NLA.TR06.Proposed

end
end

-- NLA.Proofs.TR06.GraphProjectionCharacterBound
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
A single actual character bound for each fixed normalized-graph row projection.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace NLA.Proofs.TR06.GraphProjection
attribute [local instance] RingHom.ker_isPrime

/-- The retained uniform algebraic character bound, with the varying target
base action explicitly constructed from the actual projected coordinate value. -/
theorem exists_uniform_aeval_character_finset_bound
    {S : Type*} [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    {k : ℕ} (f : Fin k → S) :
    ∃ B : ℕ, ∀ (x : Fin k → ℂ) (q : Finset (S →ₐ[ℂ] ℂ)),
      (∀ χ ∈ q, ∀ j, χ (f j) = x j) →
      (∀ χ ∈ q, (MvPolynomial.aeval f : MvPolynomial (Fin k) ℂ →ₐ[ℂ] S).toRingHom.QuasiFiniteAt
        (RingHom.ker χ.toRingHom)) → q.card ≤ B := by
  classical
  let R := MvPolynomial (Fin k) ℂ
  let φ : R →ₐ[ℂ] S := MvPolynomial.aeval f
  let : Algebra R S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  let : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  obtain ⟨B,hB⟩ := NLA.TR06.Proposed.uniform_quasiFinite_character_bound R S ℂ
  refine ⟨B,?_⟩
  intro x q hval hqf
  let ψ : R →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  let aK : Algebra R ℂ := ψ.toRingHom.toAlgebra
  let : Algebra R ℂ := aK
  have hcomm (χ : {χ // χ ∈ q}) (P : R) : χ.val (φ P) = ψ P := by
    have hEq : χ.val.comp φ = ψ := by
      ext j
      simpa only [φ,ψ,AlgHom.comp_apply,MvPolynomial.aeval_X] using hval χ.val χ.property j
    exact AlgHom.congr_fun hEq P
  let lift : {χ // χ ∈ q} → (S →ₐ[R] ℂ) := fun χ =>
    { χ.val.toRingHom with commutes' := fun P => hcomm χ P }
  have hinj : Function.Injective lift := by
    intro χ χ' h
    apply Subtype.ext
    ext a
    exact AlgHom.congr_fun h a
  let qR : Finset (S →ₐ[R] ℂ) := q.attach.image lift
  have hqR : ∀ χ ∈ qR, Algebra.QuasiFiniteAt R (NLA.TR06.Proposed.characterPrime χ).asIdeal := by
    intro χ hχ
    obtain ⟨χ',_hχ',rfl⟩ := Finset.mem_image.mp hχ
    exact hqf χ'.val χ'.property
  have hc : qR.card = q.card := by
    dsimp only [qR]
    rw [Finset.card_image_of_injective _ hinj,Finset.card_attach]
  rw [← hc]
  exact hB aK qR hqR

/-- Arbitrary finite indexed injective character assignments have the same
bound; no cardinality convention for infinite sets is used. -/
theorem exists_uniform_aeval_character_family_bound
    {S : Type*} [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    {k : ℕ} (f : Fin k → S) :
    ∃ B : ℕ, ∀ (x : Fin k → ℂ) (ι : Type*) [Fintype ι]
      (χ : ι → S →ₐ[ℂ] ℂ), Function.Injective χ →
      (∀ i j, χ i (f j) = x j) →
      (∀ i, (MvPolynomial.aeval f : MvPolynomial (Fin k) ℂ →ₐ[ℂ] S).toRingHom.QuasiFiniteAt
        (RingHom.ker (χ i).toRingHom)) → Fintype.card ι ≤ B := by
  classical
  obtain ⟨B,hB⟩ := exists_uniform_aeval_character_finset_bound f
  refine ⟨B,?_⟩
  intro x ι _ χ hinj hval hqf
  have h := hB x (Finset.univ.image χ)
    (by intro a ha; obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp ha; exact hval i)
    (by intro a ha; obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp ha; exact hqf i)
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ] using h

open NLA.TR06 NLA.TR06.Segre GraphAlgebra

/-- For each actual pivot pattern and fixed real row map, one bound works for
every projected real value and every finite injective family of actual complex
source characters at quasi-finite kernels. -/
theorem exists_uniform_row_character_family_bound
    {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ) :
    ∃ B : ℕ, ∀ (x : Fin k → ℝ) (ι : Type*) [Fintype ι]
      (χ : ι → Source q₀ →ₐ[ℂ] ℂ), Function.Injective χ →
      (∀ i j, χ i (rowProjectionCoordinate q₀ rows j) = (x j : ℂ)) →
      (∀ i, (rowProjectionHom q₀ rows).toRingHom.QuasiFiniteAt
        (RingHom.ker (χ i).toRingHom)) → Fintype.card ι ≤ B := by
  obtain ⟨B,hB⟩ := exists_uniform_aeval_character_family_bound (rowProjectionCoordinate q₀ rows)
  exact ⟨B,fun x ι _ χ hi hv hq => hB (fun j => (x j : ℂ)) ι χ hi hv hq⟩

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.GraphProjectionOrderedBound
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Uniform bounds for finite families of actual ordered-pivot normalized graph points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
noncomputable section
namespace NLA.Proofs.TR06.GraphProjection
open NLA.TR06 NLA.TR06.Segre GraphAlgebra GraphCharacter
variable {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}

/-- Literal input and output coordinates separate the genuine Hilbert graph ambient. -/
theorem ambientValues_injective :
    Function.Injective (@ambientValues d n r) := by
  intro z w h
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · apply (WithLp.ext_iff 2).2
    funext q
    exact congrFun h (Sum.inl q)
  · apply (WithLp.ext_iff 2).2
    funext iq
    exact congrFun h (Sum.inr iq)

/-- One bound works for all finite families of distinct actual graph points in
one fixed pivot pattern and one fixed row-projection fiber. Genuine derivative
injectivity is the local hypothesis supplied by the separate geometric atlas. -/
theorem exists_uniform_ordered_graph_family_bound
    (q₀ : Fin r → TensorIndex d n) (rows : Fin k → OutputCoordinate d n r → ℝ) :
    ∃ B : ℕ, ∀ (x : Fin k → ℝ) (ι : Type*) [Fintype ι]
      (p : ι → OrderedPivotData q₀) (hp : ∀ a i, (p a i).1 ≠ 0),
      Function.Injective (fun a =>
        normalizedGraphPoint (pivotSum q₀ (p a)) (orderedTensorFromPivotData q₀ (p a))) →
      (∀ a, orderedRowValues q₀ rows (p a) = x) →
      (∀ a, Function.Injective (fderiv ℝ (orderedRowValues q₀ rows) (p a))) →
      Fintype.card ι ≤ B := by
  obtain ⟨B,hB⟩ := exists_uniform_row_character_family_bound q₀ rows
  refine ⟨B,?_⟩
  intro x ι _ p hp hpoints hval hderiv
  let χ : ι → Source q₀ →ₐ[ℂ] ℂ := fun a => orderedCharacter q₀ (p a) (hp a)
  have hinj : Function.Injective χ := by
    intro a b hab
    apply hpoints
    apply ambientValues_injective
    funext c
    have hc := congrArg (fun f : Source q₀ →ₐ[ℂ] ℂ => f (graphCoordinate q₀ c)) hab
    change orderedCharacter q₀ (p a) (hp a) (graphCoordinate q₀ c) =
      orderedCharacter q₀ (p b) (hp b) (graphCoordinate q₀ c) at hc
    rw [orderedCharacter_graphCoordinate,orderedCharacter_graphCoordinate] at hc
    exact Complex.ofReal_injective hc
  apply hB x ι χ hinj
  · intro a j
    have H := character_rowProjectionCoordinate q₀ rows
      (UnramifiedDifferential.pivotParameterEquiv q₀ (p a)) (by simpa using hp a) j
    simpa only [χ,orderedCharacter,rowProjectedValues_pivotParameterEquiv,hval a] using H
  · intro a
    exact quasiFiniteAt_orderedRowProjection_of_fderiv_injective q₀ rows (p a) (hp a) (hderiv a)

end NLA.Proofs.TR06.GraphProjection

end
end

-- NLA.Proofs.TR06.FiniteUnionFiberBounds
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06

/-- Finite coordinate-chart families combine uniform finite-subset fiber bounds.
The index assignment may depend on the actual point; no global chosen sheet
or uniqueness of its chart representation is required. -/
theorem finite_union_finite_subset_bound {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : Set α) (P : ι → α → Prop) (B : ι → ℕ)
    (hcover : ∀ z ∈ S, ∃ i, P i z)
    (hbound : ∀ i (q : Finset α), (↑q : Set α) ⊆ {z | z ∈ S ∧ P i z} → q.card ≤ B i)
    (q : Finset α) (hq : (↑q : Set α) ⊆ S) : q.card ≤ ∑ i, B i := by
  classical
  by_cases hι : Nonempty ι
  swap
  · have hqempty : q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro z hz
      obtain ⟨i,_⟩ := hcover z (hq hz)
      exact hι ⟨i⟩)
    simp [hqempty]
  choose index hi using fun z : S => hcover z.val z.property
  let classify : α → ι := fun z => if hz : z ∈ S then index ⟨z,hz⟩ else Classical.choice hι
  have hsum : q.card = ∑ i, (q.filter (fun z => classify z = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  apply hbound i
  intro z hz
  obtain ⟨hzq,hzi⟩ := Finset.mem_filter.mp hz
  have hzS := hq hzq
  refine ⟨hzS,?_⟩
  have heq : classify z = index ⟨z,hzS⟩ := dif_pos hzS
  rw [heq] at hzi
  rw [← hzi]
  exact hi ⟨z,hzS⟩

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphFiniteFibers
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators NNReal
namespace NLA.Proofs.TR06
open Set NLA.TR06 NLA.TR06.Segre NLA.TR06.Area.Proposed
open GraphAlgebra GraphCharacter GraphProjection
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
attribute [local instance] RingHom.ker_isPrime

theorem normalizedPivotGraph_ambientValues (q : Fin r → TensorIndex d n)
    (p : Parameter ℝ q) : ambientValues (normalizedPivotGraph q p) = realGraphValues q p := by
  funext c
  cases c with
  | inl q => rfl
  | inr iq => rfl

/-- Every controlled projection fiber has a bound independent of its base
point. The finite pivot family covers all actual ordered graph branches. -/
theorem normalizedGraph_controlled_finite_subset_bound (hd : 0 < d)
    (K : ℝ≥0)
    (σ : Fin (expectedDimension d n r) ↪ Fin (graphAmbientDimension d n r)) :
    ∃ B : ℕ, ∀ x (q : Finset (Euclid (graphAmbientDimension d n r))),
      (↑q : Set _) ⊆ {z | z ∈ ControlledProjectionSet K (euclideanNormalizedGraph d n r) σ ∧
        coordProjection σ z = x} → q.card ≤ B := by
  classical
  let Q := Fin r → TensorIndex d n
  choose B hB using fun q₀ : Q => exists_uniform_row_character_family_bound q₀ (graphProjectionRows σ)
  refine ⟨∑ q₀, B q₀,?_⟩
  intro x q hq
  let S := {z | z ∈ ControlledProjectionSet K (euclideanNormalizedGraph d n r) σ ∧
    coordProjection σ z = x}
  let P : Q → Euclid (graphAmbientDimension d n r) → Prop := fun q₀ z =>
    ∃ (p : Parameter ℝ q₀) (hp : ∀ i, p ⟨i,none⟩ ≠ 0),
      graphEuclideanEquiv d n r (normalizedPivotGraph q₀ p) = z ∧
      (rowProjectionHom q₀ (graphProjectionRows σ)).toRingHom.QuasiFiniteAt
        (RingHom.ker (character q₀ p hp).toRingHom)
  have hcover : ∀ z ∈ S, ∃ q₀, P q₀ z := by
    intro z hz
    have hzgraph : z ∈ euclideanNormalizedGraph d n r := by
      obtain ⟨b,u,hu,hbu,_⟩ := hz.1
      rw [← hbu]
      exact (b u).property
    obtain ⟨w,hw,hew⟩ := hzgraph
    obtain ⟨q₀,p,hp,hpoint,_hderiv,hqf⟩ :=
      controlled_normalizedGraph_exists_quasiFinite_character hd σ ⟨w,hw⟩
        (by simpa only [hew] using hz.1)
    exact ⟨q₀,p,hp,(congrArg (graphEuclideanEquiv d n r) hpoint).trans hew,hqf⟩
  apply finite_union_finite_subset_bound S P B hcover ?_ q hq
  intro q₀ t ht
  choose p hp hpoint hqf using fun a : t => (ht a.property).2
  let χ : t → Source q₀ →ₐ[ℂ] ℂ := fun a => character q₀ (p a) (hp a)
  have hinj : Function.Injective χ := by
    intro a b hab
    apply Subtype.ext
    rw [← hpoint a,← hpoint b]
    congr 1
    apply ambientValues_injective
    funext c
    have H := congrArg (fun f : Source q₀ →ₐ[ℂ] ℂ => f (graphCoordinate q₀ c)) hab
    change character q₀ (p a) (hp a) (graphCoordinate q₀ c) =
      character q₀ (p b) (hp b) (graphCoordinate q₀ c) at H
    rw [character_graphCoordinate,character_graphCoordinate] at H
    rw [normalizedPivotGraph_ambientValues,normalizedPivotGraph_ambientValues]
    exact Complex.ofReal_injective H
  have hval : ∀ a j, χ a (rowProjectionCoordinate q₀ (graphProjectionRows σ) j) = (x j : ℂ) := by
    intro a j
    change character q₀ (p a) (hp a) (rowProjectionCoordinate q₀ (graphProjectionRows σ) j) = _
    rw [character_rowProjectionCoordinate,normalizedPivotGraph_rows,hpoint a,(ht a.property).1.2]
  have H := hB q₀ x.ofLp t χ hinj hval hqf
  simpa only [Fintype.card_coe] using H

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphBounded
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.Proofs.TR06
open Set NLA.TR06 NLA.TR06.Area.Proposed

/-- The norm of every ordered tuple of individually normalized nonzero tensors
is exactly sqrt(r), independent of decomposition conditioning. -/
theorem normalizedTuple_norm_sq {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (a : Fin r → Tensor ℝ d n) (ha : ∀ i, a i ≠ 0) :
    ‖normalizedTuple a‖^2 = (r : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ iq : Fin r × TensorIndex d n, (a iq.1 iq.2 / ‖a iq.1‖)^2 = _
  rw [Fintype.sum_prod_type]
  have hi (i : Fin r) : (∑ q, (a i q / ‖a i‖)^2) = (1 : ℝ) := by
    simp_rw [div_pow,← Finset.sum_div]
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha i)))
  simp_rw [hi]
  simp

theorem normalizedAnnularGraph_norm_lt {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    {z : NormalizedGraphAmbient d n r} (hz : z ∈ normalizedAnnularGraph d n r) :
    ‖z‖ < 4 + (r : ℝ) := by
  obtain ⟨_,_,hz3,a,ha,hout⟩ := hz
  have hs := WithLp.prod_norm_sq_eq_of_L2 z
  change ‖z‖^2 = ‖z.ofLp.1‖^2+‖z.ofLp.2‖^2 at hs
  rw [hout,normalizedTuple_norm_sq a (fun i => (ha.1 i).1)] at hs
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hz0 := norm_nonneg z.ofLp.1
  have hz0' := norm_nonneg z
  nlinarith

theorem euclideanNormalizedGraph_bounded {d : ℕ} {n : Fin d → ℕ} {r : ℕ} :
    Bornology.IsBounded (euclideanNormalizedGraph d n r) := by
  apply Metric.isBounded_iff_subset_ball (0 : Euclid (graphAmbientDimension d n r)) |>.mpr
  refine ⟨4+(r:ℝ),?_⟩
  rintro z ⟨w,hw,rfl⟩
  rw [Metric.mem_ball,dist_zero_right,(graphEuclideanEquiv d n r).norm_map]
  exact normalizedAnnularGraph_norm_lt hw

end NLA.Proofs.TR06

end
end

-- NLA.TR06.FiniteVolume
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.

Supporting bounded-volume statements A/B were independently reviewed before
implementation; evidence/finite-volume-preproof-review.json records that review.
These hypotheses are not hypotheses of the frozen TR-06 final theorems.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal
open MeasureTheory Set Function

namespace NLA.TR06.Area

section Overlap
variable {E : Type*} [MeasurableSpace E]
  (μ : Measure E) {V : Set E} {t : ℕ → Set E} {B : ℕ}

/-- Finite overlap controls the sum of the measures, even for a nonmeasurable
containing set V. Measurability is needed only for the individual pieces. -/
theorem sum_measure_le_of_bounded_overlap
    (ht : ∀ j, MeasurableSet (t j)) (hV : ∀ j, t j ⊆ V)
    (hB : ∀ x, (∑' j, (t j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ B) :
    (∑' j, μ (t j)) ≤ (B : ℝ≥0∞) * μ V := by
  classical
  calc
    (∑' j, μ (t j)) = ∫⁻ x, ∑' j, (t j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_tsum (fun j => (measurable_const.indicator (ht j)).aemeasurable)]
      simp only [lintegral_indicator_const (ht _), one_mul]
    _ ≤ ∫⁻ x, V.indicator (fun _ => (B : ℝ≥0∞)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ V
      · simpa only [indicator_of_mem hx] using hB x
      · have hxj : ∀ j, x ∉ t j := fun j h => hx (hV j h)
        simp only [indicator_of_notMem hx, indicator_of_notMem (hxj _), tsum_zero, le_refl]
    _ ≤ (B : ℝ≥0∞) * μ V := lintegral_indicator_const_le V B

end Overlap

section Volume
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {V : Set E} {t : ℕ → Set E} {f : ℕ → E → F} {K : ℝ≥0} {B : ℕ}

/-- Statement A: a countable uniformly Lipschitz cover with uniformly bounded
base overlap has finite Euclidean Hausdorff volume, with an explicit bound.
No image-measurability hypothesis is used. -/
theorem finite_volume_of_bounded_overlap
    (hVfinite : volume V < ⊤)
    (ht : ∀ j, MeasurableSet (t j)) (hV : ∀ j, t j ⊆ V)
    (hf : ∀ j, LipschitzOnWith K (f j) (t j))
    (hB : ∀ x, (∑' j, (t j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ B) :
    (μHE[Module.finrank ℝ E] : Measure F) (⋃ j, f j '' t j) ≤
        (K : ℝ≥0∞) ^ Module.finrank ℝ E * (B : ℝ≥0∞) * volume V ∧
    (μHE[Module.finrank ℝ E] : Measure F) (⋃ j, f j '' t j) < ⊤ := by
  have hbound : (μHE[Module.finrank ℝ E] : Measure F) (⋃ j, f j '' t j) ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ E * (B : ℝ≥0∞) * volume V := by
    calc
      _ ≤ ∑' j, (μHE[Module.finrank ℝ E] : Measure F) (f j '' t j) := measure_iUnion_le _
      _ ≤ ∑' j, (K : ℝ≥0∞) ^ Module.finrank ℝ E * volume (t j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
          euclidean_image_le_of_lipschitzOn (hf j) (Module.finrank ℝ E)
      _ = (K : ℝ≥0∞) ^ Module.finrank ℝ E * ∑' j, volume (t j) :=
        ENNReal.tsum_mul_left
      _ ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * ((B : ℝ≥0∞) * volume V) :=
by
        gcongr
        exact sum_measure_le_of_bounded_overlap volume ht hV hB
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨hbound, hbound.trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (ENNReal.natCast_lt_top B)) hVfinite

end Volume

section Fibers
variable {E F : Type*} {π : F → E} {S : Set F}
  {t : ℕ → Set E} {f : ℕ → E → F} {B : ℕ}

/-- Statement B: disjoint inverse branches transfer a uniform finite-subset
fiber bound to the base-overlap bound needed in Statement A. -/
theorem bounded_overlap_of_fiber_bound
    (hπ : ∀ j, ∀ x ∈ t j, π (f j x) = x)
    (hdisj : Pairwise (Disjoint on fun j => f j '' t j))
    (hS : ∀ j, f j '' t j ⊆ S)
    (hB : ∀ x (q : Finset F), (↑q : Set F) ⊆ {z | z ∈ S ∧ π z = x} → q.card ≤ B) :
    ∀ x, (∑' j, (t j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ B := by
  classical
  intro x
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun q => ?_
  let a := q.filter (fun j => x ∈ t j)
  have hainj : Set.InjOn (fun j => f j x) (↑a : Set ℕ) := by
    intro i hi j hj heq
    by_contra hij
    exact Set.disjoint_left.mp (hdisj hij) ⟨x, (Finset.mem_filter.mp hi).2, rfl⟩
      ⟨x, (Finset.mem_filter.mp hj).2, heq.symm⟩
  have haB : a.card ≤ B := by
    rw [← Finset.card_image_of_injOn hainj]
    apply hB x (a.image (fun j => f j x))
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hS j ⟨x, (Finset.mem_filter.mp hj).2, rfl⟩,
      hπ j x (Finset.mem_filter.mp hj).2⟩
  calc
    (∑ j ∈ q, (t j).indicator (fun _ => (1 : ℝ≥0∞)) x) = (a.card : ℝ≥0∞) := by
      simp only [a, indicator_apply, Finset.sum_boole]
    _ ≤ (B : ℝ≥0∞) := by exact_mod_cast haB

end Fibers


end NLA.TR06.Area

end
end

-- NLA.Proofs.TR06.ControlledProjectionVolume
section

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology Function
open MeasureTheory Set Function
namespace NLA.Proofs.TR06
open NLA.TR06.Area NLA.TR06.Area.Proposed

/-- A bounded genuine smooth graph has finite intrinsic Hausdorff volume once
its controlled coordinate-projection fibers have uniform finite-subset bounds. -/
theorem finite_volume_of_controlled_projection_fibers {m N : ℕ} {S : Set (Euclid N)}
    (hm : m ≤ N) (hS : HasSmoothEmbeddedCharts m S) (hbounded : Bornology.IsBounded S)
    (hbound : ∀ K : ℝ≥0, ∀ σ : Fin m ↪ Fin N, ∃ B : ℕ,
      ∀ x (q : Finset (Euclid N)),
        (↑q : Set (Euclid N)) ⊆ {z | z ∈ ControlledProjectionSet K S σ ∧
          coordProjection σ z = x} → q.card ≤ B) :
    (μHE[m] : Measure (Euclid N)) S < ⊤ := by
  classical
  obtain ⟨K,t,f,_hK,ht,hLip,hπ,hctl,hdisj,hcover⟩ :=
    uniform_controlled_projection_atlas m N S hm hS
  have hfinite (σ : Fin m ↪ Fin N) :
      (μHE[m] : Measure (Euclid N)) (⋃ j, f σ j '' t σ j) < ⊤ := by
    obtain ⟨B,hB⟩ := hbound K σ
    have hdisj' : Pairwise (Disjoint on fun j => f σ j '' t σ j) := by
      intro i j hij
      exact hdisj (show (σ,i) ≠ (σ,j) from fun h => hij (congrArg Prod.snd h))
    have hover := bounded_overlap_of_fiber_bound (hπ σ) hdisj' (hctl σ) hB
    let V := coordProjection σ '' S
    have hV : ∀ j, t σ j ⊆ V := by
      intro j x hx
      refine ⟨f σ j x,?_,hπ σ j x hx⟩
      obtain ⟨b,u,hu,hbu,_⟩ := hctl σ j ⟨x,hx,rfl⟩
      rw [← hbu]
      exact (b u).property
    have hVfinite : volume V < ⊤ := by
      apply Bornology.IsBounded.measure_lt_top
      exact (coordProjectionL σ).lipschitz.isBounded_image hbounded
    simpa only [finrank_euclideanSpace_fin] using
      (finite_volume_of_bounded_overlap hVfinite (ht σ) hV (hLip σ) hover).2
  rw [hcover]
  apply lt_of_le_of_lt (measure_iUnion_le _) ?_
  simpa only [tsum_fintype] using ENNReal.sum_lt_top.mpr (fun σ _ => hfinite σ)

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphFiniteVolume
section

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
namespace NLA.Proofs.TR06
open Set MeasureTheory NLA.TR06 NLA.TR06.Area.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- The complete actual normalized annular graph, with all ordered branches,
has finite expected-dimensional Euclidean Hausdorff volume. -/
theorem normalizedAnnularGraph_volume_lt_top (hd : 0 < d) :
    (μHE[expectedDimension d n r] : Measure (NormalizedGraphAmbient d n r))
      (normalizedAnnularGraph d n r) < ⊤ := by
  classical
  let S := euclideanNormalizedGraph d n r
  have hcharts := euclideanNormalizedGraph_hasSmoothEmbeddedCharts (n := n) (r := r) hd
  have hfinite : (μHE[expectedDimension d n r] : Measure (Euclid (graphAmbientDimension d n r))) S < ⊤ := by
    by_cases hS : S = ∅
    · simp [hS]
    obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr hS
    obtain ⟨c,hct,_hcsm,hcinj⟩ := hcharts ⟨z,hz⟩
    have hdim := LinearMap.finrank_le_finrank_of_injective
      (hcinj (c.symm ⟨z,hz⟩) (c.symm.map_source hct))
    simp only [finrank_euclideanSpace_fin] at hdim
    exact finite_volume_of_controlled_projection_fibers hdim hcharts
      euclideanNormalizedGraph_bounded (fun K σ => normalizedGraph_controlled_finite_subset_bound hd K σ)
  have heq := (graphEuclideanEquiv d n r).isometry.euclideanHausdorffMeasure_image
    (d := expectedDimension d n r) (normalizedAnnularGraph d n r)
  change (μHE[expectedDimension d n r] : Measure (Euclid (graphAmbientDimension d n r))) S =
    (μHE[expectedDimension d n r] : Measure (NormalizedGraphAmbient d n r))
      (normalizedAnnularGraph d n r) at heq
  rwa [heq] at hfinite

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.HomogeneousGaussianScaling
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual scalar change of variables for the Euclidean Hausdorff measure.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Pointwise
open MeasureTheory Set

namespace NLA.Proofs.TR06.HomogeneousGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive scalar multiplication preserves Hausdorff measure after the
literal dimension-dependent rescaling of its source measure. -/
theorem measurePreserving_scale (k : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (fun x : E => t • x)
      (ENNReal.ofReal (t ^ k) • (μHE[k] : Measure E)) μHE[k] := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply]
  have hp := euclideanHausdorffMeasure_homothety_preimage (𝕜 := ℝ) k (0 : E)
    (ne_of_gt ht) s
  have he : (AffineMap.homothety (0 : E) t : E → E) = (fun x : E => t • x) := by
    funext x
    simp [AffineMap.homothety_apply]
  rw [he] at hp
  rw [hp]
  simp only [ENNReal.smul_def, smul_eq_mul]
  have hn : ‖t‖₊ ≠ 0 := by simpa using ne_of_gt ht
  have hc : ENNReal.ofReal (t ^ k) * ((‖t‖₊⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [ENNReal.ofReal_pow ht.le]
    have heq : ENNReal.ofReal t = (‖t‖₊ : ℝ≥0∞) := by
      simp [Real.nnnorm_of_nonneg ht.le, ENNReal.ofReal_eq_coe_nnreal ht.le]
    rw [heq, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← mul_pow,
      mul_inv_cancel₀ hn, one_pow, ENNReal.coe_one]
  rw [← mul_assoc, hc, one_mul]

/-- Exact set-integral change of variables; measurability of the integrand
is unnecessary because the actual scalar map is a measurable equivalence. -/
theorem lintegral_scaled_set (k : ℕ) {t : ℝ} (ht : 0 < t)
    (s : Set E) (f : E → ℝ≥0∞) :
    (∫⁻ x in t • s, f x ∂(μHE[k] : Measure E)) =
      ENNReal.ofReal (t ^ k) * ∫⁻ x in s, f (t • x) ∂(μHE[k] : Measure E) := by
  have h := (measurePreserving_scale (E := E) k ht).setLIntegral_comp_emb
    (Homeomorph.smulOfNeZero t (ne_of_gt ht)).toMeasurableEquiv.measurableEmbedding f s
  simpa only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Homeomorph.smulOfNeZero_apply, Set.image_smul] using h.symm

/-- The fixed reference annulus is chosen half open to allow disjoint dilates. -/
def annulus (C : Set E) : Set E := C ∩ {x | 1 ≤ ‖x‖ ∧ ‖x‖ < 2}

/-- Positive scaling invariance, expressed as an exact membership equivalence. -/
def PositiveCone (C : Set E) : Prop := ∀ t : ℝ, 0 < t → ∀ x : E, t • x ∈ C ↔ x ∈ C


end NLA.Proofs.TR06.HomogeneousGaussian

end
end

-- NLA.Proofs.TR06.NormalizedGraphAreaVolume
section

/-! Finite actual normalized-graph volume bounds the actual annular input
volume through the literal 1-Lipschitz input projection. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphArea
open scoped ENNReal MeasureTheory
open MeasureTheory Set NLA.TR06 NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem inputProjection_lipschitz :
    LipschitzWith 1 (inputProjection (d := d) (n := n) (r := r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,← map_sub]
  exact WithLp.norm_fst_le (Tensor ℝ d n) (x-y)

theorem annulus_subset_inputProjection_graph :
    HomogeneousGaussian.annulus (smoothRegularSet d n r) ⊆
      inputProjection '' normalizedAnnularGraph d n r := by
  intro A hA
  obtain ⟨c,u,hu,hcu⟩ := hA.1
  have hdec : Decomposes (c.summands u) A := by
    have h := c.decomposes u hu
    rwa [hcu] at h
  refine ⟨normalizedGraphPoint A (c.summands u),?_,rfl⟩
  refine ⟨hA.1,?_,?_,c.summands u,hdec,rfl⟩
  · exact lt_of_lt_of_le (by norm_num : (1/2 : ℝ) < 1) hA.2.1
  · exact hA.2.2.trans (by norm_num)

theorem annular_volume_le_graph_volume :
    (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (HomogeneousGaussian.annulus (smoothRegularSet d n r)) ≤
      (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
        (normalizedAnnularGraph d n r) := by
  calc
    _ ≤ (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
        (inputProjection '' normalizedAnnularGraph d n r) :=
      measure_mono annulus_subset_inputProjection_graph
    _ ≤ _ := by
      have h := Area.euclidean_image_le_of_lipschitzOn (s := normalizedAnnularGraph d n r)
        (inputProjection_lipschitz (d := d) (n := n) (r := r)).lipschitzOnWith
        (expectedDimension d n r)
      simpa only [ENNReal.coe_one,one_pow,one_mul] using h

theorem annular_volume_lt_top_of_graph_volume_lt_top
    (hfinite : (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (normalizedAnnularGraph d n r) < ⊤) :
    (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (HomogeneousGaussian.annulus (smoothRegularSet d n r)) < ⊤ :=
  annular_volume_le_graph_volume.trans_lt hfinite

end NLA.Proofs.TR06.NormalizedGraphArea

end
end

-- NLA.Proofs.TR06.NormalizedGraphAreaPartition
section

/-! A countable measurable disjoint partition of the actual input annulus,
subordinate to actual normalized graph branches. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphArea
open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Function NLA.TR06 NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

structure InputGraphChart (d : ℕ) (n : Fin d → ℕ) (r : ℕ) where
  graph : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
    (normalizedAnnularGraph d n r)
  original : SmoothDecompositionChart d n r
  source_subset : graph.source ⊆ original.chart.source
  formula : ∀ v ∈ graph.source, (graph v).val = branchMap original v
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => (graph v).val) graph.source
  input_injective : ∀ v ∈ graph.source,
    Function.Injective (fderiv ℝ (fun w => (graph w).val.ofLp.1) v)
  derivative_injective : ∀ v ∈ graph.source,
    Function.Injective (fderiv ℝ (fun w => (graph w).val) v)

def InputGraphChart.input (C : InputGraphChart d n r)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) : Tensor ℝ d n :=
  (C.original.chart v).val

def InputGraphChart.inputImage (C : InputGraphChart d n r) : Set (Tensor ℝ d n) :=
  C.input '' C.graph.source

theorem InputGraphChart.input_continuousOn (C : InputGraphChart d n r) :
    ContinuousOn C.input C.graph.source :=
  C.original.input_smooth.continuousOn.mono C.source_subset

theorem InputGraphChart.input_injOn (C : InputGraphChart d n r) :
    InjOn C.input C.graph.source := by
  intro x hx y hy hxy
  exact C.original.chart.injOn (C.source_subset hx) (C.source_subset hy) (Subtype.ext hxy)

theorem InputGraphChart.inputImage_measurable (C : InputGraphChart d n r) :
    MeasurableSet C.inputImage :=
  C.graph.open_source.measurableSet.image_of_continuousOn_injOn C.input_continuousOn C.input_injOn

theorem InputGraphChart.inputImage_relatively_open (C : InputGraphChart d n r) :
    IsOpen {A : identifiableRealSet d n r | A.val ∈ C.inputImage} := by
  have heq : {A : identifiableRealSet d n r | A.val ∈ C.inputImage} =
      C.original.chart '' C.graph.source := by
    ext A
    constructor
    · rintro ⟨v,hv,hval⟩
      exact ⟨v,hv,Subtype.ext hval⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,hv,rfl⟩
  rw [heq]
  exact C.original.chart.isOpen_image_of_subset_source C.graph.open_source C.source_subset

theorem exists_inputGraphChart (hd : 0 < d)
    (A : Tensor ℝ d n) (hA : A ∈ HomogeneousGaussian.annulus (smoothRegularSet d n r)) :
    ∃ C : InputGraphChart d n r, A ∈ C.inputImage := by
  obtain ⟨c,u,hu,hcu⟩ := hA.1
  have hdec : Decomposes (c.summands u) A := by
    have h := c.decomposes u hu
    rwa [hcu] at h
  let z : normalizedAnnularGraph d n r := ⟨normalizedGraphPoint A (c.summands u),
    hA.1,lt_of_lt_of_le (by norm_num : (1/2 : ℝ) < 1) hA.2.1,
    hA.2.2.trans (by norm_num),c.summands u,hdec,rfl⟩
  obtain ⟨e,v,hv,hev,hsm,hproj,hfull,c',hsub,hformula⟩ := exists_normalizedGraph_chart hd z
  let C : InputGraphChart d n r := ⟨e,c',hsub,hformula,hsm,hproj,hfull⟩
  refine ⟨C,v,hv,?_⟩
  have h := congrArg (fun X : NormalizedGraphAmbient d n r => X.ofLp.1)
    ((hformula v hv).symm.trans (congrArg Subtype.val hev))
  exact h

theorem exists_countable_input_partition (hd : 0 < d)
    (hne : (HomogeneousGaussian.annulus (smoothRegularSet d n r)).Nonempty) :
    ∃ (C : ℕ → InputGraphChart d n r) (P : ℕ → Set (Tensor ℝ d n)),
      (∀ j, MeasurableSet (P j)) ∧ Pairwise (Disjoint on P) ∧
      HomogeneousGaussian.annulus (smoothRegularSet d n r) = ⋃ j, P j ∧
      ∀ j, P j ⊆ (C j).inputImage := by
  classical
  let S := HomogeneousGaussian.annulus (smoothRegularSet d n r)
  have hS : MeasurableSet S := (measurableSet_smoothRegularSet d n r).inter
    ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))
  choose chart hchart using fun A : S => exists_inputGraphChart hd A.val A.property
  let inclusion : S → identifiableRealSet d n r := fun A =>
    ⟨A.val,smoothRegularSet_subset_identifiable A.property.1⟩
  have hc : Continuous inclusion := continuous_subtype_val.subtype_mk _
  let U : S → Set S := fun A => {B | B.val ∈ (chart A).inputImage}
  have hU : ∀ A, IsOpen (U A) := fun A =>
    (chart A).inputImage_relatively_open.preimage hc
  obtain ⟨q,hqcount,hqcover⟩ := isLindelof_univ.elim_countable_subcover U hU (by
    intro A _
    exact mem_iUnion.mpr ⟨A,hchart A⟩)
  obtain ⟨A₀,hA₀⟩ := hne
  have hqne : q.Nonempty := by
    obtain ⟨A,hA,_⟩ := mem_iUnion₂.mp (hqcover (mem_univ (⟨A₀,hA₀⟩ : S)))
    exact ⟨A,hA⟩
  obtain ⟨enumerate,henumerate⟩ := hqcount.exists_surjective hqne
  let C : ℕ → InputGraphChart d n r := fun j => chart (enumerate j).val
  let W : ℕ → Set (Tensor ℝ d n) := fun j => (C j).inputImage
  have hW : ∀ j, MeasurableSet (W j) := fun j => (C j).inputImage_measurable
  have hcover : S ⊆ ⋃ j, W j := by
    intro A hA
    obtain ⟨B,hB,hAB⟩ := mem_iUnion₂.mp (hqcover (mem_univ (⟨A,hA⟩ : S)))
    obtain ⟨j,hj⟩ := henumerate ⟨B,hB⟩
    refine mem_iUnion.mpr ⟨j,?_⟩
    simpa only [W,C,hj,U,mem_ofPred_eq] using hAB
  let P : ℕ → Set (Tensor ℝ d n) := fun j => S ∩ disjointed W j
  refine ⟨C,P,fun j => hS.inter (MeasurableSet.disjointed hW j),?_,?_,?_⟩
  · intro i j hij
    exact (disjoint_disjointed W hij).mono inter_subset_right inter_subset_right
  · change S = ⋃ j, S ∩ disjointed W j
    rw [← inter_iUnion,iUnion_disjointed,inter_eq_left.mpr hcover]
  · intro j A hA
    exact disjointed_subset W j hA.2

end NLA.Proofs.TR06.NormalizedGraphArea

end
end

