import TR05.Background

/-! The absolute condition number on the TR-06 tensor and measure definitions.
The comparison with a branch adapts the permutation and chart argument of
NLA.Proofs.TR06.Model.angularCondition_eq_chart_derivative. -/

noncomputable section
set_option autoImplicit false
open scoped ENNReal MeasureTheory Topology
open MeasureTheory NLA.Statements.TR06 NLA.Proofs.TR06
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def pack (v : Fin r → Tensor n ℝ) : EuclideanSpace ℝ (Fin r × Entry n) :=
  WithLp.toLp 2 (fun q => v q.1 q.2)

/-- No normalization of any summand. -/
def condition (r : ℕ) (A : Tensor n ℝ) : ℝ≥0∞ :=
  sSup {z | ∃ a v : Fin r → Tensor n ℝ, Decomposition A a ∧
    (∀ i, RankOneTangent (a i) (v i)) ∧ (∑ i, v i) ≠ 0 ∧
    z = ENNReal.ofReal (‖pack v‖ / ‖∑ i, v i‖)}

def numerator (n : Fin d → ℕ) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A : Tensor n ℝ, condition r A * GaussianWeight A ∂InducedVolume n r

def InfiniteMean (n : Fin d → ℕ) (r : ℕ) : Prop :=
  0 < Normalizer n r ∧ Normalizer n r < ⊤ ∧ numerator n r / Normalizer n r = ⊤

def Target : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ), 3 ≤ d → (∀ j, 2 ≤ n j) → 2 ≤ r →
    GenericComplexIdentifiable n r → InfiniteMean n r

theorem normalizer_bounds (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) : 0 < Normalizer n r ∧ Normalizer n r < ⊤ := by
  have hgen := (Model.generic_iff (d := d) (n := n) (r := r)).mp hg
  have hfull := AlgebraicLocus.generic_smoothRegular_full_measure hd hn hr hgen
  have hpos := AlgebraicLocus.generic_smooth_annular_volume_pos hd hn hr hgen
  have hfinite := normalizedAnnularGraph_volume_lt_top (n := n) (r := r) hd
  obtain ⟨hvol,ha⟩ := NormalizedGraphArea.actualAnnularBounds_of_graphVolume_lt_top hd hfinite
  have h := Model.finiteAngularMean_of_actualAnnularBounds hd (by omega) hfull hpos hvol ha
  exact ⟨h.1,h.2.1⟩

theorem pack_norm_perm (v : Fin r → Tensor n ℝ) (σ : Equiv.Perm (Fin r)) :
    ‖pack (v ∘ σ)‖ = ‖pack v‖ :=
  (NLA.TR06.permuteAngular σ).norm_map (pack v)

theorem condition_ge {A : Tensor n ℝ} {a v : Fin r → Tensor n ℝ}
    (ha : Decomposition A a) (hv : ∀ i, RankOneTangent (a i) (v i))
    (hs : (∑ i, v i) ≠ 0) :
    ENNReal.ofReal (‖pack v‖ / ‖∑ i, v i‖) ≤ condition r A :=
  le_sSup (show _ ∈ {z | ∃ a v : Fin r → Tensor n ℝ, Decomposition A a ∧
    (∀ i, RankOneTangent (a i) (v i)) ∧ (∑ i, v i) ≠ 0 ∧
    z = ENNReal.ofReal (‖pack v‖ / ‖∑ i, v i‖)} from ⟨a,v,ha,hv,hs,rfl⟩)

theorem pack_derivative (c : NLA.TR06.SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (w : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r))) :
    fderiv ℝ (fun y => pack (c.summands y)) u w =
      pack (fun i => fderiv ℝ (fun y => c.summands y i) u w) := by
  have hd (i : Fin r) : DifferentiableAt ℝ (fun y => c.summands y i) u :=
    ((c.summands_smooth i).differentiableOn (by simp)).differentiableAt
      (c.chart.open_source.mem_nhds hu)
  let p (q : Fin r × Entry n) := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Entry n => ℝ) q.2
  have he := hasFDerivAt_pi.mpr (fun q : Fin r × Entry n =>
    (p q).hasFDerivAt.comp u (hd q.1).hasFDerivAt)
  have ht := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp u he
  exact congrArg (fun L => L w) ht.fderiv

/-- The operator norm of the actual inverse branch, with tangent norm induced
from the ambient tensor and product Frobenius norm in the target. -/
theorem condition_eq_branch_norm (c : NLA.TR06.SmoothDecompositionChart d n r)
    (j₀ : Fin d) (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) :
    condition r (c.chart u).val = ENNReal.ofReal ‖NLA.TR06.inducedDerivative
      (fderiv ℝ (fun y => (c.chart y).val) u)
      (fderiv ℝ (fun y => pack (c.summands y)) u) (c.input_injective_derivative u hu)‖ := by
  rw [← NLA.TR06.derivativeRatio_eq_operatorNorm]
  have hdec := (Model.decomposes_iff _ _).mpr (c.decomposes u hu)
  have hident := (Model.identifiable_iff _).mpr (c.chart u).property.2
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨a,v,ha,hv,hne,rfl⟩
    obtain ⟨σ,hσ⟩ := hident (c.summands u) a hdec ha
    have hperm : ∀ i, RankOneTangent (c.summands u i) ((v ∘ σ) i) := by
      intro i
      rw [hσ i]
      exact hv (σ i)
    obtain ⟨w,hw⟩ := (Model.chart_tangent_range c j₀ u hu (v ∘ σ)).mp hperm
    refine le_trans (le_of_eq ?_) (le_iSup (fun w => ENNReal.ofReal
      (‖fderiv ℝ (fun y => pack (c.summands y)) u w‖ /
       ‖fderiv ℝ (fun y => (c.chart y).val) u w‖)) w)
    rw [pack_derivative c u hu, Model.chart_input_derivative_sum c u w hu]
    simp_rw [hw]
    rw [pack_norm_perm]
    simp only [Function.comp_apply, Equiv.sum_comp σ v]
  · apply iSup_le
    intro w
    by_cases hz : fderiv ℝ (fun y => (c.chart y).val) u w = 0
    · simp [hz]
    let v := fun i => fderiv ℝ (fun y => c.summands y i) u w
    have hv := (Model.chart_tangent_range c j₀ u hu v).mpr ⟨w,fun _ => rfl⟩
    rw [pack_derivative c u hu, Model.chart_input_derivative_sum c u w hu]
    rw [Model.chart_input_derivative_sum c u w hu] at hz
    exact condition_ge hdec hv hz
end TR05
