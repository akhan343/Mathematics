import TR05.Law

/-! A strict survival lower bound at every sufficiently small positive scale
forces divergence of the endpoint moment, as well as all larger moments. -/
noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology MeasureTheory
open MeasureTheory NLA.Statements.TR06 Filter Set
namespace TR05

private theorem endpoint_product {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : 0 < t) :
    ENNReal.ofReal (a / t^3) ^ (2/3 : ℝ) * ENNReal.ofReal (c * t^2) =
      ENNReal.ofReal (a ^ (2/3 : ℝ) * c) := by
  have h : (t^3) ^ (2/3 : ℝ) = t^2 := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), Real.div_rpow ha.le (by positivity), h]
  congr 1
  field_simp

/-- The superlevel integrals of an integrable nonnegative power tend to
zero. The assumed survival bound would keep them bounded away from zero. -/
theorem moments_of_cubic_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (htail : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (c * t^2) ≤ μ {x | ENNReal.ofReal (a / t^3) < f x})
    {p : ℝ} (hp : 2/3 ≤ p) : ∫⁻ x, f x ^ p ∂μ = ⊤ := by
  by_contra hfin
  let u : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (a / t^3)
  let S : ℝ → Set X := fun t => {x | u t < f x}
  let g : X → ℝ≥0∞ := fun x => f x ^ p
  have hp' : 0 < p := by linarith
  have hu : Tendsto u (𝓝[>] 0) (𝓝 ⊤) := by
    apply ENNReal.tendsto_ofReal_atTop.comp
    simpa only [Function.comp_def, inv_pow, div_eq_mul_inv] using
      (((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul_atTop ha)
  have hS (t : ℝ) : MeasurableSet (S t) := measurableSet_lt measurable_const hf
  have hg : Measurable g := hf.pow_const _
  have hsmall : Tendsto (fun t => ∫⁻ x, (S t).indicator g x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hzero : (∫⁻ _ : X, (0 : ℝ≥0∞) ∂μ) = 0 := by simp
    rw [← hzero]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (F := fun t => (S t).indicator g) (f := fun _ => 0) g
      (.of_forall fun t => hg.indicator (hS t)) ?_ hfin ?_
    · exact .of_forall fun t => ae_of_all _ (fun x => indicator_le_self _ _ x)
    · filter_upwards [ae_lt_top hg hfin] with x hx
      have hfx : f x < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro he
        exact hx.ne (by simp [g, he, ENNReal.top_rpow_of_pos hp'])
      apply tendsto_const_nhds.congr'
      filter_upwards [hu.eventually (lt_mem_nhds hfx)] with t ht
      exact (indicator_of_notMem (show x ∉ S t from not_lt.mpr (le_of_lt ht)) g).symm
  have hlower : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (a ^ (2/3 : ℝ) * c) ≤ ∫⁻ x, (S t).indicator g x ∂μ := by
    filter_upwards [self_mem_nhdsWithin, htail, hu.eventually (lt_mem_nhds ENNReal.one_lt_top)]
      with t ht hm h1
    change 0 < t at ht
    change 1 < u t at h1
    rw [lintegral_indicator (hS t), ← endpoint_product ha hc ht]
    refine le_trans (mul_le_mul_right hm _) ?_
    rw [← setLIntegral_const]
    apply setLIntegral_mono' (hS t)
    intro x hx
    exact (ENNReal.rpow_le_rpow_of_exponent_le h1.le hp).trans
      (ENNReal.rpow_le_rpow (le_of_lt hx) hp'.le)
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < a ^ (2/3 : ℝ) * c)))
    (ge_of_tendsto hsmall hlower)

theorem ThickTail.moments {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (h : ThickTail n r)
    (h₁ : 0 < Normalizer n r) (h₂ : Normalizer n r < ⊤)
    {p : ℝ} (hp : 2/3 ≤ p) :
    ∫⁻ A, condition r A ^ p ∂law n r = ⊤ := by
  obtain ⟨_,_,ha,hc,ht⟩ := h.probability h₁ h₂
  exact moments_of_cubic_tail (condition_measurable n r) ha hc ht hp

/-- The survival lower bound as a function of the threshold itself. -/
theorem ThickTail.survival {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (h : ThickTail n r)
    (h₁ : 0 < Normalizer n r) (h₂ : Normalizer n r < ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal (k / T ^ (2/3 : ℝ)) ≤ law n r {A | ENNReal.ofReal T < condition r A} := by
  obtain ⟨a,c,ha,hc,ht⟩ := h.probability h₁ h₂
  refine ⟨a ^ (2/3 : ℝ) * c, by positivity, ?_⟩
  let t := fun T : ℝ => (a/T) ^ (1/3 : ℝ)
  have hlim : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.const_div_atTop a).rpow_const_nhds_zero (by norm_num)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact Real.rpow_pos_of_pos (div_pos ha hT) _
  filter_upwards [hlim.eventually ht, eventually_gt_atTop (0 : ℝ)] with T hx hT
  have h3 : a / t T ^ 3 = T := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
  have h2 : c * t T ^ 2 = a ^ (2/3 : ℝ) * c / T ^ (2/3 : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity), Real.div_rpow ha.le hT.le,
        show (1/3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2/3 by norm_num]
    ring
  rw [h2,h3] at hx
  exact hx

/-- Layer cake with strict survival probabilities and extended nonnegative
observables. This form keeps possible infinite observations. -/
theorem strict_layer_cake {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf.aemeasurable]
  apply lintegral_congr_ae
  let B := {s | μ {x | s ≤ f x} ≠ μ {x | s < f x}}
  have hB : B.Countable := countable_meas_le_ne_meas_lt μ f
  have hn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∉ ENNReal.toReal '' B := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using (hB.image ENNReal.toReal).measure_zero
      (volume.restrict (Ioi (0 : ℝ)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hn] with t ht ht'
  by_contra h
  exact ht' ⟨ENNReal.ofReal t,h,ENNReal.toReal_ofReal (le_of_lt ht)⟩

/-- An upper survival estimate with exponent q implies finiteness strictly
below q. This theorem assumes the global upper estimate. -/
theorem moment_finite_of_upper {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {C q p : ℝ} (hC : 0 < C) (hp : 0 < p) (hpq : p < q)
    (h : ∀ᶠ T : ℝ in atTop, μ {x | ENNReal.ofReal T < f x} ≤ ENNReal.ofReal (C / T ^ q)) :
    ∫⁻ x, f x ^ p ∂μ < ⊤ := by
  have hi : 0 < p⁻¹ := inv_pos.mpr hp
  have e : -(p⁻¹*q) < -1 := by
    rw [neg_lt_neg_iff, ← div_eq_inv_mul]
    exact (one_lt_div hp).mpr hpq
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hi).eventually h).and (eventually_gt_atTop (0 : ℝ)))
  have hM0 := (hM M le_rfl).2
  rw [strict_layer_cake (hf.pow_const p), ← Ioc_union_Ioi_eq_Ioi hM0.le,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  apply ENNReal.add_lt_top.mpr
  constructor
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ => μ univ)
      (fun _ => measure_mono (subset_univ _))) ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  · have hint := (integrableOn_Ioi_rpow_of_lt e hM0).const_mul C
    have hpos : 0 ≤ᵐ[volume.restrict (Ioi M)] fun t : ℝ => C * t ^ (-(p⁻¹*q)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hM0.trans ht
      exact mul_nonneg hC.le (Real.rpow_nonneg ht'.le _)
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi ?_)
      ((hasFiniteIntegral_iff_ofReal hpos).mp hint.hasFiniteIntegral)
    intro t ht
    obtain ⟨h₁,ht₀⟩ := hM t (le_of_lt ht)
    rw [← Real.rpow_mul ht₀.le, div_eq_mul_inv, ← Real.rpow_neg ht₀.le] at h₁
    refine le_trans (measure_mono ?_) h₁
    intro x hx
    change ENNReal.ofReal (t ^ p⁻¹) < f x
    rw [← ENNReal.ofReal_rpow_of_nonneg ht₀.le hi.le, ENNReal.rpow_inv_lt_iff hp]
    exact hx

theorem ThickTail.moment_iff_of_upper {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (h : ThickTail n r)
    (h₁ : 0 < Normalizer n r) (h₂ : Normalizer n r < ⊤)
    {C : ℝ} (hC : 0 < C)
    (hu : ∀ᶠ T : ℝ in atTop,
      law n r {A | ENNReal.ofReal T < condition r A} ≤ ENNReal.ofReal (C / T ^ (2/3 : ℝ)))
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ A, condition r A ^ p ∂law n r) < ⊤ ↔ p < 2/3 := by
  haveI := law_probability h₁ h₂
  constructor
  · intro ht
    exact lt_of_not_ge (fun hge => ht.ne (h.moments h₁ h₂ hge))
  · intro hlt
    exact moment_finite_of_upper (condition_measurable n r) hC hp hlt hu

end TR05
