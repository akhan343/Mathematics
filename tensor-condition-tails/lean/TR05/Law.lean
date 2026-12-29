import TR05.Tail

/-! Measurability of the absolute condition, and probability for real tensor
volume weighted by the Gaussian of the sum. -/
noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology MeasureTheory
open MeasureTheory NLA.Statements.TR06 NLA.Proofs.TR06 Filter Set
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

private abbrev Test (n : Fin d → ℕ) (r : ℕ) :=
  (Fin r → Model.FactorSpace d n) × (Fin r → Model.FactorSpace d n)

private def terms (z : Test n r) (i : Fin r) := Outer (z.1 i)
private def dirs (z : Test n r) (i : Fin r) := OuterVariation (z.1 i) (z.2 i)

private theorem continuous_terms (i : Fin r) : Continuous fun z : Test n r => terms z i :=
  (continuous_iff_continuousAt.mpr (fun u : Model.FactorSpace d n =>
    (Model.hasFDerivAt_pureTensor u).continuousAt)).comp ((continuous_apply i).comp continuous_fst)

private theorem continuous_dirs (i : Fin r) : Continuous fun z : Test n r => dirs z i := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro q
  refine continuous_finsetSum (f := fun j (z : Test n r) =>
    ∏ k, if k = j then z.2 i k (q k) else z.1 i k (q k)) Finset.univ ?_
  intro j _
  apply continuous_finsetProd
  intro k _
  by_cases h : k = j <;> simp [h] <;> fun_prop

private def tests (n : Fin d → ℕ) (r : ℕ) (b : ℝ≥0∞) : Set (Test n r) :=
  {z | (∀ i, terms z i ≠ 0) ∧ (∑ i, dirs z i) ≠ 0 ∧
       b < ENNReal.ofReal (‖pack (dirs z)‖ / ‖∑ i, dirs z i‖)}

private theorem tests_open (b : ℝ≥0∞) : IsOpen (tests n r b) := by
  have hs : Continuous fun z : Test n r => ∑ i, dirs z i :=
    continuous_finsetSum _ (fun i _ => continuous_dirs i)
  have hp : Continuous fun z : Test n r => pack (dirs z) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro q
    exact (PiLp.continuous_apply 2 _ q.2).comp (continuous_dirs q.1)
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hn,hb⟩
  have ht : ∀ᶠ x : Test n r in 𝓝 z, ∀ i, terms x i ≠ 0 :=
    eventually_all.mpr (fun i => (continuous_terms i).continuousAt.eventually_ne (hz i))
  have hq := hp.norm.continuousAt.div hs.norm.continuousAt (norm_ne_zero_iff.mpr hn)
  exact ht.and ((hs.continuousAt.eventually_ne hn).and
    (((ENNReal.continuous_ofReal.tendsto _).comp hq).eventually (lt_mem_nhds hb)))

/-- Borel measurability on the entire ambient tensor space. Each strict
superlevel is a countable union of compact images of factor-and-velocity tests. -/
theorem condition_measurable (n : Fin d → ℕ) (r : ℕ) :
    Measurable (condition (n := n) r) := by
  apply measurable_of_Ioi
  intro b
  let f := fun z : Test n r => ∑ i, terms z i
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => continuous_terms i)
  have he : condition (n := n) r ⁻¹' Ioi b = f '' tests n r b := by
    ext A
    change b < condition r A ↔ _
    constructor
    · intro ha
      obtain ⟨_,⟨a,v,hd,hv,hs,rfl⟩,hlt⟩ := lt_sSup_iff.mp ha
      choose x y hx hy using hv
      have ha' : a = terms (x,y) := funext hx
      have hv' : v = dirs (x,y) := funext hy
      rw [ha'] at hd
      rw [hv'] at hs hlt
      exact ⟨(x,y),⟨fun i => (hd.1 i).1,hs,hlt⟩,hd.2⟩
    · rintro ⟨z,⟨hz,hs,hlt⟩,rfl⟩
      exact lt_of_lt_of_le hlt (condition_ge (a := terms z) (v := dirs z)
        ⟨fun i => ⟨hz i,z.1 i,rfl⟩,rfl⟩ (fun i => ⟨z.1 i,z.2 i,rfl,rfl⟩) hs)
  rw [he]
  let : LocallyCompactSpace (tests n r b) :=
    (tests_open b).isLocallyClosed.locallyCompactSpace
  have hc : IsSigmaCompact (tests n r b) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hcov⟩ := hc.image hf
  rw [← hcov]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

def law (n : Fin d → ℕ) (r : ℕ) : Measure (Tensor n ℝ) :=
  (Normalizer n r)⁻¹ • (InducedVolume n r).withDensity GaussianWeight

theorem law_probability (h₁ : 0 < Normalizer n r) (h₂ : Normalizer n r < ⊤) :
    IsProbabilityMeasure (law n r) := by
  constructor
  rw [law,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel h₁.ne' h₂.ne

theorem law_mean (n : Fin d → ℕ) (r : ℕ) :
    ∫⁻ A, condition r A ∂law n r = numerator n r / Normalizer n r := by
  have hg : Measurable (GaussianWeight (dims := n)) := by
    unfold GaussianWeight
    fun_prop
  rw [law,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ hg
    (condition_measurable n r),div_eq_mul_inv, mul_comm]
  simp only [numerator,smul_eq_mul,Pi.mul_apply,mul_comm]

theorem ThickTail.probability (h : ThickTail n r)
    (h₁ : 0 < Normalizer n r) (h₂ : Normalizer n r < ⊤) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (c*t^2) ≤ law n r {A | ENNReal.ofReal (a/t^3) < condition r A} := by
  obtain ⟨a,b,w,ha,hb,hw,h⟩ := h
  have hn := ENNReal.toReal_pos h₁.ne' h₂.ne
  refine ⟨a/2,(Normalizer n r).toReal⁻¹*(w*b),by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with t ht ht'
  change 0 < t at ht
  obtain ⟨S,hS,hvol,hbound⟩ := ht'
  refine le_trans (b := law n r S) ?_ (measure_mono ?_)
  · rw [law, Measure.smul_apply, withDensity_apply _ hS,smul_eq_mul,
      mul_assoc,mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hn,
      ENNReal.ofReal_toReal h₂.ne, ENNReal.ofReal_mul hw.le]
    apply mul_le_mul_right
    refine le_trans (mul_le_mul_right hvol _) ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hS (fun A hA => (hbound A hA).2)
  · intro A hA
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < a/t^3)).mpr
      (div_lt_div_of_pos_right (half_lt_self ha) (by positivity))) (hbound A hA).1

end TR05
