import TR05.Volume

noncomputable section
set_option autoImplicit false
open scoped NNReal ENNReal Topology MeasureTheory
open MeasureTheory NLA.Statements.TR06 NLA.Proofs.TR06 Filter Set Metric
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- The parameters a, b, w are uniform over the whole small-scale family.
In tail coordinates T = a/t³ the volume lower bound reads b(a/T)^(2/3). -/
def ThickTail (n : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ a b w : ℝ, 0 < a ∧ 0 < b ∧ 0 < w ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ S : Set (Tensor n ℝ), MeasurableSet S ∧
      ENNReal.ofReal (b*t^2) ≤ InducedVolume n r S ∧
      ∀ A ∈ S, ENNReal.ofReal (a/t^3) ≤ condition r A ∧
        ENNReal.ofReal w ≤ GaussianWeight A

theorem ThickTail.diverges (h : ThickTail n r) : numerator n r = ⊤ := by
  obtain ⟨a,b,w,ha,hb,hw,h⟩ := h
  by_contra hfin
  let K := (numerator n r).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hl : 0 < a*w*b/(K+1) := by positivity
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨S,hS,hvol,hbound⟩,ht,ht'⟩ :=
    (h.and (htpos.and ((eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < t at ht
  have hle : ENNReal.ofReal (a/t^3*w*(b*t^2)) ≤ numerator n r := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    refine le_trans (mul_le_mul_right hvol _) ?_
    rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono' hS ?_) (setLIntegral_le_lintegral S
      (fun A : Tensor n ℝ => condition r A * GaussianWeight A))
    intro A hA
    exact mul_le_mul' (hbound A hA).1 (hbound A hA).2
  have hreal : a/t^3*w*(b*t^2) ≤ K := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  rw [show a/t^3*w*(b*t^2) = a*w*b/t by field_simp] at hreal
  have hx := (div_le_iff₀ ht).mp hreal
  have hy := (lt_div_iff₀ (by positivity : 0 < K+1)).mp ht'
  nlinarith

section
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {F : ℝ × Y → Tensor n ℝ} {y₀ : Y}

private theorem uniform_estimates (hp : PoleChart F r y₀) :
    ∃ a w : ℝ, 0 < a ∧ 0 < w ∧ ∀ᶠ z : ℝ × Y in 𝓝 (0,y₀),
      ContinuousAt F z ∧ ENNReal.ofReal w ≤ GaussianWeight (F z) ∧
      (0 < z.1 → (∃ f : Fin r → Tensor n ℝ, Decomposition (F z) f) ∧
        ENNReal.ofReal (a/(Real.sqrt z.1)^3) ≤ condition r (F z)) := by
  obtain ⟨_,hd,hi,hp⟩ := hp
  let v : ℝ × Y := (1,0)
  let k := fun z => ‖fderiv ℝ F z v‖
  let g := fun z => Real.exp (-(‖F z‖^2)/2)
  let z₀ : ℝ × Y := (0,y₀)
  have hk : 0 < k z₀ := norm_pos_iff.mpr (fun h => by
    have he := hi (h.trans (map_zero _).symm)
    have : (1 : ℝ) = 0 := congrArg Prod.fst he
    exact one_ne_zero this)
  have hg : 0 < g z₀ := Real.exp_pos _
  have hck : ContinuousAt k z₀ :=
    ((hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm
  have hcg : ContinuousAt g z₀ :=
    ((hd.continuousAt.norm.pow 2).neg.div_const 2).rexp
  let C := k z₀ + 1
  have hC : k z₀ < C := lt_add_one _
  have hc : 0 < C := hk.trans hC
  have hs : Tendsto (fun z : ℝ × Y => (Real.sqrt z.1,z.2)) (𝓝 z₀) (𝓝 z₀) := by
    simpa [z₀] using ((continuous_fst.sqrt.prodMk continuous_snd :
      Continuous (fun z : ℝ × Y => (Real.sqrt z.1,z.2))).tendsto z₀)
  refine ⟨1/(2*C),g z₀/2,by positivity,half_pos hg,?_⟩
  filter_upwards [hd.eventually (by simp),hck.eventually (lt_mem_nhds hk),
    hck.eventually (gt_mem_nhds hC),hcg.eventually (lt_mem_nhds (half_lt_self hg)),
    hs.eventually hp] with z hz hpos hlt hgz hpz
  change 0 < k z at hpos
  change k z < C at hlt
  change g z₀ / 2 < g z at hgz
  refine ⟨hz.continuousAt,ENNReal.ofReal_le_ofReal hgz.le,fun hzpos => ?_⟩
  have he : ((Real.sqrt z.1)^2,z.2) = z := by rw [Real.sq_sqrt hzpos.le]
  have hp' := hpz (Real.sqrt_pos.mpr hzpos)
  have hh := pole_lower (C := C) (Real.sqrt_pos.mpr hzpos) hp'
    (by rw [he]; exact hz.differentiableAt one_ne_zero)
    (by rw [he]; exact norm_pos_iff.mp hpos) (by rw [he]; exact hlt.le)
  rw [he] at hh
  rw [div_div]
  exact hh

theorem PoleChart.thickTail (hp : PoleChart F r y₀)
    (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) : ThickTail n r := by
  obtain ⟨c,hc,U,hU,hloc⟩ := local_volume hp.1 hp.2.1 hp.2.2.1
  obtain ⟨a,w,ha,hw,he⟩ := uniform_estimates hp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU he)
  let K := closedBall y₀ (δ/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hv : 0 < volume K := volume.measure_pos_of_mem_nhds (closedBall_mem_nhds _ (half_pos hδ))
  let b := c/2 * (volume K).toReal
  have hb : 0 < b := mul_pos (half_pos hc) (ENNReal.toReal_pos hv.ne' hk.measure_lt_top.ne)
  refine ⟨a,b,w,ha,hb,hw,?_⟩
  have hs : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 0)).pow 2)
  filter_upwards [self_mem_nhdsWithin, hs.eventually (gt_mem_nhds hδ)] with t ht hsmall
  change 0 < t at ht
  change t^2 < δ at hsmall
  let B := Icc (t^2/2) (t^2) ×ˢ K
  have hB : IsCompact B := isCompact_Icc.prod hk
  have hzpos (z : ℝ × Y) (hz : z ∈ B) : 0 < z.1 :=
    lt_of_lt_of_le (by positivity) hz.1.1
  have hsub : B ⊆ ball ((0 : ℝ),y₀) δ := by
    intro z hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos (hzpos z hz)]
    exact ⟨hz.1.2.trans_lt hsmall,(mem_closedBall.mp hz.2).trans_lt (half_lt_self hδ)⟩
  have hcont : ContinuousOn F B := fun z hz =>
    (hball (hsub hz)).2.1.continuousWithinAt
  have hsum : ∀ A ∈ F '' B, ∃ f : Fin r → Tensor n ℝ, Decomposition A f := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((hball (hsub hz)).2.2.2 (hzpos z hz)).1
  refine ⟨F '' B,(hB.image_of_continuousOn hcont).measurableSet,?_,?_⟩
  · rw [volume_of_sums hd hn hr hg hsum]
    refine le_trans (le_of_eq ?_) (hloc B (fun _ hz => (hball (hsub hz)).1) hB.measurableSet)
    have hvol : volume B = ENNReal.ofReal (t^2 - t^2/2) * volume K := by
      rw [show B = Icc (t^2/2) (t^2) ×ˢ K from rfl,Measure.volume_eq_prod,
        Measure.prod_prod,Real.volume_Icc]
    rw [hvol, show b*t^2 = c*((t^2-t^2/2)*(volume K).toReal) by dsimp [b]; ring,
      ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul (by linarith [sq_nonneg t]),
      ENNReal.ofReal_toReal hk.measure_lt_top.ne]
  · rintro _ ⟨z,hz,rfl⟩
    have hg' := (hball (hsub hz)).2.2
    refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) (hg'.2 (hzpos z hz)).2,hg'.1⟩
    have hsq : Real.sqrt z.1 ≤ t := (Real.sqrt_le_iff.mpr ⟨ht.le,hz.1.2⟩)
    have hzp := hzpos z hz
    gcongr

theorem PoleChart.infiniteMean (hp : PoleChart F r y₀)
    (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) : InfiniteMean n r := by
  obtain ⟨hpos,hfin⟩ := normalizer_bounds hd hn hr hg
  exact ⟨hpos,hfin,by rw [(hp.thickTail hd hn hr hg).diverges, ENNReal.top_div_of_lt_top hfin]⟩

end
end TR05
