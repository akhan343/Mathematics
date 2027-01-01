module
public import MF31.Seven

/-! Real phase of a monic polynomial evaluated up the positive imaginary axis. -/
@[expose] public section
namespace MF31.Conditional
open Real Polynomial ComplexConjugate Filter Topology
noncomputable section

namespace Phase

private def turn (z : ℂ) : ℂ := if 0 ≤ z.re then -1 else 1
private def factor (z : ℂ) (y : ℝ) : ℂ := turn z * (Complex.I*y-z)

private theorem factor_pos {z : ℂ} (h : z.re ≠ 0) (y : ℝ) :
    0 < (factor z y).re := by
  rcases h.lt_or_gt with hl|hl
  · simp [factor,turn,not_le.mpr hl,hl]
  simp [factor,turn,hl.le,hl]

private theorem tends (z : ℂ) :
    Tendsto (fun y => (factor z y).arg) atTop (𝓝 (π/2 - if 0 ≤ z.re then π else 0)) := by
  let g (x : ℝ) := turn z * (Complex.I-x*z)
  have cont : Continuous g := by unfold g;fun_prop
  have h₀ : g 0 ∈ Complex.slitPlane := by
    unfold g turn
    split <;> simp [Complex.mem_slitPlane_iff]
  have h₁ : (g 0).arg = π/2 - if 0 ≤ z.re then π else 0 := by
    unfold g turn
    split <;> simp [Complex.arg_neg_I,Complex.arg_I]; ring
  rw [← h₁]
  have hh := ((Complex.continuousAt_arg h₀).comp cont.continuousAt).tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply hh.congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with y hy
  change (g y⁻¹).arg = _
  rw [← Complex.arg_ofReal_mul (show 0 < y from hy) (g y⁻¹)]
  congr 1
  unfold g factor
  have hn : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
  push_cast
  field_simp

variable {n : ℕ}

private def phase (v : Fin n → ℂ) (y : ℝ) := ∑ i, (factor (v i) y).arg

private theorem start {v : Fin n → ℂ} (hn : ∀ i, (v i).re ≠ 0) :
    phase (fun i => conj (v i)) 0 = -phase v 0 := by
  rw [phase,phase,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : factor (conj (v i)) 0 = conj (factor (v i) 0) := by
    unfold factor turn
    by_cases hh : 0 ≤ (v i).re <;> simp [hh]
  rw [he,Complex.arg_conj,ite_eq_right (Complex.arg_lt_pi_iff.mpr (Or.inl (factor_pos (hn i) 0).le)).ne]

private theorem cont {v : Fin n → ℂ} (hn : ∀ i, (v i).re ≠ 0) : Continuous (phase v) := by
  unfold phase
  apply continuous_finsetSum
  intro i _
  apply continuous_iff_continuousAt.mpr
  intro y
  have ht := Complex.continuousAt_arg (x:=factor (v i) y)
    (Complex.mem_slitPlane_iff.mpr (Or.inl (factor_pos (hn i) _)))
  exact ht.comp (show ContinuousAt (factor (v i)) y by unfold factor;fun_prop)

private theorem stop (v : Fin n → ℂ) :
    Tendsto (phase v) atTop (𝓝 (n * (π/2) - (Finset.univ.filter fun i => 0 ≤ (v i).re).card * π)) := by
  have h : Tendsto (phase v) atTop
      (𝓝 (∑ i, (π/2 - if 0 ≤ (v i).re then π else 0))) :=
    tendsto_finsetSum _ (fun i _ => tends _)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Fintype.card_fin,Finset.card_univ,
    ← Finset.sum_filter,nsmul_eq_mul] using h

private theorem polar {v : Fin n → ℂ} (hn : ∀ i, (v i).re ≠ 0)
    (he : Even (Finset.univ.filter fun i => 0 ≤ (v i).re).card) (y : ℝ) :
    ∃ r : ℝ, 0 < r ∧
    (∏ i, (Complex.I*y-v i)).re = r * cos (phase v y) ∧
    (∏ i, (Complex.I*y-v i)).im = r * sin (phase v y) := by
  let r := ∏ i, ‖factor (v i) y‖
  have hr : 0 < r := Finset.prod_pos (fun i _ => norm_pos_iff.mpr
    (fun h => (factor_pos (hn i) y).ne' (by rw [h];rfl)))
  have hs : ∏ i, turn (v i) = 1 := by
    unfold turn
    rw [← Finset.prod_filter,Finset.prod_const,he.neg_one_pow]
  have hh : (r:ℂ) * Complex.exp ((phase v y : ℂ)*Complex.I) = ∏ i, (Complex.I*y-v i) := by
    unfold r phase
    rw [Complex.ofReal_sum,Complex.ofReal_prod,Finset.sum_mul,Complex.exp_sum,← Finset.prod_mul_distrib]
    simp_rw [Complex.norm_mul_exp_arg_mul_I]
    unfold factor
    rw [Finset.prod_mul_distrib,hs,one_mul]
  refine ⟨r,hr,?_⟩
  rw [← hh]
  simp [Complex.exp_re,Complex.exp_im]

end Phase

open Phase

theorem real_phase {n : ℕ} (p : ℝ[X]) (v : Fin n → ℂ)
    (hv : ∀ z : ℂ, aeval z p = ∏ i, (z - v i))
    (hy : ∀ y : ℝ, aeval (Complex.I*y) p ≠ 0)
    {k : ℕ} (hk : (Finset.univ.filter fun i => 0 ≤ (v i).re).card = k) (he : Even k) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ 0 ≤ θ 0 ∧ Tendsto θ atTop (𝓝 (n * (π/2) - k * π)) ∧
    ∀ y : ℝ, ∃ r : ℝ, 0 < r ∧ (aeval (Complex.I*y) p).re = r * cos (θ y) ∧
      (aeval (Complex.I*y) p).im = r * sin (θ y) := by
  have hn (i : Fin n) : (v i).re ≠ 0 := by
    intro h
    apply hy (v i).im
    rw [hv,Finset.prod_eq_zero (Finset.mem_univ i) (show Complex.I*(v i).im-v i=0 by
      apply Complex.ext <;> simp [h])]
  have hh : ∃ w : Fin n → ℂ, (∀ z : ℂ, aeval z p = ∏ i, (z-w i)) ∧
      (∀ i, (w i).re ≠ 0) ∧ (Finset.univ.filter fun i => 0 ≤ (w i).re).card = k ∧
      0 ≤ phase w 0 := by
    rcases le_total 0 (phase v 0) with h|h
    · exact ⟨v,hv,hn,hk,h⟩
    refine ⟨fun i => conj (v i), ?_, by simpa, by simpa, ?_⟩
    · intro z
      have hz := Polynomial.aeval_algHom_apply Complex.conjAe (conj z) p
      change aeval (conj (conj z)) p = conj (aeval (conj z) p) at hz
      simpa only [hv (conj z),map_prod,map_sub,starRingEnd_self_apply] using hz
    rw [start hn]
    exact neg_nonneg.mpr h
  obtain ⟨w,hw,hw',hc,hs⟩ := hh
  refine ⟨phase w,cont hw',hs, by simpa only [hc] using stop w, ?_⟩
  intro y
  rw [hw]
  exact polar hw' (hc.symm ▸ he) y

theorem phase_cross (p : ℝ[X]) (v : Fin 7 → ℂ)
    (hv : ∀ z : ℂ, aeval z p = ∏ i, (z - v i))
    (hy : ∀ y : ℝ, aeval (Complex.I*y) p ≠ 0)
    (hk : (Finset.univ.filter fun i => 0 ≤ (v i).re).card = 4)
    (h₀ : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < (aeval (Complex.I*y) p).im)
    (h₁ : ∀ᶠ y : ℝ in atTop, (aeval (Complex.I*y) p).re < 0) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧
      0 < (aeval (Complex.I*x) p).re ∧ (aeval (Complex.I*x) p).im = 0 ∧
      (aeval (Complex.I*y) p).re = 0 ∧ (aeval (Complex.I*y) p).im < 0 := by
  obtain ⟨θ,hc,hs,ht,hh⟩ := real_phase p v hv hy hk (by decide)
  have hlo : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ 0 < θ x := by
    have he := (hc.tendsto 0).eventually (lt_mem_nhds (show -π < θ 0 by linarith [pi_pos]))
    filter_upwards [self_mem_nhdsWithin,h₀,he.filter_mono nhdsWithin_le_nhds] with x hx him hθ
    obtain ⟨r,hr,_,hi⟩ := hh x
    refine ⟨hx,lt_of_not_ge fun hz => ?_⟩
    rw [hi] at him
    exact him.not_ge (mul_nonpos_of_nonneg_of_nonpos hr.le
      (sin_nonpos_of_nonpos_of_neg_pi_le hz hθ.le))
  obtain ⟨a,ha,ha'⟩ := hlo.exists
  have hhi : ∀ᶠ x : ℝ in atTop, a < x ∧ θ x < -(π/2) := by
    have he := ht.eventually (gt_mem_nhds (show (7:ℕ) * (π/2) - (4:ℕ) * π < π/2 by
      norm_num;linarith [pi_pos]))
    filter_upwards [Ioi_mem_atTop a,h₁,he] with x hx hre hθ
    obtain ⟨r,hr,heq,_⟩ := hh x
    refine ⟨hx,lt_of_not_ge fun hz => ?_⟩
    rw [heq] at hre
    exact hre.not_ge (mul_nonneg hr.le (cos_nonneg_of_neg_pi_div_two_le_of_le hz hθ.le))
  obtain ⟨b,hb,hb'⟩ := hhi.exists
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hb.le hc.continuousOn
    (show 0 ∈ Set.Icc (θ b) (θ a) from ⟨by linarith [pi_pos],ha'.le⟩)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hx.2 hc.continuousOn
    (show -(π/2) ∈ Set.Icc (θ b) (θ x) from ⟨hb'.le,by linarith [pi_pos]⟩)
  obtain ⟨r,hr,hr₁,hr₂⟩ := hh x
  obtain ⟨s,hs,hs₁,hs₂⟩ := hh y
  refine ⟨x,y,ha.trans_le hx.1,hy.1.lt_of_ne ?_,?_⟩
  · rintro rfl
    linarith [pi_pos]
  simp [hr₁,hr₂,hs₁,hs₂,hx',hy',hr,hs]

end
end MF31.Conditional
#print axioms MF31.Conditional.real_phase
#print axioms MF31.Conditional.phase_cross
