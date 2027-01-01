module
public import MF31.Phase
public import MF31.ConditionalTrace
import all MF31.Spectral
import all MF31.Deletion
import all MF31.Row

/-! A one-ratio test in order seven via the forced downward motion of phase. -/

@[expose] public section
namespace MF31.Conditional
open Real Polynomial Matrix ComplexConjugate Filter Topology Spectral Deletion
set_option maxRecDepth 4096
noncomputable section
namespace Ratio
abbrev M := Matrix (Fin 7) (Fin 7) ℝ
private def P (A : M) (t : ℝ) : ℝ :=
  minors A 7 - minors A 5*t + minors A 3*t^2 - A.trace*t^3
private def Q (A : M) (t : ℝ) : ℝ :=
  minors A 6 - minors A 4*t + minors A 2*t^2 - t^3

private theorem av (A : M) (y : ℝ) :
    (aeval (Complex.I*y) (-A).charpoly).re = P A (y^2) ∧
    (aeval (Complex.I*y) (-A).charpoly).im = y * Q A (y^2) := by
  have hm := (-A).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hm
  have ht := Matrix.trace_eq_neg_charpoly_coeff (-A)
  rw [trace_neg,Fintype.card_fin,neg_inj] at ht
  rw [aeval_eq_sum_range,charpoly_natDegree_eq_dim,Fintype.card_fin,P,Q,ht]
  simp only [minors_eq A 2 (by decide),minors_eq A 3 (by decide),minors_eq A 4 (by decide),
    minors_eq A 5 (by decide),minors_eq A 6 (by decide),minors_eq A 7 (by decide)]
  norm_num [Finset.sum_range_succ,hm,Complex.real_smul,pow_succ]
  constructor <;> ring

private theorem start (A : M) (h : IsP A) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < (aeval (Complex.I*y) (-A).charpoly).im := by
  have hc : Continuous fun y : ℝ => Q A (y^2) := by unfold Q; fun_prop
  have ht : 0 < Q A (0^2) := by
    simpa [Q,minors_eq A 6 (by decide)] using Spectral.coeff_pos h 1 (by decide)
  have he := (hc.tendsto 0).eventually (lt_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y hy hq
  rw [(av A y).2]
  exact mul_pos hy hq

private theorem stop (A : M) (h : IsP A) :
    ∀ᶠ y : ℝ in atTop, (aeval (Complex.I*y) (-A).charpoly).re < 0 := by
  let F (y : ℝ) := minors A 7*y^6 - minors A 5*y^4 + minors A 3*y^2 - A.trace
  have hc : Continuous F := by unfold F; fun_prop
  have ht : F 0 < 0 := by
    have he := Matrix.trace_eq_neg_charpoly_coeff (-A)
    rw [trace_neg,Fintype.card_fin,neg_inj] at he
    have hg := Spectral.coeff_pos h (7-1) (by decide)
    rw [← he] at hg
    simpa [F] using hg
  have he := ((hc.tendsto 0).comp tendsto_inv_atTop_zero).eventually (gt_mem_nhds ht)
  filter_upwards [Ioi_mem_atTop 0,he] with y hy hq
  have hn : 0 < y := hy
  rw [(av A y).1,show P A (y^2) = y^6 * F y⁻¹ by
    unfold P F
    field_simp]
  exact mul_neg_of_pos_of_neg (by positivity) hq

private theorem norm_sq (A : M) (y : ℝ) :
    (aeval (Complex.I*y) (-A).charpoly).re^2 + (aeval (Complex.I*y) (-A).charpoly).im^2 =
      (-(A*A)).charpoly.eval (y^2) := by
  rw [eval_shift,eval_charpoly,sub_neg_eq_add,scalar_apply,← smul_one_eq_diagonal]
  have he := congrArg Complex.re (congrArg Matrix.det (shifted_mul A y))
  rw [Matrix.det_mul,← conj_shift,← RingHom.map_det] at he
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at he
  convert he using 1
  ring

private theorem norm_lower (A : M) (h : IsP (A*A)) (y : ℝ) (hy : 0 < y) :
    minors A 7 ^ 2 < (-(A*A)).charpoly.eval (y^2) ∧
    y^14 < (-(A*A)).charpoly.eval (y^2) := by
  have hm := (-(A*A)).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hm
  have he : (-(A*A)).charpoly.coeff 0 = minors A 7 ^ 2 := by
    rw [minors_eq A 7 (by decide),Nat.sub_self, coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero,eval_charpoly,eval_charpoly,map_zero,zero_sub,zero_sub,
      neg_neg,neg_neg,det_mul,sq]
  have hp : 0 < (-(A*A)).charpoly.coeff 0 := Spectral.coeff_pos h 0 (by decide)
  have h1 := Spectral.coeff_pos h 1 (by decide)
  have h2 := Spectral.coeff_pos h 2 (by decide)
  have h3 := Spectral.coeff_pos h 3 (by decide)
  have h4 := Spectral.coeff_pos h 4 (by decide)
  have h5 := Spectral.coeff_pos h 5 (by decide)
  have h6 := Spectral.coeff_pos h 6 (by decide)
  rw [eval_eq_sum_range,charpoly_natDegree_eq_dim,Fintype.card_fin]
  norm_num [Finset.sum_range_succ,hm]
  rw [← he]
  constructor <;> linarith only [hp,mul_pos h1 (pow_pos hy 2),mul_pos h2 (pow_pos hy 4),
    mul_pos h3 (pow_pos hy 6),mul_pos h4 (pow_pos hy 8),mul_pos h5 (pow_pos hy 10),
    mul_pos h6 (pow_pos hy 12),pow_pos hy 14]

private theorem windows (A : M) (h : IsP2 A) (hu : ¬ Stable A) :
    ∃ t T : ℝ, 0 < t ∧ t < T ∧
      minors A 7 < P A t ∧ Q A t = 0 ∧ P A T = 0 ∧ Q A T < -T^3 := by
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  have hc := (seven_constraints A h hu).1
  rw [Cube.badCount_eq A v hv] at hc
  have hy (y : ℝ) : aeval (Complex.I*y) (-A).charpoly ≠ 0 := by
    intro hz
    rw [eval_shift] at hz
    have hh := Row.inner (n:=6) h 0 y
    simp [hz] at hh
  obtain ⟨x,y,hx,hxy,hx₁,hx₂,hy₁,hy₂⟩ :=
    phase_cross _ v hv hy hc (start A h.1) (stop A h.1)
  have hy' := hx.trans hxy
  have hx₃ := (norm_lower A h.2 x hx).1
  have hy₃ := (norm_lower A h.2 y hy').2
  rw [← norm_sq,hx₂,zero_pow (by decide : 2 ≠ 0),add_zero] at hx₃
  rw [← norm_sq,hy₁,zero_pow (by decide : 2 ≠ 0),zero_add] at hy₃
  refine ⟨x^2,y^2,by positivity,by nlinarith,?_,?_,?_,?_⟩
  · rw [← (av A x).1]
    nlinarith
  · rw [(av A x).2] at hx₂
    exact (mul_eq_zero.mp hx₂).resolve_left hx.ne'
  · rwa [← (av A y).1]
  · apply (mul_lt_mul_iff_right₀ hy').mp
    rw [← (av A y).2,show y * -(y^2)^3 = -(y^7) by ring]
    have hn : 0 < y^7 := by positivity
    nlinarith

theorem gap (A : M) (hp : IsP2 A) (hu : ¬ Stable A) :
    minors A 2 * minors A 3 < A.trace * minors A 4 := by
  obtain ⟨t,T,ht,hT,h1,h2,h3,h4⟩ := windows A hp hu
  have ht' := ht.trans hT
  have hg : 0 < minors A 7 := by
    rw [minors_eq _ _ (by decide)]
    exact Spectral.coeff_pos hp.1 _ (by decide)
  have hb : 0 < minors A 2 := by
    rw [minors_eq _ _ (by decide)]
    exact Spectral.coeff_pos hp.1 _ (by decide)
  have ha : 0 < A.trace := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    have hh := hp.1 {i} (Finset.singleton_nonempty _)
    rw [principalMinor_def,det_unique,submatrix_apply] at hh
    simpa using hh
  unfold P at h1 h3
  unfold Q at h2 h4
  have h₁ : minors A 3 < A.trace * (t+T) := by
    have h₀ : 0 < minors A 3*t - A.trace*t^2 - minors A 5 := by
      apply (mul_lt_mul_iff_right₀ ht).mp
      linarith only [h1]
    have h₀' : minors A 3*T - A.trace*T^2 - minors A 5 < 0 := by
      apply (mul_lt_mul_iff_right₀ ht').mp
      linarith only [h3,hg]
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hT)).mp
    linarith only [h₀,h₀']
  have h₂ : minors A 2 * (t+T) < minors A 4 := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hT)).mp
    linarith only [h2,h4,pow_pos ht 3]
  linarith only [mul_lt_mul_of_pos_left h₁ hb,mul_lt_mul_of_pos_left h₂ ha]

end Ratio

theorem seven_strict (A : Matrix (Fin 7) (Fin 7) ℝ) (hp : IsP2 A) :
    (Stable A ∧ 2 * A.trace * minors A 4 < minors A 2 * minors A 3) ∨
      (¬ Stable A ∧ minors A 2 * minors A 3 < A.trace * minors A 4) := by
  by_cases hs : Stable A
  · have hh := even_sum_lt A hp hs 3 (by decide) (by decide) (by decide)
    norm_num at hh
    exact Or.inl ⟨hs,by linarith⟩
  exact Or.inr ⟨hs, Ratio.gap A hp hs⟩

theorem seven_ratio (A : Matrix (Fin 7) (Fin 7) ℝ) (hp : IsP2 A) :
    Stable A ↔ A.trace * minors A 4 ≤ minors A 2 * minors A 3 := by
  rcases seven_strict A hp with ⟨hs,hl⟩|⟨hu,hr⟩
  · have hb : 0 < minors A 2 := by
      rw [minors_eq _ _ (by decide)]
      exact Spectral.coeff_pos hp.1 _ (by decide)
    have hc : 0 < minors A 3 := by
      rw [minors_eq _ _ (by decide)]
      exact Spectral.coeff_pos hp.1 _ (by decide)
    exact iff_of_true hs (by linarith only [hl,mul_pos hb hc])
  exact iff_of_false hu hr.not_ge
end
end MF31.Conditional
#print axioms MF31.Conditional.seven_strict
#print axioms MF31.Conditional.seven_ratio
