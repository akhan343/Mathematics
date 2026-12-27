module
public import RA18.RadialUpper
@[expose] public section
/-! Individual singular-value constraints at every exchange distance. -/
open Matrix Finset Real
noncomputable section
namespace RA18.Radial
variable {n r : ℕ}

def singular (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) (i : Fin r) :=
  √((outsideGram_psd U e).isHermitian.eigenvalues i)

private def profile (a : Fin r → ℝ) (t : ℝ) := ∑ i, Real.log (1 + (t * a i)^2)

private lemma profile_det (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) (t : ℝ) :
    ∏ i, (1 + (t * singular U e i)^2) = (1 + t^2 • outsideGram U e).det := by
  rw [det_formula _ (outsideGram_psd U e)]
  apply prod_congr rfl
  intro i _
  rw [singular,mul_pow,sq_sqrt ((outsideGram_psd U e).eigenvalues_nonneg i)]

private lemma upper (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) (he : (rows U e).det ≠ 0)
    (hm : ∀ f : Fin r ↪ Fin n, (rows U f).det ^ 2 ≤ (rows U e).det ^ 2)
    (t : ℝ) (ht : 0 ≤ t) : profile (singular U e) t ≤ 2*t*size n r := by
  unfold profile
  rw [← Real.log_prod (fun i _ => by positivity)]
  refine (Real.log_le_log (Finset.prod_pos (fun _ _ => by positivity)) ?_).trans
    (Real.log_exp (2*t*size n r)).le
  rw [profile_det]
  exact max_upper U e he hm t ht

private lemma lower (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) (D : ℝ)
    (hD : 0 < D) (j : ℕ) (hj : 0 < j)
    (h : ∀ t : ℝ, 0 ≤ t → (D/2)^j * (t^2)^j ≤
      (Nat.factorial j:ℝ)^2 * (1 + (t^2) • outsideGram U e).det) :
    (j:ℝ) < profile (singular U e) (2*j/√(D/2)) := by
  let t := 2*j/√(D/2)
  have ht : 0 < t := by unfold t; positivity
  have hs : (D/2) * t^2 = (2*(j:ℝ))^2 := by
    rw [show t = 2*j/√(D/2) from rfl,div_pow,sq_sqrt (by positivity)]
    field_simp
  have hpow : ((2:ℝ)^j)^2 ≤ ∏ i, (1 + (t * singular U e i)^2) := by
    rw [profile_det]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Nat.factorial j:ℝ)^2)
    refine le_trans ?_ (h t ht.le)
    rw [← mul_pow (D/2),hs,pow_right_comm (2*(j:ℝ)),mul_pow (2:ℝ) (j:ℝ),← mul_pow]
    rw [mul_comm (Nat.factorial j:ℝ)]
    have hj' : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
    gcongr
  have hz := Real.log_le_log (by positivity) hpow
  unfold profile
  rw [← Real.log_prod (fun i _ => by positivity)]
  refine lt_of_lt_of_le ?_ hz
  rw [Real.log_pow, Real.log_pow]
  push_cast
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  nlinarith only [mul_pos hj' (show 0 < 2*Real.log 2-1 by linarith [Real.log_two_gt_d9])]

private lemma tail_compare (q C : ℝ) (hq : 0 ≤ q) (hC : 1 ≤ C) (hu : C^2*q ≤ 1) :
    Real.log (1 + q) ≤ 2/C^2 * Real.log (1 + C^2*q) := by
  have hp : 0 < C := by linarith
  have hz : 0 ≤ 1 - (1 + C^2*q)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  have hb : C^2*q ≤ 2*Real.log (1+C^2*q) := by
    have he : C^2*q = (1 - (1 + C^2*q)⁻¹) * (1 + C^2*q) := by field_simp; ring
    refine he.le.trans ?_
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + C^2*q)
    linarith only [h,mul_le_mul_of_nonneg_left (show 1+C^2*q ≤ 2 by linarith only [hu]) hz]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hs : Real.log (1+q) ≤ q := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+q)]
  linarith only [hb,mul_le_mul_of_nonneg_right hs (sq_nonneg C)]

private lemma compare (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) (H : Finset (Fin r))
    (C t : ℝ) (hC : 1 ≤ C) (ht : 0 < t)
    (h : ∀ i, i ∉ H → C*t*a i ≤ 1) :
    profile a t ≤ profile a (t/C) + 2*H.card*Real.log C + 2/C^2 * profile a (C*t) := by
  have hp : 0 < C := by linarith
  have hc : 2*(H.card:ℝ)*Real.log C = ∑ i, if i ∈ H then 2*Real.log C else 0 := by
    rw [← sum_filter]
    simp
    ring
  rw [hc,profile,profile,profile,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ H
  · rw [ite_eq_left hi]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))))
    have h1 : 1 + (t * a i)^2 ≤ (1 + (t / C * a i)^2) * C^2 := by
      rw [add_mul,← mul_pow,show t / C * a i * C = t * a i by field_simp]
      nlinarith only [hC]
    apply (Real.log_le_log (by positivity) h1).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  rw [ite_eq_right hi,add_zero]
  refine le_add_of_nonneg_of_le (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) ?_
  rw [mul_assoc C t,mul_pow C]
  refine tail_compare _ C (sq_nonneg _) hC ?_
  rw [← mul_pow,← mul_assoc]
  exact pow_le_one₀ (mul_nonneg (by positivity) (ha i)) (h i hi)

theorem bands (U : Frame (Fin n) r) (ho : ortho U)
    (e : Fin r ↪ Fin n) (he : (rows U e).det ≠ 0)
    (hm : ∀ f : Fin r ↪ Fin n, (rows U f).det ^ 2 ≤ (rows U e).det ^ 2)
    (D : ℝ) (hD : 0 < D)
    (hbad : ∀ f : Fin r ↪ Fin n, (rows U f).det ≠ 0 →
      ∃ y, y ≠ 0 ∧ (D+1) * (y ⬝ᵥ y) ≤
        ((rows U f)⁻¹ *ᵥ y) ⬝ᵥ ((rows U f)⁻¹ *ᵥ y))
    (C : ℝ) (hC : 1 ≤ C) (hCs : 32*size n r ≤ C*√(D/2))
    (j : ℕ) (hj : 0 < j) (hL : 3*(n:ℝ)*((j-1:ℕ):ℝ) ≤ D)
    (H : Finset (Fin r)) (hH : 4*H.card*Real.log C ≤ j) :
    ∃ i : Fin r, i ∉ H ∧ √(D/2)/(2*C*j) < singular U e i := by
  have hp : 0 < C := by linarith
  have hsize := size_nn n r
  let t := 2*j/√(D/2)
  have ht : 0 < t := by unfold t; positivity
  have hb := lower U e D hD j hj (radial U ho e he D hD hbad j hL j le_rfl)
  by_contra! hh
  have hu : ∀ i, i ∉ H → C*t*singular U e i ≤ 1 := by
    intro i hi
    unfold t
    refine (mul_le_mul_of_nonneg_left (hh i hi) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have hh' := compare (singular U e) (fun i => sqrt_nonneg _) H C t hC ht hu
  have hx := upper U e he hm (t/C) (by positivity)
  have hy := upper U e he hm (C*t) (by positivity)
  have hsum : (j:ℝ) < 2*(t/C)*size n r + 2*H.card*Real.log C +
      2/C^2*(2*(C*t)*size n r) := by
    refine (hb.trans_le hh').trans_le ?_
    exact add_le_add (add_le_add_left hx _) (mul_le_mul_of_nonneg_left hy (by positivity))
  have heq : 2*(t/C)*size n r + 2*H.card*Real.log C +
      2/C^2*(2*(C*t)*size n r) = 12*j*size n r/(C*√(D/2)) + 2*H.card*Real.log C := by
    unfold t
    field_simp
    ring
  rw [heq] at hsum
  have hz : 12*j*size n r/(C*√(D/2)) ≤ (j:ℝ)/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hCs (show (0:ℝ) ≤ j by positivity),
      mul_nonneg (show (0:ℝ) ≤ j by positivity) hsize]
  linarith only [hsum,hz,hH]

/-- A complementary upper counting estimate for a maximum-volume basis. -/
theorem count_above (U : Frame (Fin n) r)
    (e : Fin r ↪ Fin n) (he : (rows U e).det ≠ 0)
    (hm : ∀ f : Fin r ↪ Fin n, (rows U f).det ^ 2 ≤ (rows U e).det ^ 2)
    (t : ℝ) (ht : 0 ≤ t) (H : Finset (Fin r))
    (hh : ∀ i ∈ H, 1 ≤ t * singular U e i) :
    H.card * Real.log 2 ≤ 2*t*size n r := by
  refine le_trans ?_ (upper U e he hm t ht)
  have h : ∑ _i ∈ H, Real.log 2 ≤ ∑ i ∈ H, Real.log (1 + (t * singular U e i)^2) := by
    apply sum_le_sum
    intro i hi
    exact Real.log_le_log (by norm_num) (by nlinarith only [hh i hi])
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

#print axioms count_above
#print axioms bands
end RA18.Radial
