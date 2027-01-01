module
public import MF31.ConditionalTrace
public import MF31.Septic
public import MF31.SevenRepeated
public import MF31.Seven
import all MF31.Deletion
import all MF31.Row
import all MF31.Spectral

/-! The necessary coefficient estimates give an exact criterion in dimension seven. -/
@[expose] public section
namespace MF31.Conditional
open Polynomial Matrix Deletion
noncomputable section
variable {n : ℕ}

private theorem full (A : Matrix (Fin n) (Fin n) ℝ) :
    (-A).charpoly.coeff 0 = A.det := by
  rw [coeff_zero_eq_eval_zero,eval_charpoly,map_zero,zero_sub,neg_neg]

theorem first_minor [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    minors A 1 = A.trace := by
  rw [minors_eq _ _ (Nat.pos_of_ne_zero (NeZero.ne n))]
  have ht := Matrix.trace_eq_neg_charpoly_coeff (-A)
  rw [trace_neg,Fintype.card_fin] at ht
  exact (neg_inj.mp ht).symm

theorem char_inverse (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP A) :
    C A.det * (-A⁻¹).charpoly = (-A).charpoly.reverse := by
  have h₀ := Spectral.coeff_pos h 0 (Nat.zero_le _)
  rw [full] at h₀
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr h₀.ne'
  have hne : (-A)⁻¹ = -A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [neg_mul_neg,Matrix.mul_nonsing_inv _ hu])
  have hu' : IsUnit (-A) := ((Matrix.isUnit_iff_isUnit_det A).mpr hu).neg
  rw [← hne,charpoly_inv _ hu',← reverse_charpoly,det_neg,Ring.inverse_eq_inv,
    show (-1 : ℝ[X]) ^ Fintype.card (Fin n) = C ((-1 : ℝ) ^ Fintype.card (Fin n)) by simp,
    ← mul_assoc,← mul_assoc,mul_comm (C A.det),← map_mul,← map_mul,
    mul_inv_cancel₀ (by exact mul_ne_zero (by simp) h₀.ne'),map_one,one_mul]

theorem minors_inv (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP A)
    (k : ℕ) (hk : k ≤ n) : A.det * minors A⁻¹ k = minors A (n-k) := by
  have hh := congrArg (fun p : ℝ[X] => p.coeff (n-k)) (char_inverse A h)
  simp only [coeff_C_mul,coeff_reverse,charpoly_natDegree_eq_dim,Fintype.card_fin,
    revAt_le (by omega : n-k ≤ n)] at hh
  rwa [minors_eq _ _ hk,minors_eq _ _ (by omega)]

theorem stable_inv (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP A)
    (hs : Stable A) : Stable A⁻¹ := by
  rw [stable_iff] at hs ⊢
  refine ⟨(-A⁻¹).charpoly_monic.ne_zero,?_⟩
  intro z hz
  have he : aeval z (-A).charpoly.reverse = 0 := by
    rw [← char_inverse _ h,map_mul,hz,mul_zero]
  have hn : z ≠ 0 := by
    rintro rfl
    rw [aeval_def,eval₂_at_zero,coeff_reverse,revAt_le (Nat.zero_le _),Nat.sub_zero,
      (-A).charpoly_monic.coeff_natDegree,map_one] at he
    exact one_ne_zero he
  let :=  invertibleOfNonzero (inv_ne_zero hn)
  have hrev := eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ (-A).charpoly
  rw [invOf_eq_inv,inv_inv] at hrev
  have hlt := hs.2 _ (hrev.mp he)
  rw [Complex.inv_re,div_lt_iff₀ (Complex.normSq_pos.mpr hn),zero_mul] at hlt
  exact hlt

theorem dual_sum_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hs : Stable A) (k : ℕ) (hk : 2 ≤ k) (hl : k ≤ n) :
    (k:ℝ)*minors A (n-k)*minors A n < minors A (n-1)*minors A (n-(k-1)) := by
  have : NeZero n := ⟨by omega⟩
  have ht := all_sum_lt A⁻¹ hp.inv (stable_inv A hp.1 hs) k hk hl
  rw [← first_minor] at ht
  have h₀ := Spectral.coeff_pos hp.1 0 (Nat.zero_le _)
  rw [full] at h₀
  rw [← minors_inv A hp.1 k hl, ← minors_inv A hp.1 1 (by omega),
    ← minors_inv A hp.1 (k-1) (by omega),minors_eq A n le_rfl,Nat.sub_self,full]
  convert mul_lt_mul_of_pos_left ht (sq_pos_of_pos h₀) using 1 <;> ring

theorem seven_of_bounds (A : Matrix (Fin 7) (Fin 7) ℝ) (hp : IsP2 A)
    (h3 : 3 * minors A 3 ≤ A.trace * minors A 2)
    (h4 : 2 * A.trace * minors A 4 ≤ minors A 2 * minors A 3)
    (h7 : 7 * minors A 7 ≤ A.trace * minors A 6)
    (h5 : 5 * minors A 2 * minors A 7 ≤ minors A 6 * minors A 3) :
    Stable A := by
  by_contra hu
  have hc := (seven_constraints A hp hu).1
  have hy (y : ℝ) : aeval (Complex.I*y) (-A).charpoly ≠ 0 := by
    intro hz
    rw [eval_shift] at hz
    have hh := Row.inner (n:=6) hp 0 y
    simp [hz] at hh
  rw [← first_minor A] at h3 h4 h7
  simp only [minors_eq A 1 (by decide), minors_eq A 2 (by decide), minors_eq A 3 (by decide),
    minors_eq A 4 (by decide), minors_eq A 6 (by decide), minors_eq A 7 (by decide)] at h3 h4 h7 h5
  rw [mul_comm _ ((-A).charpoly.coeff (7-3))] at h5
  norm_num at h3 h4 h7 h5
  exact septic _ (-A).charpoly_monic (by simp) hy
    (Spectral.coeff_pos hp.1 6 (by decide)) (Spectral.coeff_pos hp.1 5 (by decide))
    (Spectral.coeff_pos hp.1 4 (by decide)) (Spectral.coeff_pos hp.1 2 (by decide))
    (Spectral.coeff_pos hp.1 1 (by decide)) (Spectral.coeff_pos hp.1 0 (by decide))
    h3 h4 h7 h5 hc

theorem seven_iff (A : Matrix (Fin 7) (Fin 7) ℝ) (hp : IsP2 A) :
    Stable A ↔ 3 * minors A 3 < A.trace * minors A 2 ∧
      2 * A.trace * minors A 4 < minors A 2 * minors A 3 ∧
      7 * minors A 7 < A.trace * minors A 6 ∧
      5 * minors A 2 * minors A 7 < minors A 6 * minors A 3 := by
  constructor
  · intro hs
    refine ⟨?_,?_,?_,?_⟩
    · simpa using all_sum_lt A hp hs 3 (by decide) (by decide)
    · have hh := even_sum_lt A hp hs 3 (by decide) (by decide) (by decide)
      norm_num at hh
      linarith
    · simpa using all_sum_lt A hp hs 7 (by decide) (by decide)
    · simpa using dual_sum_lt A hp hs 5 (by decide) (by decide)
  rintro ⟨h3,h4,h7,h5⟩
  exact seven_of_bounds A hp h3.le h4.le h7.le h5.le

end
end MF31.Conditional

#print axioms MF31.Conditional.dual_sum_lt
#print axioms MF31.Conditional.seven_of_bounds
#print axioms MF31.Conditional.seven_iff
