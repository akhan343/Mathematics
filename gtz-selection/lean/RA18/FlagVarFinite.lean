module
public import RA18.FlagVarEta
@[expose] public section

/-! An explicit finite lower bound for the variance expression. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ}

def loss : ℝ := 19600000000 * 8^40

theorem loss_pos : 0 < loss := by unfold loss; positivity

private theorem scale_aggregate (a m t z : ℝ)
    (ht : 0 < t) (hm : 0 < m)
    (hb : m ≤ 19600000000 * (4*(2/t))^40 * a)
    (he : a*t^2 ≤ z*m) : t^42 ≤ loss*z := by
  apply le_of_mul_le_mul_right _ hm
  calc
    _ ≤ t^42 * (19600000000 * (4*(2/t))^40 * a) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 19600000000 * (t * (4*(2/t)))^40 * (a*t^2) := by
      rw [mul_pow]
      ring
    _ = loss * (a*t^2) := by rw [show t * (4*(2/t)) = 8 from by field_simp; ring,loss]
    _ ≤ loss * (z*m) := mul_le_mul_of_nonneg_left he loss_pos.le
    _ = _ := (mul_assoc _ _ _).symm

theorem quantitative (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (hr : 20 ≤ r) (hm : r+20 ≤ Fintype.card ι) :
    C A 1 ^ 42 ≤ loss * (C A 2 - C A 1 ^ 2 + 3 * rho (Fintype.card ι) r) := by
  rcases (C_nn A (by omega) 1).eq_or_lt with hz|ht
  · rw [← hz,zero_pow (by decide),zero_pow (by decide),sub_zero]
    exact mul_nonneg loss_pos.le (add_nonneg (C_nn A (by omega) 2)
      (mul_nonneg (by norm_num) (scale_bounds hr hm).2.1.le))
  obtain ⟨x,hx,he,h⟩ := choose_scale hr hm _ ht (C_one_le A ha hr hm)
  exact scale_aggregate _ _ _ _ ht (M_pos A ha) (h.aggregate A ha hx)
    (eta_le A ha hr hm x he)

theorem finite_variance (A : Frame ι r) (ha : Aᵀ * A = 1)
    (hr : 20 ≤ r) (hm : r+20 ≤ Fintype.card ι) :
    C A 1 ^ 42 / loss - 3 * rho (Fintype.card ι) r ≤ C A 2 - C A 1 ^ 2 := by
  have he : isotropic A (fun _ => 1) := by
    unfold isotropic
    simp only [one_smul]
    rw [← ha]
    ext i j : 1
    simp only [Matrix.sum_apply,vecMulVec_apply,Matrix.mul_apply,transpose_apply]
  rw [sub_le_iff_le_add,div_le_iff₀ loss_pos,mul_comm _ loss]
  exact quantitative A he hr hm

theorem rho_eq (hr : 20 ≤ r) (hm : r+20 ≤ n) :
    rho n r = (r:ℝ)⁻¹ + ((n-r:ℕ):ℝ)⁻¹ := by
  have hp : (0:ℝ) < r := by exact_mod_cast show 0 < r by omega
  have hq : (0:ℝ) < (n:ℝ) - r := sub_pos.mpr (by exact_mod_cast show r < n by omega)
  rw [rho,scale,Nat.cast_sub (by omega : r ≤ n)]
  field_simp
  ring

#print axioms finite_variance
end RA18.Volume.FlagVar
