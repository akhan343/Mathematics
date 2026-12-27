module
public import RA18.FlagVarRatio
@[expose] public section

/-! Normalize the residual energy by the zeroth and first moments. -/
noncomputable section
open Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ}

theorem scaled_energy (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (hr : 20 ≤ r) (hm : r+20 ≤ Fintype.card ι) (x : ℝ)
    (hx : x^2*C A 1 = (scale (Fintype.card ι) r)⁻¹) :
    eta A x * C A 1 ^ 2 =
      (C A 2-C A 1 ^ 2 + (shift (Fintype.card ι) (r-1) x + err (Fintype.card ι) x ^ 2) *
        C A 1 ^ 2) * M A 0 := by
  have hs := lt_of_lt_of_le zero_lt_one (scale_bounds hr hm).1
  have hp := M_pos A ha
  have h₁ : x^2 * M A 1 = M A 0 := by
    have he := hx
    simp only [C,Nat.factorial_one,Nat.cast_one,one_pow,one_mul,pow_one] at he
    field_simp at he
    exact he
  have h₂ : 4*(x^2)^2*M A 2 * C A 1 ^ 2 = C A 2 * M A 0 := by
    rw [show C A 2 = 4*M A 2/(scale (Fintype.card ι) r ^ 2 * M A 0) by
      norm_num [C,Nat.factorial]]
    calc
      _ = 4 * M A 2 * (x^2 * C A 1)^2 := by ring
      _ = _ := by rw [hx]; field_simp
  rw [eta,energy_residual A ha x (by omega),
    mul_assoc (shift (Fintype.card ι) (r-1) x - 2) (x^2),h₁]
  linear_combination h₂

private theorem small_error (n r : ℕ) (x t : ℝ)
    (hu : t ≤ 2) (hx : x^2*t = (scale n r)⁻¹)
    (hp : 0 < rho n r) (hq : rho n r ≤ 1) :
    (shift n (r-1) x + err n x ^ 2) * t ^ 2 ≤ 3 * rho n r := by
  have he : err n x * t = rho n r := by
    rw [err,mul_assoc,hx,rho,div_eq_mul_inv]
  have hs : shift n (r-1) x ≤ err n x := by
    rw [shift,err]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)
  calc
    _ ≤ (err n x + err n x ^ 2) * t^2 :=
      mul_le_mul_of_nonneg_right (add_le_add_left hs _) (sq_nonneg _)
    _ = rho n r * (t + rho n r) := by rw [← he]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hu hq) hp.le]

theorem eta_le (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (hr : 20 ≤ r) (hm : r+20 ≤ Fintype.card ι) (x : ℝ)
    (hx : x^2*C A 1 = (scale (Fintype.card ι) r)⁻¹) :
    eta A x * C A 1 ^ 2 ≤
      (C A 2-C A 1 ^ 2 + 3 * rho (Fintype.card ι) r) * M A 0 := by
  rw [scaled_energy A ha hr hm x hx]
  have h := (scale_bounds hr hm).2
  have he := small_error _ _ _ _ (C_one_le A ha hr hm) hx h.1 h.2
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (M_nn _ _)

#print axioms eta_le
end RA18.Volume.FlagVar
