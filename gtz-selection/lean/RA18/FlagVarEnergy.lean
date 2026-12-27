module
public import RA18.FlagVarResidual
@[expose] public section

/-! The exact second-moment expression for the first residual. -/
noncomputable section
open Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

omit [DecidableEq ι] in
theorem energy_sub (s : ℕ) (f g : Finset ι → ℝ) :
    energy s (f - g) = energy s f - 2 * pairing s f g + energy s g := by
  simp only [energy,pairing,Pi.sub_apply,sub_sq,Finset.mul_sum,← sum_sub_distrib,
    ← sum_add_distrib,mul_assoc]

omit [DecidableEq ι] in
theorem energy_sum (s : ℕ) (f g : Finset ι → ℝ) :
    energy s (f + g) ≤ 2 * energy s f + 2 * energy s g := by
  simp only [energy,Pi.add_apply,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  nlinarith only [sq_nonneg (f S-g S)]

omit [DecidableEq ι] in
theorem energy_dist (s : ℕ) (f g : Finset ι → ℝ) (a : ℝ) :
    energy s (fun S => f S - a*g S) ≤ 2 * energy s f + 2 * a^2 * energy s g := by
  simp only [energy,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  nlinarith only [sq_nonneg (f S+a*g S)]

theorem energy_commute (s : ℕ) (x : ℝ) (f : Finset ι → ℝ) :
    energy (s+1+1) (up x f) = energy s (down x f) +
      shift (Fintype.card ι) (s+1) x * energy (s+1) f := by
  rw [← pairing_self,← adjoint,← pairing_self,adjoint x s,pairing_swap (s+1) _ f]
  simp only [pairing,energy,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [commute,(mem_powersetCard.mp hS).2]
  ring

theorem energy_cross (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (x : ℝ) (hr : 0 < r) :
    pairing r (up x (level A x 1)) (level A x 0) = energy (r-1) (level A x 1) := by
  have h := adjoint x (r-1) (level A x 1) (level A x 0)
  rw [show r-1+1=r by omega] at h
  rw [← h,← pairing_self]
  refine sum_congr rfl fun S hS => ?_
  rw [down_level A ha x 0 hr S (mem_powersetCard.mp hS).2]

theorem energy_residual (A : Frame ι r) (ha : isotropic A (fun _ => 1))
    (x : ℝ) (hr : 2 ≤ r) :
    energy r (residual A x 0) =
      4*(x^2)^2*M A 2 + (shift (Fintype.card ι) (r-1) x-2)*x^2*M A 1 + M A 0 := by
  have h := energy_commute (r-2) x (level A x 1)
  rw [show r-2+1=r-1 by omega,show r-1+1=r by omega,
    down_level_energy A ha x 1 (by omega),energy_level,energy_level] at h
  have h0 : energy r (level A x 0) = M A 0 := by
    simpa using energy_level A x 0
  rw [residual,energy_sub,energy_cross A ha x (by omega),energy_level,h0,h]
  norm_num [Nat.factorial]
  ring

def err (n : ℕ) (x : ℝ) : ℝ := n * x^2

def eta (A : Frame ι r) (x : ℝ) :=
  energy r (residual A x 0) + err (Fintype.card ι) x ^2 * M A 0

theorem eta_nn (A : Frame ι r) (x : ℝ) : 0 ≤ eta A x :=
  add_nonneg (energy_nn _ _) (mul_nonneg (sq_nonneg _) (M_nn _ _))

theorem shift_sq (n s : ℕ) (hs : s ≤ n) (x : ℝ) : shift n s x ^2 ≤ err n x ^2 := by
  have h : (s:ℝ) ≤ n := by exact_mod_cast hs
  rw [shift,err,mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) s)]

#print axioms energy_residual
end RA18.Volume.FlagVar
