module

public import FR11.Sphere
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A positive definite realization of the same measurement count

Replacing a single coordinate by the denominator of a stereographic
projection gives a positive definite member. A triangular change of basis
then makes every measurement positive definite.
-/

@[expose] public section
noncomputable section
open Finset Matrix

namespace FR11.Eight
open Certificate

theorem w_min (a : Fin 12) : (2 : ℝ) ≤ w a := by
  have hh : ∀ i : Fin 12, 2 ≤ w i := by decide +kernel
  exact_mod_cast hh a

theorem w_pole : (w 2 : ℝ) = 8 := by
  have ht : w 2 = 8 := by decide +kernel
  rw [ht]
  norm_num

theorem component_bound (x : Vec 8) (a : Fin 12) :
    -(6 * energy x) ≤ quad family x a ∧ quad family x a ≤ 6 * energy x := by
  have h : (w a : ℝ) * (quad family x a)^2 ≤ size (quad family x) := by
    exact single_le_sum (f := fun j => (w j : ℝ) * (quad family x j)^2)
      (fun j _ => mul_nonneg (by linarith [w_min j]) (sq_nonneg _)) (mem_univ a)
  rw [radius] at h
  have q := mul_le_mul_of_nonneg_right (w_min a) (sq_nonneg (quad family x a))
  constructor <;> nlinarith [energy_nonneg x]

def pole : Matrix (Fin 8) (Fin 8) ℝ :=
  (3 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - family 2

def den (x : Vec 8) : ℝ := 3 * energy x - quad family x 2

theorem pole_value (x : Vec 8) : star x ⬝ᵥ (pole *ᵥ x) = den x := by
  simp only [pole, den, quad, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self]

set_option maxHeartbeats 2000000 in
theorem pole_identity (x : Vec 8) :
    6 * energy x - energy (family 2 *ᵥ x) =
      (x 0 - x 7)^2 + (x 0 - x 7 + x 3)^2 + 4 * (x 3)^2 +
        3 * (x 1 - x 6)^2 + 3 * (x 4)^2 := by
  have hi : data (Fin.castAdd 12 (2 : Fin 12)) =
      ![![0,-1,1,0,1,0,-1,0],
        ![-1,0,0,0,0,-1,0,-1],
        ![1,0,0,0,0,-2,0,1],
        ![0,0,0,0,-1,0,0,0],
        ![1,0,0,-1,0,0,0,-1],
        ![0,-1,-2,0,0,0,-1,0],
        ![-1,0,0,0,0,-1,0,-1],
        ![0,-1,1,0,-1,0,-1,0]] := by rfl
  simp only [energy, mulVec, dotProduct, family, prefixFamily, toFamily, of_apply, hi]
  norm_num [Fin.sum_univ_succ]
  ring

theorem den_lower (x : Vec 8) : energy x ≤ 2 * den x := by
  have hb : energy (family 2 *ᵥ x) ≤ 6 * energy x := by
    nlinarith [pole_identity x, sq_nonneg (x 0 - x 7), sq_nonneg (x 0 - x 7 + x 3),
      sq_nonneg (x 1 - x 6), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hc := energy_nonneg (family 2 *ᵥ x - (2 : ℝ) • x)
  rw [← dot_self, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm _ x,
    dot_self, dot_self] at hc
  simp only [smul_eq_mul] at hc
  simp only [den, quad, star_trivial]
  linarith

theorem den_pos {x : Vec 8} (h : x ≠ 0) : 0 < den x := by
  linarith [den_lower x, energy_pos h]

theorem pole_positive : pole.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · exact (isHermitian_one.smul (show IsSelfAdjoint (3 : ℝ) from star_trivial _)).sub (hermitian 2)
  · intro x hx
    rw [pole_value]
    exact den_pos hx

/-- Keep the denominator and add thirteen copies to each of the other forms. -/
def definite : Family ℝ 8 12 :=
  fun a => if a = 2 then pole else (13 : ℝ) • pole + family a

theorem definite_value (x : Vec 8) (a : Fin 12) :
    quad definite x a = if a = 2 then den x else 13 * den x + quad family x a := by
  by_cases ha : a = 2
  · simpa only [quad, definite, ha, ite_true] using pole_value x
  · simp only [quad, definite, ite_eq_right ha, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, pole_value]

theorem all_positive (a : Fin 12) : (definite a).PosDef := by
  by_cases ha : a = 2
  · simpa only [definite, ha, ite_true] using pole_positive
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [definite, ite_eq_right ha]
    exact (pole_positive.isHermitian.smul (show IsSelfAdjoint (13 : ℝ) from
      star_trivial _)).add (hermitian a)
  · intro x hx
    change 0 < quad definite x a
    rw [definite_value, ite_eq_right ha]
    linarith [(component_bound x a).1, den_lower x, energy_pos hx]

def otherSize (z : Vec 12) : ℝ :=
  ∑ a ∈ univ.erase (2 : Fin 12), (w a : ℝ) * z a ^ 2

/-- Inverse stereographic formula without division, also valid at zero. -/
theorem missing_coordinate (x : Vec 8) :
    otherSize (quad family x) = 8 * den x * (den x + 2 * quad family x 2) := by
  have h := radius x
  unfold size at h
  rw [← add_sum_erase _ _ (mem_univ (2 : Fin 12)), w_pole] at h
  unfold otherSize den
  linarith

theorem definite_retrieves : Retrieves definite := by
  intro x y he
  have hp : den x = den y := by
    simpa only [definite_value, ite_true] using congrFun he 2
  have hr : ∀ a, a ≠ 2 → quad family x a = quad family y a := by
    intro a ha
    have hn := congrFun he a
    rw [definite_value, definite_value, ite_eq_right ha, ite_eq_right ha, hp] at hn
    exact add_left_cancel hn
  by_cases hz : den x = 0
  · have hx : x = 0 := by
      by_contra h
      exact (den_pos h).ne' hz
    have hy : y = 0 := by
      by_contra h
      exact (den_pos h).ne' (hp.symm.trans hz)
    exact phase_real_iff.mpr (.inl (hy.trans hx.symm))
  have ho : otherSize (quad family x) = otherSize (quad family y) := by
    apply sum_congr rfl
    intro a ha
    rw [hr a (mem_erase.mp ha).1]
  rw [missing_coordinate, missing_coordinate, ← hp] at ho
  have hc := mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hz) ho
  apply retrieves
  funext a
  by_cases ha : a = 2
  · subst a
    linarith
  exact hr a ha

/-- Exact attainment of the weighted stability constant on a coordinate plane. -/
theorem lower_sharp :
    ∃ x y : Vec 8, energy x = 1 ∧ energy y = 1 ∧ size (forms family x y) = 12 := by
  refine ⟨Pi.single 2 1, Pi.single 3 1, ?_, ?_, ?_⟩
  · rw [← dot_self]; simp
  · rw [← dot_self]; simp
  have h : ∑ a, w a * (tensor a 2 3)^2 = 12 := by
    rw [Fin.sum_univ_def]
    decide +kernel
  simp only [size, forms, single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one]
  change ∑ a, (w a : ℝ) * ((tensor a 2 3 : ℝ))^2 = 12
  exact_mod_cast h

end FR11.Eight

