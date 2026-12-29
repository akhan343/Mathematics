module

public import FR11.General
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The extended differential of a complex measurement map

Half-differentials of the quadratic measurements together with the global
phase coordinate are injective at each nonzero signal.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

namespace FR11

variable {d m : ℕ}

theorem tangent_injective {A : Family ℂ d m} (hA : ∀ j, (A j).IsHermitian)
    (hr : Retrieves A) {x y : Fin d → ℂ} (hx : x ≠ 0)
    (h : ∀ j, (star x ⬝ᵥ (A j *ᵥ y)).re = 0) (hi : (star x ⬝ᵥ y).im = 0) :
    y = 0 := by
  have he : quad A (x + y) = quad A (x - y) := by
    funext j
    have hc : star x ⬝ᵥ (A j *ᵥ y) + star y ⬝ᵥ (A j *ᵥ x) = 0 := by
      rw [← (hA j).star_dotProduct_mulVec_comm x y, Complex.star_def, Complex.add_conj, h]
      simp
    simp only [quad, star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub]
    linear_combination 2 * hc
  have hp := hr _ _ he
  have hn := congrArg Matrix.trace (lift_eq_iff_phase.mpr hp)
  simp only [lift, trace_vecMulVec] at hn
  rw [dotProduct_comm (x + y), dotProduct_comm (x - y)] at hn
  simp only [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub] at hn
  have hs : star x ⬝ᵥ y + star y ⬝ᵥ x = 0 := by linear_combination hn / 2
  have hxy : star x ⬝ᵥ y = 0 := by
    rw [Matrix.star_dotProduct y x, Complex.star_def, Complex.conj_eq_iff_im.mpr hi] at hs
    linear_combination hs / 2
  obtain ⟨c, _, hc⟩ := hp
  have hh := congrArg (fun z => star x ⬝ᵥ z) hc
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_add, hxy, sub_zero, add_zero,
    smul_eq_mul] at hh
  have hc1 : c = 1 := mul_right_cancel₀ (show star x ⬝ᵥ x ≠ 0 from
    mt dotProduct_star_self_eq_zero.mp hx) (hh.symm.trans (one_mul _).symm)
  rw [hc1, one_smul] at hc
  funext i
  have hci := congrFun hc i
  simp only [Pi.sub_apply, Pi.add_apply] at hci
  change y i = 0
  linear_combination -hci / 2

end FR11
