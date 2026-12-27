module
public import Mathlib
@[expose] public section
/-! The second Maclaurin inequality in dimension three. -/
open Finset Matrix Unitary
noncomputable section
namespace RA18.Fourth

private lemma amgm_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ ((x+y+z)/3)^3 := by
  linarith only [mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*(x+y)+z by positivity),
    mul_nonneg hz (sq_nonneg (x-y))]

private lemma trace_sq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.IsHermitian) :
    (R * R).trace = ∑ i, (hR.eigenvalues i)^2 := by
  conv_lhs =>
    rw [hR.spectral_theorem, ← map_mul, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

theorem maclaurin {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.PosSemidef) :
    0 ≤ R.trace ^ 2 - (R * R).trace ∧
    R.det ^ 2 ≤ ((R.trace ^ 2 - (R * R).trace) / 6)^3 := by
  rw [trace_sq hR.1, hR.1.trace_eq_sum_eigenvalues, hR.1.det_eq_prod_eigenvalues]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty, sum_empty, prod_empty,
    add_zero, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, RCLike.ofReal_real_eq_id, id_eq]
  have h0 := hR.eigenvalues_nonneg 0
  have h1 := hR.eigenvalues_nonneg 1
  have h2 := hR.eigenvalues_nonneg 2
  constructor
  · linarith only [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  · linarith only [amgm_cube (mul_nonneg h0 h1) (mul_nonneg h1 h2) (mul_nonneg h2 h0)]

end RA18.Fourth
