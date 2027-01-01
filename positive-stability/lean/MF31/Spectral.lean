module

public import MF31.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# An unstable four-dimensional matrix forces unstable triples

Use the cofactor identity at the two frequencies with squared values given
by the relevant coefficient ratio and by a principal cubic's linear coefficient.
No root continuity or hypothesis on the square of a deletion is needed.
-/

@[expose] public section

namespace MF31
open Matrix Polynomial ComplexConjugate
noncomputable section
namespace Spectral

/-- Factor off a conjugate pair algebraically. The last identity has a
definite sign even for a repeated root or a purely imaginary pair. -/
private theorem quartic {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (z : ℂ) (hx : 0 ≤ z.re)
    (hz : z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d = 0) :
    a * b * c - c ^ 2 - a ^ 2 * d ≤ 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hy : z.im ≠ 0 := by
    intro h
    have hp : 0 < z.re ^ 4 + a * z.re ^ 3 + b * z.re ^ 2 + c * z.re + d := by positivity
    rw [h] at hre
    linarith
  let u := 2 * z.re
  let p := a + u
  let r := z.re ^ 2 + z.im ^ 2
  let q := b + u * p - r
  have hc' : c = p * r - u * q := by
    apply mul_right_cancel₀ hy
    unfold q r p u
    linear_combination him
  have hd' : d = q * r := by
    rw [hc'] at hre
    unfold q r p u at hre ⊢
    linear_combination hre
  have he : a * b * c - c ^ 2 - a ^ 2 * d =
      -(p * u * ((r - q) ^ 2 + a * c)) := by
    rw [hc', hd']
    unfold q p
    ring
  rw [he]
  exact neg_nonpos.mpr (by unfold p u; positivity)

variable {n : ℕ}

private theorem restrictP {k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A)
    (e : Fin k → Fin n) (he : Function.Injective e) : IsP (A.submatrix e e) := by
  let g : Fin k ↪ Fin n := ⟨e, he⟩
  intro s hs
  rw [show e = ⇑g from rfl, principalMinor_submatrix]
  exact h _ (show (s.map g).Nonempty from hs.map)

/-- Strict positivity includes the leading and constant coefficients. -/
theorem coeff_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) (j : ℕ) (hj : j ≤ n) :
    0 < (-A).charpoly.coeff j := by
  let k := n - j
  have hk : k ≤ Fintype.card (Fin n) := by simp [k]
  have hform := charpoly_coeff_eq_sum_minors (-A) k hk
  rw [show Fintype.card (Fin n) - k = j by simp [k, Nat.sub_sub_self hj]] at hform
  rw [hform, Finset.mul_sum]
  apply Finset.sum_pos _ (Finset.powersetCard_nonempty.mpr (by simpa using hk))
  intro s hs
  have hs' := (Finset.mem_powersetCard.mp hs).2
  simp only [Matrix.submatrix_neg, Pi.neg_apply, det_neg, Fintype.card_coe, hs',
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  by_cases hn : s.Nonempty
  · simpa only [Matrix.principalMinor_def] using h s hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, det_isEmpty]
    exact zero_lt_one

private theorem shift_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A)
    (r : ℝ) (hr : 0 < r) : 0 < (r • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det := by
  rw [smul_one_eq_diagonal, ← scalar_apply, ← sub_neg_eq_add, ← eval_charpoly,
    eval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply Finset.sum_pos _ (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  intro j hj
  exact mul_pos (coeff_pos h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (pow_pos hr j)

private theorem diag_cofactor {R : Type} [CommRing R]
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin (n+1)) :
    M.adjugate i i = (M.submatrix i.succAbove i.succAbove).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
  simp

private theorem adj_trace_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsP A) :
    0 < A.adjugate.trace := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  rw [Matrix.diag_apply, diag_cofactor]
  let B := A.submatrix i.succAbove i.succAbove
  have hB : IsP B := restrictP h _ Fin.succAbove_right_injective
  have h0 := coeff_pos hB 0 (by decide)
  have hval := eval_charpoly (-B) 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, map_zero (scalar (Fin 2)), zero_sub, neg_neg] at hval
  exact hval ▸ h0

def shift (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := z • 1 + Complex.ofRealHom.mapMatrix A

private theorem cubic_eval (B : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) :
    (shift B z).det = z ^ 3 + B.trace * z ^ 2 + B.adjugate.trace * z + B.det := by
  simp [shift, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.adjugate_fin_three,
    RingHom.mapMatrix_apply]
  ring

private theorem quartic_eval (A : Matrix (Fin 4) (Fin 4) ℝ) (z : ℂ) :
    (shift A z).det = z ^ 4 + (-A).charpoly.coeff 3 * z ^ 3 +
      (-A).charpoly.coeff 2 * z ^ 2 + (-A).charpoly.coeff 1 * z +
      (-A).charpoly.coeff 0 := by
  have hm := (-A).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
  have he := eval_charpoly (Complex.ofRealHom.mapMatrix (-A)) z
  rw [map_neg, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal] at he
  unfold shift
  rw [← he, eval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← map_neg, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  simp [Finset.sum_range_succ, coeff_map, hm]
  ring

private theorem conj_shift (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) :
    conj (shift A (Complex.I * y)).det = (shift A (-(Complex.I * y))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [shift, RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite]

private theorem shifted_mul (A : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) :
    shift A (-(Complex.I * y)) * shift A (Complex.I * y) =
      Complex.ofRealHom.mapMatrix (y ^ 2 • 1 + A * A) := by
  have hm : Complex.ofRealHom.mapMatrix (y ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (y : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h, RingHom.mapMatrix_apply]
  have hI : -(Complex.I * y) * (Complex.I * y) = (y : ℂ) ^ 2 := by
    rw [neg_mul, ← sq, mul_pow, Complex.I_sq]
    ring
  unfold shift
  rw [map_add, map_mul, hm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, hI, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, neg_smul, add_assoc, ← add_assoc (-(_ • _)), neg_add_cancel, zero_add]

private theorem shift_delete (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) (z : ℂ) :
    (shift A z).adjugate i i = (shift (A.submatrix i.succAbove i.succAbove) z).det := by
  rw [diag_cofactor]
  simp only [shift, RingHom.mapMatrix_apply, Matrix.submatrix_add, Matrix.submatrix_smul,
    Pi.add_apply, Pi.smul_apply, Matrix.submatrix_one _ Fin.succAbove_right_injective,
    Matrix.submatrix_map]

/-- A diagonal cofactor identity, valid even if the shifted matrix is singular. -/
theorem cofactor_re (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) (y : ℝ) :
    (Complex.I * y * (shift (A.submatrix i.succAbove i.succAbove) (Complex.I * y)).det *
      conj (shift A (Complex.I * y)).det).re = y ^ 2 *
      (y ^ 2 • 1 + A * A).adjugate i i := by
  let M := shift A (Complex.I * y)
  let N := shift A (-(Complex.I * y))
  let R := y ^ 2 • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) + A * A
  have hmat : (N * M).adjugate * N = N.det • M.adjugate := by
    rw [adjugate_mul_distrib, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hnm : N * M = Complex.ofRealHom.mapMatrix R := shifted_mul A y
  rw [hnm, ← RingHom.map_adjugate] at hmat
  change Complex.ofRealHom.mapMatrix R.adjugate * (-(Complex.I * y) • 1 +
      Complex.ofRealHom.mapMatrix A) = _ at hmat
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← map_mul] at hmat
  have hii := congrArg (fun B : Matrix _ _ ℂ => B i i) hmat
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, Complex.ofRealHom_eq_coe] at hii
  rw [conj_shift, ← shift_delete, mul_assoc, mul_comm ((shift A _).adjugate i i)]
  change (Complex.I * y * (N.det * M.adjugate i i)).re = y ^ 2 * R.adjugate i i
  rw [← hii]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem cofactor_pos {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (h : IsP (A * A))
    (i : Fin (n+1)) (y : ℝ) (hy : 0 < y) :
    0 < (Complex.I * y * (shift (A.submatrix i.succAbove i.succAbove) (Complex.I * y)).det *
      conj (shift A (Complex.I * y)).det).re := by
  rw [cofactor_re, diag_cofactor]
  refine mul_pos (by positivity) ?_
  simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
    Matrix.submatrix_one _ Fin.succAbove_right_injective]
  exact shift_pos (restrictP h _ Fin.succAbove_right_injective) _ (by positivity)

private theorem scalar_form (a b c d u v w y : ℝ) :
    let z : ℂ := Complex.I * y
    (z * (z ^ 3 + u * z ^ 2 + v * z + w) *
      conj (z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d)).re =
    y ^ 2 * ((y ^ 2 - v) * ((y ^ 2) ^ 2 - b * y ^ 2 + d) +
      (w - u * y ^ 2) * (c - a * y ^ 2)) := by
  dsimp
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

private theorem two_tests {a b c d u v w : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hv : 0 < v) (hbad : a * b * c - c ^ 2 - a ^ 2 * d ≤ 0)
    (htest : ∀ t : ℝ, 0 < t →
      0 < (t - v) * (t ^ 2 - b * t + d) + (w - u * t) * (c - a * t)) :
    u * v < w := by
  have h1 := htest (c / a) (by positivity)
  rw [mul_div_cancel₀ _ ha.ne', sub_self, mul_zero, add_zero] at h1
  have h2 : 0 ≤ (c / a) ^ 2 - b * (c / a) + d := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < a ^ 2 by positivity)
    have hmul : ((c / a) ^ 2 - b * (c / a) + d) * a ^ 2 =
        -(a * b * c - c ^ 2 - a ^ 2 * d) := by
      field_simp
      ring
    exact hmul.symm ▸ neg_nonneg.mpr hbad
  have h3 := pos_of_mul_pos_left h1 h2
  have h4 : 0 < c - a * v := by
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ ha).mp (sub_pos.mp h3)
  have h5 := htest v hv
  rw [sub_self, zero_mul, zero_add] at h5
  exact sub_pos.mp (pos_of_mul_pos_left h5 h4.le)

theorem bad_root {A : Matrix (Fin n) (Fin n) ℝ} (hs : ¬ Stable A) :
    ∃ z : ℂ, 0 ≤ z.re ∧ (shift A z).det = 0 := by
  unfold Stable at hs
  push Not at hs
  obtain ⟨z₀, hmem, hre⟩ := hs
  refine ⟨-z₀, by simpa using hre, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly] at hmem
  change ((scalar (Fin n)) z₀ - Complex.ofRealHom.mapMatrix A).det = 0 at hmem
  have he : shift A (-z₀) = -((scalar (Fin n)) z₀ - Complex.ofRealHom.mapMatrix A) := by
    rw [shift, neg_smul, scalar_apply, ← smul_one_eq_diagonal, sub_eq_add_neg, neg_add,
      neg_neg]
  rw [he, det_neg, hmem, mul_zero]

end Spectral
open Spectral

/-- Every single deletion from a hypothetical unstable four-by-four P²
matrix would violate the cubic Hurwitz inequality strictly. -/
theorem deletion_bad (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsP2 A) (hs : ¬ Stable A)
    (i : Fin 4) :
    let B := A.submatrix i.succAbove i.succAbove
    B.trace * B.adjugate.trace < B.det := by
  obtain ⟨z, hx, hz⟩ := bad_root hs
  rw [quartic_eval] at hz
  have ha := coeff_pos h.1 3 (by decide)
  have hc := coeff_pos h.1 1 (by decide)
  have hbad := quartic ha (coeff_pos h.1 2 (by decide)) hc
    (coeff_pos h.1 0 (by decide)) z hx hz
  have hv := adj_trace_pos (restrictP h.1 i.succAbove Fin.succAbove_right_injective)
  apply two_tests ha hc hv hbad
  intro t ht
  have htest := cofactor_pos h.2 i (Real.sqrt t) (Real.sqrt_pos.mpr ht)
  rw [cubic_eval, quartic_eval, scalar_form, Real.sq_sqrt ht.le] at htest
  exact pos_of_mul_pos_right htest ht.le

end
end MF31
