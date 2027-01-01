module

public import MF31.Deletion
import all MF31.Deletion
import all MF31.Spectral
import all MF31.Median

/-!
# Positive scaling of one row

On z=iy the reflected characteristic polynomial is the sum of its terms
using the selected diagonal z and the terms using the selected row of A.
The two real inner products with the total polynomial are positive
away from zero, by complementary portions of the expansion for A².
-/

@[expose] public section
namespace MF31
open Matrix Polynomial Spectral Deletion ComplexConjugate
noncomputable section

namespace Row
variable {n : ℕ}

private theorem square_split {C : Matrix (Fin n) (Fin n) ℝ} (h : IsP C)
    (i : Fin n) (r : ℝ) (hr : 0 ≤ r) :
    0 < (r • 1 + C).det - r * (r • 1 + C).adjugate i i := by
  let M := r • (1 : Matrix (Fin n) (Fin n) ℝ) + C
  have hm : 0 < (M.updateRow i (C i)).det := by
    refine blends h Finset.univ _ ?_ (by simp)
    intro j _
    by_cases he : j = i
    · subst j
      exact ⟨1,0,zero_le_one,le_rfl,by norm_num,by simp⟩
    refine ⟨1,r,zero_le_one,hr,by positivity,?_⟩
    rw [Matrix.updateRow_ne he, one_smul]
    funext k
    simp [M, add_comm]
  change 0 < M.det - r * M.adjugate i i
  have e : M i = r • Pi.single i (1:ℝ) + C i := by
    funext j
    simp [M,Pi.single_apply,Matrix.one_apply,eq_comm]
  have he : M.det = r * M.adjugate i i + (M.updateRow i (C i)).det := by
    calc
      _ = (M.updateRow i (M i)).det := by rw [Matrix.updateRow_eq_self]
      _ = _ := by rw [e, det_updateRow_add, det_updateRow_smul, adjugate_apply]
  linarith

private theorem inner {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (h : IsP2 A)
    (i : Fin (n+1)) (y : ℝ) :
    let z := Complex.I * y
    let p := (shift A z).det
    let q := (shift (A.submatrix i.succAbove i.succAbove) z).det
    0 < ((p-z*q)*conj p).re := by
  dsimp only
  rw [sub_mul, Complex.sub_re, cofactor_re, conj_shift, mul_comm (shift A _).det,
    ← Matrix.det_mul, shifted_mul, ← RingHom.map_det]
  exact square_split h.2 i _ (sq_nonneg y)

private theorem evaluation (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (t u : ℝ) (z : ℂ) :
    (shift (A.updateRow i (t • A i + Pi.single i u)) z).det =
      t * (shift A z).det + ((1-(t:ℂ))*z+u) *
        (shift (A.submatrix i.succAbove i.succAbove) z).det := by
  have h : shift (A.updateRow i (t • A i + Pi.single i u)) z =
      (shift A z).updateRow i ((t:ℂ) • (shift A z) i +
        ((1-(t:ℂ))*z+u) • Pi.single i (1:ℂ)) := by
    ext j k
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · simp [shift,RingHom.mapMatrix_apply,hk]; ring
      · simp [shift,RingHom.mapMatrix_apply,hk,Ne.symm hk]
    · simp [shift, RingHom.mapMatrix_apply, Matrix.updateRow_apply, hj]
  rw [h, ← shift_delete, det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    Matrix.updateRow_eq_self, adjugate_apply]

private theorem down {p q : ℂ} {t u y : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1)
    (hp : 0 < (Complex.I * y * q * conj p).re) :
    0 < (Complex.I * y * q *
      conj ((t:ℂ)*p + ((1-(t:ℂ))*(Complex.I*y)+u)*q)).re := by
  have he :
      (Complex.I * y * q *
        conj ((t:ℂ)*p + ((1-(t:ℂ))*(Complex.I*y)+u)*q)).re =
      t*(Complex.I * y * q * conj p).re + (1-t)*y^2*Complex.normSq q := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos ht hp)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)) (Complex.normSq_nonneg _))

private theorem up {p q : ℂ} {t y : ℝ}
    (ht : 0 < t) (hp : 0 < (Complex.I * y * q * conj p).re)
    (hq : 0 < ((p - Complex.I * y * q) * conj p).re) :
    0 < (p * conj ((t:ℂ)*p + ((1-(t:ℂ))*(Complex.I*y)+((0:ℝ):ℂ))*q)).re := by
  have he :
      (p * conj ((t:ℂ)*p + ((1-(t:ℂ))*(Complex.I*y)+((0:ℝ):ℂ))*q)).re =
      t*((p - Complex.I * y * q) * conj p).re + (Complex.I * y * q * conj p).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  exact add_pos (mul_pos ht hq) hp

end Row

/-- A positive single-row multiplier can be arbitrary. If it is at most one,
an arbitrary nonnegative addition to that row's diagonal is also allowed. -/
theorem stable_iff_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP2 A) (i : Fin (n+1)) (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (hc : t ≤ 1 ∨ u = 0) :
    Stable A ↔ Stable (A.updateRow i (t • A i + Pi.single i u)) := by
  let B := A.submatrix i.succAbove i.succAbove
  have hb : IsP B := restrictP h.1 _ Fin.succAbove_right_injective
  rw [stable_iff,stable_iff]
  refine segment (n := n+1) (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    (by simp) (by simp) ?_
  intro r hr y
  rw [eval_shift, eval_shift, Row.evaluation]
  by_cases hy : y = 0
  · rw [hy,Complex.ofReal_zero,mul_zero,mul_zero,zero_add]
    apply separate (d := 1) hr
    · simpa using shift_zero h.1
    · simp only [one_mul,Complex.conj_re,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos ht (shift_zero h.1))
        (mul_nonneg hu (shift_zero hb).le)
  have hp : 0 < (Complex.I * y * (shift B (Complex.I*y)).det *
      conj (shift A (Complex.I*y)).det).re := by
    unfold B
    rw [cofactor_re,diag_cofactor]
    refine mul_pos (sq_pos_of_ne_zero hy) ?_
    simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
      Matrix.submatrix_one _ Fin.succAbove_right_injective]
    exact shift_pos (restrictP h.2 _ Fin.succAbove_right_injective) _ (sq_pos_of_ne_zero hy)
  rcases hc with hdown|rfl
  · exact separate hr hp (Row.down ht hdown hp)
  · have hq := Row.inner h i y
    refine separate (d := (shift A (Complex.I*y)).det) hr ?_ (Row.up ht hp hq)
    have hn : (shift A (Complex.I*y)).det ≠ 0 := by
      intro he
      simp [he] at hp
    rw [Complex.mul_conj]
    exact Complex.normSq_pos.mpr hn

theorem stable_iff_scale_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP2 A) (i : Fin (n+1)) (t : ℝ) (ht : 0 < t) :
    Stable A ↔ Stable (A.updateRow i (t • A i)) := by
  simpa using stable_iff_row A h i t 0 ht le_rfl (Or.inr rfl)

end
end MF31
