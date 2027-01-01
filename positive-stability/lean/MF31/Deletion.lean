module

public import MF31.Spectral
public import MF31.Homotopy

/-!
# Stability under a single principal deletion

Let p(X) = det(XI+A), q(X) = det(XI+B) for a principal deletion B.
On the punctured imaginary axis, x q(x) has positive real inner product
with both p(x) and (x+1)q(x). Hence the monic line segment joining them
avoids zero there. At zero, both constant terms are positive.
-/

@[expose] public section

namespace MF31
open Matrix Polynomial ComplexConjugate FOWTCert
open Spectral Set

noncomputable section
namespace Deletion

variable {n : ℕ}

/-- Reduce the analytic homotopy test to a segment of monic polynomials
of equal degree. The sum of the absolute lower coefficients of both
endpoints bounds every lower coefficient along the segment. -/
private theorem segment {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic)
    (dp : p.natDegree = n) (dq : q.natDegree = n)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      ((1 : ℂ) - t) * aeval (Complex.I * y) p +
        t * aeval (Complex.I * y) q ≠ 0) :
    IsHurwitz p ↔ IsHurwitz q := by
  let P : ℝ → ℝ[X] := fun t => C (1 - t) * p + C t * q
  have hcoeff (t : ℝ) (k : ℕ) :
      (P t).coeff k = (1 - t) * p.coeff k + t * q.coeff k := by
    simp only [P, coeff_add, coeff_C_mul]
  have htop (t : ℝ) : (P t).coeff n = 1 := by
    have hp' := hp.coeff_natDegree
    have hq' := hq.coeff_natDegree
    rw [dp] at hp'
    rw [dq] at hq'
    rw [hcoeff, hp', hq']
    ring
  have hdeg (t : ℝ) : (P t).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ p).trans dp.le
    · exact (natDegree_C_mul_le _ q).trans dq.le
  let M := ∑ k ∈ Finset.range n, (|p.coeff k| + |q.coeff k|)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  let R := max 1 (1 + (n : ℝ) * M / 1)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, 0 ≤ z.re → R + 1 ≤ ‖z‖ →
      aeval z (P t) ≠ 0 := by
    intro t ht z _ hzR hroot
    have hl : 1 ≤ |(P t).leadingCoeff| := by
      rw [leadingCoeff, hdeg, htop, abs_one]
    have hM' (k : ℕ) (hk : k < n) : |(P t).coeff k| ≤ M := by
      rcases ht with ⟨ht₀, ht₁⟩
      rw [hcoeff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_nonneg (sub_nonneg.mpr ht₁)]
      have hu : |p.coeff k| + |q.coeff k| ≤ M :=
        Finset.single_le_sum (f := fun j => |p.coeff j| + |q.coeff j|)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
      exact (add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
        (mul_le_of_le_one_left (abs_nonneg _) ht₁)).trans hu
    have hub : ‖z‖ ≤ R := cauchy_root_bound (hdeg t) one_pos hl hM' hM z hroot
    linarith
  have hcont : ∀ k ≤ n, ContinuousOn (fun t => (P t).coeff k) (Icc 0 1) := by
    intro k _
    simp only [hcoeff]
    fun_prop
  have him : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, aeval (Complex.I * y) (P t) ≠ 0 := by
    intro t ht y
    simpa [P, Complex.coe_algebraMap] using hz t ht y
  have hr : 0 < R + 1 := by unfold R; positivity
  have he := hurwitz_homotopy hr (fun t _ => (hdeg t).le) hcont hbound him
  simpa [P] using he

private theorem eval_shift (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    aeval z (-A).charpoly = (shift A z).det := by
  rw [aeval_def, eval₂_eq_eval_map, ← Matrix.charpoly_map, eval_charpoly]
  change ((scalar (Fin n)) z - Complex.ofRealHom.mapMatrix (-A)).det = _
  rw [map_neg, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal]
  rfl

private theorem stable_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    Stable A ↔ IsHurwitz (-A).charpoly := by
  constructor
  · intro ha
    refine ⟨(-A).charpoly_monic.ne_zero, ?_⟩
    intro z hz
    rw [eval_shift] at hz
    have hroot : -z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly]
      change ((scalar (Fin n)) (-z) - Complex.ofRealHom.mapMatrix A).det = 0
      rw [scalar_apply, ← smul_one_eq_diagonal, neg_smul, sub_eq_add_neg, ← neg_add, det_neg]
      rw [show (z • 1 + Complex.ofRealHom.mapMatrix A).det = 0 from hz, mul_zero]
    simpa using ha (-z) hroot
  · intro h
    by_contra hbad
    obtain ⟨z, hre, hz⟩ := bad_root hbad
    exact (h.2 z ((eval_shift A z).trans hz)).not_ge hre

private theorem separate {p q d : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : 0 < (d * conj p).re) (hq : 0 < (d * conj q).re) :
    ((1 : ℂ) - t) * p + t * q ≠ 0 := by
  have he : (d * conj (((1 : ℂ) - t) * p + t * q)).re =
      (1 - t) * (d * conj p).re + t * (d * conj q).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  intro hz
  rw [hz, map_zero, mul_zero, Complex.zero_re] at he
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hp)
      (mul_nonneg ht.1 hq.le)).ne he
  · rw [h, sub_self, zero_mul, zero_add, one_mul] at he
    exact hq.ne he

private theorem axis_test {p q : ℂ} {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ≠ 0)
    (hp : 0 < (Complex.I * y * q * conj p).re) :
    ((1 : ℂ) - t) * p + t * ((Complex.I * y + 1) * q) ≠ 0 := by
  refine separate ht hp ?_
  have hn : q ≠ 0 := by
    intro hz
    simp [hz] at hp
  have he : (Complex.I * y * q * conj ((Complex.I * y + 1) * q)).re =
      y ^ 2 * Complex.normSq q := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_apply]
    ring
  rw [he]
  exact mul_pos (sq_pos_of_ne_zero hy) (Complex.normSq_pos.mpr hn)

private theorem shift_zero {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) :
    0 < ((shift A 0).det).re := by
  have h0 := coeff_pos h 0 (Nat.zero_le _)
  rw [coeff_zero_eq_eval_zero, eval_charpoly, map_zero (scalar _), zero_sub, neg_neg] at h0
  rw [shift, zero_smul, zero_add, ← RingHom.map_det]
  exact h0

private theorem linear : IsHurwitz (X + C (1 : ℝ)) := by
  refine ⟨X_add_C_ne_zero _, ?_⟩
  intro z hz
  have hre := congrArg Complex.re hz
  simp at hre
  linarith

end Deletion
open Deletion

/-- In every dimension, deleting any one index from a P²-matrix
preserves the truth value of positive stability. The deletion itself
need not be P², so this theorem does not justify iteration. -/
theorem stable_iff_delete {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP2 A) (i : Fin (n+1)) :
    Stable A ↔ Stable (A.submatrix i.succAbove i.succAbove) := by
  let B := A.submatrix i.succAbove i.succAbove
  let q := (-B).charpoly
  have hB : IsP B := by
    let g : Fin n ↪ Fin (n+1) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    intro s hs
    change 0 < (A.submatrix g g).principalMinor s
    rw [principalMinor_submatrix]
    exact h.1 _ hs.map
  have hm : q.Monic := (-B).charpoly_monic
  have heq : IsHurwitz ((X + C (1 : ℝ)) * q) ↔ IsHurwitz q := by
    rw [isHurwitz_mul_iff, and_iff_right linear]
  rw [stable_iff, stable_iff]
  change IsHurwitz (-A).charpoly ↔ IsHurwitz q
  rw [← heq]
  refine segment (n := n+1) (-A).charpoly_monic ((monic_X_add_C _).mul hm)
    (by simp) ?_ ?_
  · rw [natDegree_mul (X_add_C_ne_zero _) hm.ne_zero, natDegree_X_add_C]
    simp [q, Nat.add_comm]
  intro t ht y
  unfold q
  rw [map_mul, map_add, aeval_X, aeval_C, map_one, eval_shift, eval_shift]
  by_cases hy : y = 0
  · rw [hy, Complex.ofReal_zero, mul_zero, zero_add, one_mul]
    apply separate (d := 1) ht
    · simpa using shift_zero h.1
    · simpa using shift_zero hB
  apply axis_test ht hy
  have hpos := cofactor_pos h.2 i |y| (abs_pos.mpr hy)
  rw [cofactor_re, sq_abs] at hpos
  exact (cofactor_re A i y).symm ▸ hpos

end
end MF31
