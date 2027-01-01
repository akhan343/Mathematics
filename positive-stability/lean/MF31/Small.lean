module

public import MF31.Spectral

/-!
# The two sectors in dimensions at most three

This is the small-order result of Hershkowitz and Keller, LAA 364 (2003),
Propositions 3.1 and 6.5. The proof only uses positivity of the sums at each order.
-/

@[expose] public section

namespace MF31
open Matrix Polynomial Spectral
variable {n : ℕ}

/-- The order-three sector argument of Hershkowitz and Keller, written in
Cartesian coordinates so that it also handles both smaller orders. -/
private theorem sector3 {A : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hs : n ≤ 3)
    (h : IsP A) (z : ℂ) (hx : 0 ≤ z.re) (hz : (shift A z).det = 0) :
    3 * z.re ^ 2 < z.im ^ 2 := by
  have he := eval_charpoly (Complex.ofRealHom.mapMatrix (-A)) z
  rw [map_neg, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal,
    ← map_neg, RingHom.mapMatrix_apply, Matrix.charpoly_map,
    eval_eq_sum_range, natDegree_map_eq_of_injective Complex.ofRealHom.injective,
    charpoly_natDegree_eq_dim, Fintype.card_fin] at he
  have hsum : ∑ i ∈ Finset.range (n+1), ((-A).charpoly.coeff i : ℂ) * z ^ i = 0 := by
    simpa only [coeff_map, Complex.ofRealHom_eq_coe] using he.trans hz
  by_cases hi : z.im = 0
  · have hsumR := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.zero_re] at hsumR
    refine False.elim (ne_of_gt (Finset.sum_pos' ?_ ?_) hsumR)
    · intro i him
      have hip := coeff_pos h i (Nat.le_of_lt_succ (Finset.mem_range.mp him))
      have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
      rw [hz', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg hip.le (pow_nonneg hx _)
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simpa using coeff_pos h 0 (Nat.zero_le _)
  by_contra! hneg
  have hsumI := congrArg (fun x : ℂ => x.im * z.im) hsum
  dsimp at hsumI
  rw [Complex.im_sum, Finset.sum_mul, zero_mul] at hsumI
  refine ne_of_gt (Finset.sum_pos' ?_ ?_) hsumI
  · intro i him
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp him)
    have hip := coeff_pos h i hl
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_assoc]
    apply mul_nonneg hip.le
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi3 with rfl | rfl | rfl | rfl
    · simp
    · simpa [sq] using sq_nonneg z.im
    · simp only [sq, Complex.mul_im]
      nlinarith [mul_nonneg hx (sq_nonneg z.im)]
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hneg) (sq_nonneg z.im)]
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simpa [Complex.mul_im, mul_assoc, sq] using
      mul_pos (coeff_pos h 1 hn) (sq_pos_of_ne_zero hi)

/-- The known positive answer through dimension three. -/
private theorem stable_small {A : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hs : n ≤ 3)
    (h : IsP2 A) : Stable A := by
  by_contra bad
  obtain ⟨z, hx, hz⟩ := bad_root bad
  have h1 := sector3 hn hs h.1 z hx hz
  have he : shift (A * A) (-(z ^ 2)) = shift A (-z) * shift A z := by
    unfold shift
    rw [map_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, neg_mul, ← sq z, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, neg_smul z, add_assoc, ← add_assoc (-(z • _)),
      neg_add_cancel, zero_add]
  have hz2 : (shift (A * A) (-(z ^ 2))).det = 0 := by
    rw [he, det_mul, hz, mul_zero]
  have hx2 : 0 ≤ (-(z ^ 2)).re := by
    rw [Complex.neg_re, sq, Complex.mul_re]
    nlinarith [sq_nonneg z.re]
  have h2 := sector3 hn hs h.2 (-(z ^ 2)) hx2 hz2
  simp only [Complex.neg_re, Complex.neg_im, sq, Complex.mul_re, Complex.mul_im] at h2
  nlinarith only [h2, mul_nonneg (sub_nonneg.mpr h1.le)
    (show 0 ≤ 3 * z.im ^ 2 - z.re ^ 2 by nlinarith [sq_nonneg z.re])]

theorem small (n : ℕ) (hn : n ≤ 3) (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A) :
    Stable A := by
  rcases n with _ | n
  · by_contra bad
    obtain ⟨z, _, hz⟩ := bad_root bad
    rw [det_isEmpty] at hz
    exact one_ne_zero hz
  · exact stable_small (Nat.succ_pos _) hn h

end MF31
