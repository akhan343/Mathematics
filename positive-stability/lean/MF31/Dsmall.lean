module

public import MF31.Scaling

/-!
# Positive diagonal scaling through order three

For a three-by-three matrix write a, b, c for the trace, trace of the
adjugate and determinant. The square conditions imply c < a mᵢ for
every diagonal entry mᵢ of the adjugate. Averaging with weights Aᵢᵢ/a
gives a strict inequality that persists under every positive row scaling.
-/

@[expose] public section
namespace MF31
noncomputable section

namespace DSmall
open Matrix Spectral

variable {n : ℕ}

/-- Extract a principal minor in an arbitrary order of its labels. -/
private theorem minor_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A)
    {k : ℕ} [NeZero k] (e : Fin k ↪ Fin n) : 0 < (A.submatrix e e).det := by
  have hp := h _ (Finset.univ_nonempty.map (f := e))
  rw [← Matrix.principalMinor_submatrix, Matrix.principalMinor_def] at hp
  let g : (Finset.univ : Finset (Fin k)) ≃ Fin k :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Matrix.det_submatrix_equiv_self g (A.submatrix e e)]
  exact hp

private theorem diag_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) (i : Fin n) :
    0 < A i i := by
  have h₁ := minor_pos h (⟨fun _ : Fin 1 => i, Function.injective_of_subsingleton _⟩ :
    Fin 1 ↪ Fin n)
  rw [Matrix.det_fin_one] at h₁
  exact h₁

private theorem full_pos [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) :
    0 < A.det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.refl _) A]
  exact minor_pos h (Function.Embedding.refl _)

private theorem tr_pos [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) :
    0 < A.trace := Finset.sum_pos (fun i _ => diag_pos h i) Finset.univ_nonempty

private theorem scaledP {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : IsP (diagonal d * A) := by
  have he : diagonal d * A = Matrix.of (fun i j => d i * A i j) := by
    ext i j
    exact Matrix.diagonal_mul d A i j
  intro s hs
  rw [he, Matrix.principalMinor_mul_column]
  exact mul_pos (Finset.prod_pos fun i _ => hd i) (h s hs)

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private theorem adj_pos {A : M} (h : IsP A) (i : Fin 3) : 0 < A.adjugate i i := by
  rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  exact minor_pos h (⟨i.succAbove, Fin.succAbove_right_injective⟩ : Fin 2 ↪ Fin 3)

private theorem tr_adj_pos {A : M} (h : IsP A) :
    0 < A.adjugate.trace := Finset.sum_pos (fun i _ => adj_pos h i) Finset.univ_nonempty

private theorem diag_identity (A : M) (i : Fin 3) :
    (A*A) i i = A.trace * A i i - A.adjugate.trace + A.adjugate i i := by
  fin_cases i <;>
    simp [Matrix.trace_fin_three, Matrix.adjugate_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

private theorem complements (A : M) (h : IsP2 A) (i : Fin 3) :
    A.adjugate.trace < A.trace * (A.trace - A i i) := by
  have he : (A*A).trace = A.trace ^ 2 - 2 * A.adjugate.trace := by
    rw [Matrix.trace_fin_three, diag_identity, diag_identity, diag_identity]
    rw [Matrix.trace_fin_three, Matrix.trace_fin_three]
    ring
  have hi : (A*A) i i ≤ (A*A).trace :=
    Finset.single_le_sum (f := fun j => (A*A) j j)
      (fun j _ => (diag_pos h.2 j).le) (Finset.mem_univ i)
  rw [he, diag_identity] at hi
  linarith only [hi, adj_pos h.1 i]

private theorem lower (A : M) (h : IsP2 A) (i : Fin 3) :
    A.det < A.trace * A.adjugate i i := by
  have hi := adj_pos h.2 i
  rw [adjugate_mul_distrib, diag_identity, adjugate_adjugate _ (by decide),
    trace_smul, Matrix.smul_apply] at hi
  norm_num only [Fintype.card_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hi
  have h₁ := mul_lt_mul_of_pos_right (complements A h i) (full_pos h.1)
  have h₂ := mul_pos (tr_pos h.1) hi
  apply (mul_lt_mul_iff_of_pos_left (tr_adj_pos h.1)).mp
  linarith only [h₁, h₂]

private theorem average (A : M) (h : IsP2 A) :
    A.det < ∑ i, A i i * A.adjugate i i := by
  apply (mul_lt_mul_iff_of_pos_left (tr_pos h.1)).mp
  conv_lhs => rw [show A.trace = ∑ i, A i i from rfl, Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  linarith only [mul_lt_mul_of_pos_left (lower A h i) (diag_pos h.1 i)]

private theorem scaled_average (A : M) (h : IsP2 A) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 < d i) :
    (diagonal d * A).det < ∑ i, (diagonal d * A) i i * (diagonal d * A).adjugate i i := by
  rw [det_mul, det_diagonal]
  refine (mul_lt_mul_of_pos_left (average A h) (Finset.prod_pos fun i _ => hd i)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjugate_mul_distrib, adjugate_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

private theorem scaled_criterion (A : M) (h : IsP2 A) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 < d i) :
    (diagonal d * A).det < (diagonal d * A).trace * (diagonal d * A).adjugate.trace := by
  let B := diagonal d * A
  have hp : IsP B := scaledP h.1 d hd
  refine (scaled_average A h d hd).trans_le ?_
  change (∑ i, B i i * B.adjugate i i) ≤ (∑ i, B i i) * B.adjugate.trace
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (diag_pos hp i).le
  exact Finset.single_le_sum (f := fun j => B.adjugate j j)
    (fun j _ => (adj_pos hp j).le) (Finset.mem_univ i)

/-- Cubic Hurwitz sufficiency, allowing a zero cubic coefficient to cover
the quadratic case with the same calculation. -/
private theorem cubic {r a b c : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : r * c < a * b) (z : ℂ) (hx : 0 ≤ z.re)
    (hz : (r : ℂ) * z^3 + a * z^2 + b * z + c = 0) : False := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hy : z.im ≠ 0 := by
    intro h
    rw [h] at hre
    have hp : 0 < r*z.re^3 + a*z.re^2 + b*z.re + c := by positivity
    linarith only [hre, hp]
  have he : 3*r*z.re^2 + 2*a*z.re + b - r*z.im^2 = 0 := by
    apply mul_right_cancel₀ hy
    linear_combination him
  have hu : a*b + (8*r^2*z.re^3 + 8*r*a*z.re^2 + 2*r*b*z.re + 2*a^2*z.re) = r*c := by
    linear_combination (3*r*z.re+a) * he - r * hre
  have hp : 0 ≤ 8*r^2*z.re^3 + 8*r*a*z.re^2 + 2*r*b*z.re + 2*a^2*z.re := by positivity
  linarith only [hu, hp, hab]

private theorem three (A : M) (h : IsP2 A) : DStable A := by
  intro d hd
  let B := diagonal d * A
  have hp : IsP B := scaledP h.1 d hd
  by_contra bad
  obtain ⟨z, hx, hz⟩ := bad_root bad
  have he : (shift B z).det = z ^ 3 + B.trace * z ^ 2 +
      B.adjugate.trace * z + B.det := by
    simp [shift, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.adjugate_fin_three,
      RingHom.mapMatrix_apply]
    ring
  refine cubic zero_le_one (tr_pos hp) (tr_adj_pos hp) (full_pos hp)
    (by simpa only [one_mul] using scaled_criterion A h d hd) z hx ?_
  rw [Complex.ofReal_one, one_mul, ← he]
  exact hz

private theorem two (A : Matrix (Fin 2) (Fin 2) ℝ) (h : IsP A) : DStable A := by
  intro d hd
  let B := diagonal d * A
  have hp : IsP B := scaledP h d hd
  by_contra bad
  obtain ⟨z, hx, hz⟩ := bad_root bad
  have he : (shift B z).det = z ^ 2 + B.trace * z + B.det := by
    simp [shift, Matrix.det_fin_two, Matrix.trace_fin_two, RingHom.mapMatrix_apply]
    ring
  refine cubic le_rfl zero_lt_one (tr_pos hp) (full_pos hp)
    (by simpa using tr_pos hp) z hx ?_
  rw [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, zero_add, one_mul, ← he]
  exact hz

private theorem one (A : Matrix (Fin 1) (Fin 1) ℝ) (h : IsP A) : DStable A := by
  intro d hd
  by_contra bad
  obtain ⟨z, hx, hz⟩ := bad_root bad
  have he := congrArg Complex.re hz
  simp [shift, RingHom.mapMatrix_apply, Matrix.diagonal_mul] at he
  linarith only [hx, he, mul_pos (hd 0) (diag_pos h 0)]

end DSmall

/-- The two-power hypothesis implies D-stability through dimension three.
Together with `Examples.failure_D`, this gives the exact threshold. -/
theorem d_small (n : ℕ) (hn : n ≤ 3) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP2 A) : DStable A := by
  have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · intro d hd
    by_contra bad
    obtain ⟨z, _, hz⟩ := Spectral.bad_root bad
    rw [Matrix.det_isEmpty] at hz
    exact one_ne_zero hz
  · exact DSmall.one A h.1
  · exact DSmall.two A h.1
  · exact DSmall.three A h

end
end MF31
