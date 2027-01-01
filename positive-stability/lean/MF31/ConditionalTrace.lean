module

public import MF31.EvenConditional
public import MF31.ThroughSix
import all MF31.Spectral

/-!
# Diagonal and trace inequalities

The first nontrivial odd-order inequality has a formula in terms of
the diagonals of ordinary powers. Extract coefficients of the adjugate
at the identity to obtain that formula.
-/
@[expose] public section
namespace MF31.Conditional
open Matrix Polynomial Spectral
noncomputable section
variable {n : ℕ}


private def linear (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ[X] := 1 + (X : ℝ[X]) • A.map C

private def adj (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (linear A).adjugate.map fun p => p.coeff j

private theorem coeff_det (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (linear A).det.coeff j = minors A j := by
  simpa only [linear,minors,principalMinor_def] using coeff_det_one_add_X_smul_eq_sum_minors A j

private theorem diag (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) (j : ℕ) :
    adj A j i i = minors (A.submatrix i.succAbove i.succAbove) j := by
  simp only [adj, Matrix.map_apply,diag_cofactor]
  rw [← coeff_det]
  simp only [linear, Matrix.submatrix_add,Pi.add_apply,Pi.smul_apply,Matrix.submatrix_one _ Fin.succAbove_right_injective,
    Matrix.submatrix_smul,Matrix.submatrix_map]

private theorem recurrence (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    adj A (j+1) + A * adj A j = minors A (j+1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h := Matrix.mul_adjugate (linear A)
  rw [show linear A = 1 + (X : ℝ[X]) • A.map C by rfl, Matrix.add_mul,one_mul,smul_mul] at h
  ext i k
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ[X] => (M i k).coeff (j+1)) h
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,coeff_add,coeff_X_mul,Matrix.mul_apply,
    finsetSum_coeff, Matrix.map_apply,coeff_C_mul] at he
  rw [← coeff_det]
  simp only [adj, linear,Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hik : i = k <;> simpa [Matrix.one_apply,hik] using he

private theorem start (A : Matrix (Fin n) (Fin n) ℝ) : adj A 0 = 1 := by
  ext i k
  rw [adj, Matrix.map_apply, coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0).mapMatrix (linear A).adjugate i k = _
  rw [RingHom.map_adjugate]
  have he : (Polynomial.evalRingHom 0).mapMatrix (linear A) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext r s
    simp [linear,Matrix.one_apply,apply_ite]
  rw [he,Matrix.adjugate_one]

private theorem first (A : Matrix (Fin n) (Fin n) ℝ) : adj A 1 = A.trace • (1 : Matrix (Fin n) (Fin n) ℝ) - A := by
  have h := recurrence A 0
  rw [start,mul_one,← coeff_det,linear,coeff_det_one_add_X_smul_one] at h
  exact eq_sub_of_add_eq h

private theorem third (A : Matrix (Fin n) (Fin n) ℝ) :
    adj A 3 = minors A 3 • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (minors A 2 • A - (A.trace • (A*A) - A*(A*A))) := by
  have h2 := eq_sub_of_add_eq (recurrence A 1)
  have h3 := eq_sub_of_add_eq (recurrence A 2)
  rw [h3,h2,first,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul]

private theorem via_adjugate (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    through A i j = minors A j - adj A j i i := by
  rw [through_eq _ _ _ hj,coeff_sub,← minors_eq _ _ hj,diag,skipped]
  congr 1
  rcases hj.eq_or_lt with rfl|hl
  · rw [Nat.sub_self,coeff_X_mul_zero]
    symm
    unfold minors
    apply Finset.sum_eq_zero
    intro s hs
    have h := (Finset.mem_powersetCard.mp hs).2
    have hc := Finset.card_le_univ s
    simp at hc
    omega
  rw [show n+1-j = (n-j)+1 by omega,coeff_X_mul,minors_eq _ _ (by omega)]

theorem through_three (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (hn : 3 ≤ n) :
    through A i 3 = A i i * minors A 2 -
      (A.trace * (A*A) i i - (A*(A*A)) i i) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [via_adjugate A i _ hn,third]
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq]
    ring

theorem through_two (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (hn : 2 ≤ n) :
    through A i 2 = A.trace * A i i - (A*A) i i := by
  cases n with
  | zero => omega
  | succ n =>
    have h := eq_sub_of_add_eq (recurrence A 1)
    rw [via_adjugate A i _ hn,h,first,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq]
    ring

theorem diagonal_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hs : Stable A) (i : Fin n) (hn : 3 ≤ n) :
    (A*(A*A)) i i < A.trace * (A*A) i i := by
  have h := through_lt A hp hs i 2 (by decide) (by decide) hn
  rw [through_three _ _ hn] at h
  linarith

theorem trace_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hs : Stable A) (hn : 3 ≤ n) :
    (A^3).trace < A.trace * (A^2).trace := by
  have : NeZero n := ⟨by omega⟩
  rw [show A^3 = A*(A*A) by rw [pow_succ',sq],sq]
  simp only [Matrix.trace, Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    diagonal_lt A hp hs i hn

private theorem diag_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : IsP A) (i : Fin n) :
    0 < A i i := by
  have hm := h {i} (Finset.singleton_nonempty _)
  rw [principalMinor_def,det_unique,submatrix_apply] at hm
  simpa using hm

theorem through_second_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (i : Fin n) (hn : 2 ≤ n) :
    through A i 2 < A i i * minors A 1 := by
  have hh : minors A 1 = A.trace := by rw [← coeff_det,linear,coeff_det_one_add_X_smul_one]
  rw [hh,through_two A i hn,mul_comm (A i i)]
  exact sub_lt_self _ (diag_pos hp.2 i)

theorem through_all_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hs : Stable A) (i : Fin n) (k : ℕ) (hk : 2 ≤ k) (hl : k ≤ n) :
    through A i k < A i i * minors A (k-1) := by
  rcases hk.eq_or_lt with rfl|h
  · exact through_second_lt A hp i hl
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rcases Nat.even_or_odd j with h₀|h₀
  · exact through_lt A hp hs i j h₀ (by omega) hl
  have hj : 3 ≤ j := by rw [Nat.odd_iff] at h₀;omega
  have he := through_even_lt A hp hs i j h₀ hj hl
  have h₂ : through A i 2 < A.trace * A i i := by
    rw [through_two A i (by omega)]
    exact sub_lt_self _ (diag_pos hp.2 i)
  have ha : 0 < A.trace := Finset.sum_pos (fun i _ => diag_pos hp.1 i)
    ⟨i,Finset.mem_univ _⟩
  have hm : 0 < minors A j := by
    rw [minors_eq _ _ (by omega)]
    exact Spectral.coeff_pos hp.1 _ (by omega)
  apply (mul_lt_mul_iff_right₀ ha).mp
  rw [Nat.add_sub_cancel,← mul_assoc]
  exact he.trans (mul_lt_mul_of_pos_right h₂ hm)

theorem all_sum_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hs : Stable A) (k : ℕ) (hk : 2 ≤ k) (hl : k ≤ n) :
    (k:ℝ) * minors A k < A.trace * minors A (k-1) := by
  have : NeZero n := ⟨by omega⟩
  rw [← through_sum, Matrix.trace, Finset.sum_mul]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    through_all_lt A hp hs i k hk hl

theorem through_lt_six (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hn : n ≤ 6) (i : Fin n) (k : ℕ) (hk : 2 ≤ k) (hl : k ≤ n) :
    through A i k < A i i * minors A (k-1) :=
  through_all_lt A hp (stability_through_six _ hn A hp) i k hk hl

theorem diagonal_lt_six (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (i : Fin n) (hl : 3 ≤ n) (hn : n ≤ 6) :
    (A*(A*A)) i i < A.trace * (A*A) i i :=
  diagonal_lt A hp (stability_through_six _ hn A hp) i hl

end
end MF31.Conditional
#print axioms MF31.Conditional.diagonal_lt
#print axioms MF31.Conditional.trace_lt

#print axioms MF31.Conditional.through_lt_six
#print axioms MF31.Conditional.diagonal_lt_six

#print axioms MF31.Conditional.through_all_lt
#print axioms MF31.Conditional.all_sum_lt
