module
public import SP03.CentreExistence
public import Mathlib.Algebra.Order.Star.Real

/-! Projections and distance to the rank cone at a diagonal datum. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Finset
variable {m r : ℕ}

theorem real_projector (X : Mat m ℝ) :
    ∃ P : Mat m ℝ, Pᵀ=P ∧ P*P=P ∧ P*X=X ∧ P.rank ≤ X.rank := by
  obtain ⟨Y,e⟩ := inner_inverse (Xᵀ*X)
  let P := X*Y*Xᵀ
  have a : P*X=X := by
    have t := conjTranspose_mul_self_mul_eq_zero X (Y*(Xᵀ*X)-1)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, ← Matrix.mul_assoc, e,
        Matrix.mul_one, sub_self] at t
    have h := t.mp rfl
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc] at h
    exact h
  have b : P*P=P := by
    change P*(X*Y*Xᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a]
  have c : P*Pᵀ=Pᵀ := by
    conv => lhs; rhs; rw [show P=X*Y*Xᵀ from rfl,transpose_mul,transpose_transpose]
    rw [← Matrix.mul_assoc, a]
    simp only [P,transpose_mul,transpose_transpose]
  have v := congrArg Matrix.transpose c
  rw [transpose_mul, transpose_transpose, c] at v
  exact ⟨P,v,b,a,(rank_mul_le_left _ _).trans (rank_mul_le_left _ _)⟩

theorem real_diag_nonneg (P : Mat m ℝ) (s : Pᵀ=P) (p : P*P=P) (i : Idx m) : 0 ≤ P i i := by
  have g : Pᵀ*P=P := by rw [s,p]
  conv => rhs; rw [← g, Matrix.mul_apply]
  exact sum_nonneg fun j _ => mul_self_nonneg _

theorem projection_error (X P D : Mat m ℝ) (s : Pᵀ=P) (p : P*P=P) (e : P*X=X) :
    (Dᵀ * (1-P) * D).trace ≤ value D X := by
  have a : (X-D)ᵀ*(X-D) =
      (X-P*D)ᵀ*(X-P*D) + Dᵀ*(1-P)*D := by
    rw [transpose_sub, transpose_sub, transpose_mul, s, Matrix.mul_sub (Dᵀ), Matrix.mul_one]
    have h : Xᵀ*P=Xᵀ := by rw [← s, ← transpose_mul, e]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, e, ← Matrix.mul_assoc Xᵀ P, h,
      ← Matrix.mul_assoc P P, p]
    abel
  rw [value, pairing, a, trace_add]
  have k : 0 ≤ ((X-P*D)ᵀ*(X-P*D)).trace := by
    change 0 ≤ value (P*D) X
    rw [real_distance]
    exact sq_nonneg _
  exact le_add_of_nonneg_left k

def keep {K : Type} [Field K] (S : Finset (Idx m)) (d : Idx m → K) : Mat m K :=
  Matrix.diagonal fun i => if i ∈ S then d i else 0

def dropped {K : Type} [Field K] (S : Finset (Idx m)) (d : Idx m → K) :=
  ∑ i, if i ∈ S then (0:K) else (d i)^2

theorem keep_value {K : Type} [Field K] (S : Finset (Idx m)) (d : Idx m → K) :
    value (Matrix.diagonal d) (keep S d) = dropped S d := by
  unfold value pairing keep dropped
  rw [diagonal_sub, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h,sq]

def dominatesSelection (S : Finset (Idx m)) (d : Idx m → ℝ) :=
  ∀ i, if i ∈ S then 1/2 < (d i)^2 else (d i)^2 < 1/2

theorem diag_distance_lower (S : Finset (Idx m)) (d : Idx m → ℝ) (h : dominatesSelection S d)
    (X : Mat m ℝ) (k : X.rank ≤ S.card) : dropped S d ≤ value (Matrix.diagonal d) X := by
  obtain ⟨P,s,p,e,l⟩ := real_projector X
  apply le_trans _ (projection_error X P _ s p e)
  have f (i : Idx m) :
      (if i ∈ S then 0 else (d i)^2) + ((if i ∈ S then 1 else 0)-P i i)/2 ≤
      ((Matrix.diagonal d)ᵀ * (1-P) * Matrix.diagonal d) i i := by
    have u := real_diag_nonneg P s p i
    have v := real_diag_nonneg (1-P) (by simp [s]) (by
      rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, p, sub_self, sub_zero]) i
    have a := h i
    simp only [diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,
        Matrix.one_apply_eq] at v ⊢
    split at a <;> rename_i w
    · simp only [ite_eq_left w]
      nlinarith [mul_nonneg v (sub_nonneg.mpr a.le)]
    · simp only [ite_eq_right w]
      nlinarith [mul_nonneg u (sub_nonneg.mpr a.le)]
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => f i)
  rw [sum_add_distrib, ← Finset.sum_div, sum_sub_distrib] at g
  have t : (∑ i, if i ∈ S then (1:ℝ) else 0) = ↑S.card := by simp
  rw [t, show ∑ i, P i i = (P.rank:ℝ) from trace_projection P p] at g
  have b : (P.rank:ℝ) ≤ S.card := by exact_mod_cast l.trans k
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr b) (by norm_num))).trans g

end SP03.Series
end
