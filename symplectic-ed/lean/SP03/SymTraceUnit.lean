module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Ring.Parity

/-! The two invertible Gram blocks in the half-rank trace test from SYM_FOUR.md. -/
@[expose] public section
namespace SP03.SymmetricCut.Place.TraceUnit
open Matrix

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
variable {B C T U X W A : Matrix ι ι K} {a : ℕ}

private theorem signed (two : IsUnit (2 : K)) (b : IsUnit B)
    (h : X * B = -(B * W)) (e : X.trace = W.trace) : X.trace = 0 := by
  have hn : X.trace = -W.trace := by
    calc
      _ = (X * B * (↑b.unit⁻¹ : Matrix ι ι K)).trace := by
        rw [Matrix.mul_assoc, b.mul_val_inv, Matrix.mul_one]
      _ = _ := by
        rw [h, Matrix.neg_mul, trace_neg, trace_mul_comm, ← Matrix.mul_assoc,
          b.val_inv_mul, Matrix.one_mul]
  apply two.mul_left_cancel
  rw [← e] at hn
  rw [mul_zero, two_mul]
  exact eq_neg_iff_add_eq_zero.mp hn

/-- The ordinary trace condition in a summand with an invertible
anticommuting operator. -/
theorem linear (two : IsUnit (2 : K)) (u : IsUnit U)
    (h : T * U = -(U * T)) : T.trace = 0 :=
  signed two u h rfl

private theorem intertwine (h : T * B = B * U) (a : ℕ) :
    T ^ a * B = B * U ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', pow_succ' U, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc]

/-- In the first block, the inverse Gram pairing has matrix B⁻¹. -/
theorem first (two : IsUnit (2 : K)) (odd : Odd a) (b : IsUnit B)
    (c : C * B = -(B * Cᵀ)) (t : T * B = B * Tᵀ)
    (u : U * B = -(B * Uᵀ)) (anti : T * U = -(U * T)) :
    (C * T ^ a * U).trace = 0 := by
  have pow : T ^ a * U = -(U * T ^ a) := by
    have h : T * U = U * (-T) := by rw [Matrix.mul_neg, anti]
    rw [intertwine h, odd.neg_pow, Matrix.mul_neg]
  have self : (T ^ a * U) * B = B * (T ^ a * U)ᵀ := by
    rw [pow, Matrix.neg_mul, Matrix.mul_assoc U, intertwine t, ← Matrix.mul_assoc U, u,
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← transpose_pow, ← transpose_mul]
    rw [← pow]
  rw [Matrix.mul_assoc]
  apply signed (W := Cᵀ * (T ^ a * U)ᵀ) two b
  · rw [Matrix.mul_assoc, self, ← Matrix.mul_assoc, c, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [← transpose_mul, trace_transpose, trace_mul_comm]

/-- In the last block, the Gram pairing has matrix A. -/
theorem last (two : IsUnit (2 : K)) (odd : Odd a) (b : IsUnit A)
    (x : A * X = -(Xᵀ * A)) (t : A * T = Tᵀ * A)
    (w : A * W = -(Wᵀ * A)) (anti : T * W = -(W * T)) :
    (W * T ^ a * X).trace = 0 := by
  have ha : Tᵀ * Wᵀ = -(Wᵀ * Tᵀ) := by
    rw [← transpose_mul, ← transpose_mul, anti, transpose_neg, neg_neg]
  have h := first (C := Xᵀ) (T := Tᵀ) (U := Wᵀ) two odd b
    (by rw [transpose_transpose, x, neg_neg]) (by rw [transpose_transpose, t])
    (by rw [transpose_transpose, w, neg_neg]) ha
  simpa only [← transpose_pow, ← transpose_mul, trace_transpose, Matrix.mul_assoc] using h

#print axioms linear
#print axioms first
#print axioms last
end SP03.SymmetricCut.Place.TraceUnit
