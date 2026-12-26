module
public import SP03.SymTraceUnit

/-! Reassemble the three diagonal blocks and return to the leading matrix.
Here D is the adjoint of the datum and R is the adjoint of the row frame. -/
@[expose] public section
namespace SP03.SymmetricCut.Place.TraceUnit
open Matrix

variable {K i j k r s : Type} [CommRing K]
variable [Fintype i] [Fintype j] [Fintype k] [Fintype r] [Fintype s]
variable [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq r]

/-- The three compressed operators on a common space or a subquotient. -/
structure Layer (i K : Type) where
  T : Matrix i i K
  C : Matrix i i K
  X : Matrix i i K

/-- A common invariant subspace and its quotient, in an adapted basis. -/
structure Split (p : Layer (i ⊕ j) K) (l : Layer i K) (q : Layer j K) : Prop where
  t : ∃ b, p.T = fromBlocks l.T b 0 q.T
  c : ∃ b, p.C = fromBlocks l.C b 0 q.C
  x : ∃ b, p.X = fromBlocks l.X b 0 q.X

def Vanish (p : Layer i K) : Prop :=
  p.T.trace = 0 ∧ ∀ n : ℕ, (p.C * p.T ^ (2*n) * p.X).trace = 0

private theorem triangular_pow (a : Matrix i i K) (b : Matrix i j K)
    (d : Matrix j j K) (n : ℕ) :
    ∃ v, (fromBlocks a b 0 d) ^ n = fromBlocks (a ^ n) v 0 (d ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]⟩
  | succ n ih =>
    obtain ⟨v, e⟩ := ih
    refine ⟨a^n * b + v * d, ?_⟩
    rw [pow_succ, e, fromBlocks_multiply, pow_succ, pow_succ]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem Split.vanish {p : Layer (i ⊕ j) K} {l : Layer i K} {q : Layer j K}
    (split : Split p l q) (a : Vanish l) (d : Vanish q) : Vanish p := by
  obtain ⟨b, ht⟩ := split.t
  obtain ⟨_, hc⟩ := split.c
  obtain ⟨_, hx⟩ := split.x
  refine ⟨by rw [ht, trace_fromBlocks, a.1, d.1, add_zero], fun n => ?_⟩
  obtain ⟨_, e⟩ := triangular_pow l.T b q.T (2*n)
  rw [ht, hc, hx, e, fromBlocks_multiply, fromBlocks_multiply, trace_fromBlocks]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, a.2 n, d.2 n]

structure First (p : Layer i K) (U B : Matrix i i K) : Prop where
  inv : IsUnit U
  gram : IsUnit B
  anti : p.T * U = -(U * p.T)
  su : U * B = -(B * Uᵀ)
  st : p.T * B = B * p.Tᵀ
  sc : p.C * B = -(B * p.Cᵀ)
  x : p.X = p.T * U

structure Last (p : Layer i K) (W A : Matrix i i K) : Prop where
  inv : IsUnit W
  gram : IsUnit A
  anti : p.T * W = -(W * p.T)
  sw : A * W = -(Wᵀ * A)
  st : A * p.T = p.Tᵀ * A
  sx : A * p.X = -(p.Xᵀ * A)
  c : p.C = -(W * p.T)

/-- The final clause is the exact conclusion of SymTraceMiddle.vanish
for a lift of the middle block. -/
structure Middle (p : Layer i K) (U W : Matrix i i K) : Prop where
  inv : IsUnit U
  anti : p.T * U = -(U * p.T)
  x : p.X = p.T * U
  c : p.C = -(W * p.T)
  even : ∀ n : ℕ, (W * p.T ^ (2*n+2) * U).trace = 0

theorem First.vanish {p : Layer i K} {U B : Matrix i i K}
    (h : First p U B) (two : IsUnit (2 : K)) : Vanish p := by
  refine ⟨linear two h.inv h.anti, fun n => ?_⟩
  have odd : Odd (2*n+1) := ⟨n, rfl⟩
  have e := first two odd h.gram h.sc h.st h.su h.anti
  rw [h.x]
  simpa only [pow_succ, Matrix.mul_assoc] using e

theorem Last.vanish {p : Layer i K} {W A : Matrix i i K}
    (h : Last p W A) (two : IsUnit (2 : K)) : Vanish p := by
  refine ⟨linear two h.inv h.anti, fun n => ?_⟩
  have odd : Odd (2*n+1) := ⟨n, rfl⟩
  have e := last two odd h.gram h.sx h.st h.sw h.anti
  rw [h.c, Matrix.neg_mul, Matrix.neg_mul, trace_neg, neg_eq_zero]
  simpa only [pow_succ', Matrix.mul_assoc] using e

theorem Middle.vanish {p : Layer i K} {U W : Matrix i i K}
    (h : Middle p U W) (two : IsUnit (2 : K)) : Vanish p := by
  refine ⟨linear two h.inv h.anti, fun n => ?_⟩
  have e := h.even n
  rw [show 2*n+2 = 2*n+1+1 by rfl, pow_succ', pow_succ p.T (2*n)] at e
  rw [h.c, h.x, Matrix.neg_mul, Matrix.neg_mul, trace_neg, neg_eq_zero]
  simpa only [Matrix.mul_assoc] using e

/-- The datum D has already been transposed in this statement. The two
ambient coordinate spaces may have different index types. -/
theorem ambient {p : Layer i K} {L : Matrix r i K} {R : Matrix i s K}
    {D : Matrix s r K} {J : Matrix r r K} {J' : Matrix s s K} {Y : Matrix r s K}
    (f : Y = L * R) (t : p.T = R * D * L) (c : p.C = R * J' * D * L)
    (x : p.X = R * D * J * L) (h : Vanish p) :
    (Y * D).trace = 0 ∧
      ∀ n : ℕ, (J * Y * J' * D * (Y * D) ^ (2*n+1)).trace = 0 := by
  have e (n : ℕ) : (Y * D) ^ (n+1) = L * p.T ^ n * R * D := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [pow_succ _ (n+1), ih, pow_succ p.T, t, f]
      simp only [Matrix.mul_assoc]
  refine ⟨?_, fun n => ?_⟩
  · rw [f, Matrix.mul_assoc, trace_mul_comm L, ← t, h.1]
  · rw [e, f]
    have q := h.2 n
    rw [c, x] at q
    simpa only [Matrix.mul_assoc] using
      (trace_mul_comm (J * L) (R * J' * D * L * p.T ^ (2*n) * R * D)).trans
        (by simpa only [Matrix.mul_assoc] using q)

theorem assembly {p : Layer (i ⊕ (j ⊕ k)) K} {l : Layer i K}
    {rest : Layer (j ⊕ k) K} {m : Layer j K} {q : Layer k K}
    {U B : Matrix i i K} {V W : Matrix j j K} {Z A : Matrix k k K}
    {L : Matrix r (i ⊕ (j ⊕ k)) K} {R : Matrix (i ⊕ (j ⊕ k)) s K}
    {D : Matrix s r K} {J : Matrix r r K} {J' : Matrix s s K} {Y : Matrix r s K}
    (two : IsUnit (2 : K)) (f : Y = L * R) (t : p.T = R * D * L)
    (c : p.C = R * J' * D * L) (x : p.X = R * D * J * L)
    (top : Split p l rest) (bottom : Split rest m q)
    (h₁ : First l U B) (h₀ : Middle m V W) (h₂ : Last q Z A) :
    (Y * D).trace = 0 ∧
      ∀ n : ℕ, (J * Y * J' * D * (Y * D) ^ (2*n+1)).trace = 0 :=
  ambient f t c x (top.vanish (h₁.vanish two)
    (bottom.vanish (h₀.vanish two) (h₂.vanish two)))

#print axioms assembly
end SP03.SymmetricCut.Place.TraceUnit
