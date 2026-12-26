module
public import SP03.SymAdaptCyclic

/-! Vanishing of the first trace via a projection onto the quotient
and the complementary projection onto the invariant subspace. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 800000
variable {i K : Type} [Fintype i] [DecidableEq i] [Field K]
    {A T U W P : Matrix i i K}

private theorem linear_part (two : (2:K) ≠ 0) (st : Stable A T) (su : Stable A U)
    (cyc : ∀ X Y, Stable A X → Stable A Y → (P * (X*Y)).trace = (P * (Y*X)).trace)
    (anti : (P * ((T*U+U*T)*U)).trace = 0)
    (sq : (P * ((U*U+1)*T)).trace = 0) : (P * T).trace = 0 := by
  have a := cyc T (U*U) st (su.mul su)
  have b := cyc (U*T) U (su.mul st) su
  rw [← Matrix.mul_assoc U U T] at b
  rw [Matrix.add_mul,Matrix.mul_add,trace_add,Matrix.mul_assoc T,a,b,← two_mul] at anti
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,trace_add,
    (mul_eq_zero.mp anti).resolve_left two,zero_add] at sq
  exact sq

theorem trace_linear (two : (2:K) ≠ 0) (st : Stable A T) (su : Stable A U) (sw : Stable A W)
    (m : Kills A (T*U+U*T)) (z : A*(T*W+W*T) = 0)
    (uu : Kills A (U*U+1)) (ww : A*(W*W+1) = 0) : T.trace = 0 := by
  obtain ⟨S,s⟩ := inner A
  let P := S*A
  have cut (X : Matrix i i K) (h : Stable A X) : P * X * P = P * X := by
    obtain ⟨Y,e⟩ := h
    unfold P
    rw [Matrix.mul_assoc S A X,e,← Matrix.mul_assoc S Y,Matrix.mul_assoc (S*Y),
      ← Matrix.mul_assoc A,s]
  have cyc (X Y : Matrix i i K) (x : Stable A X) (y : Stable A Y) :
      (P * (X*Y)).trace = (P * (Y*X)).trace := by
    calc
      _ = (P*X*(P*Y)).trace := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,cut X x]
      _ = (P*Y*(P*X)).trace := trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc,cut Y y,Matrix.mul_assoc]
  have b : (P * T).trace = 0 := by
    apply linear_part two st sw cyc
    · rw [← Matrix.mul_assoc,show P = S*A from rfl,Matrix.mul_assoc S A,z,
        Matrix.mul_zero,Matrix.zero_mul,trace_zero]
    · rw [← Matrix.mul_assoc,show P = S*A from rfl,Matrix.mul_assoc S A,ww,
        Matrix.mul_zero,Matrix.zero_mul,trace_zero]
  have l (X : Matrix i i K) (g : Kills A X) : ((1-P)*X).trace = 0 := by
    obtain ⟨Y,h⟩ := g
    rw [trace_mul_comm,h,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,
      show P = S*A from rfl,← Matrix.mul_assoc,s,sub_self,Matrix.mul_zero,trace_zero]
  have q : ((1-P) * T).trace = 0 := by
    refine linear_part two st su ?_ (l _ (m.right su)) (l _ (uu.right st))
    intro X Y x y
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,trace_sub,trace_sub,
      cyc X Y x y,trace_mul_comm X Y]
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,b,sub_zero] at q
  exact q

#print axioms trace_linear
end SP03.SymmetricCut.Place.Adapt
end
