module
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Removing the residual part of a pole. The four contractions between
the projected summands are written explicitly. No spectrum assumptions
are needed once these identities have been established. -/
@[expose] public section
namespace SP03.SymTraceResidual
open Matrix
variable {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
variable {D J R W N P : Matrix ι ι K}

def moment (D J Y : Matrix ι ι K) (e : ℕ) :=
  (J * Y * J * D * (Y * D)^e).trace

/-- Project the anticommutation equality to the opposite summand.
Here D stands for the transpose of the datum. -/
theorem cross (p : P * (W + R) = R)
    (q : P * N * W = 0) (comm : P * J = J * P)
    (anti : N * J = -(J * N))
    (form : N = (W + R) * D + J * Dᵀ * (W + R)ᵀ * J)
    (jj : J * J = -1) (gram : (W + R)ᵀ * W = 0) :
    R * D * J * W = 0 := by
  have a : P * (N * J) * W = 0 := by
    rw [anti,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,comm,
        Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc P,q,Matrix.mul_zero,neg_zero]
  rw [form,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc (J * Dᵀ * (W+R)ᵀ),jj] at a
  rw [← p]
  simpa only [Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_assoc,
    gram,Matrix.mul_zero,neg_zero,add_zero] using a

theorem cube {X Y : Matrix ι ι K} (a : X * Y = 0) (b : Y * X = 0)
    (c : Y * Y = 0) : (X+Y)^3 = X^3 := by
  have h : (X+Y)^2 = X*X := by
    simp only [pow_two,Matrix.mul_add,Matrix.add_mul,a,b,c,add_zero]
  rw [pow_succ,h,Matrix.mul_add,Matrix.mul_assoc X X Y,a,Matrix.mul_zero,
    add_zero,pow_succ,pow_two]

theorem delete (a : W * D * R = 0) (b : R * D * W = 0) (c : R * D * R = 0)
    (l : R * J * D * (W + R) = 0)
    (s : R * D * J * W = 0 ∨ W * J * D * R = 0) :
    moment D J (W + R) 1 = moment D J W 1 ∧
    moment D J (W + R) 3 = moment D J W 3 := by
  have g (n : ℕ) : J * R * J * D * ((W + R) * D)^(n+1) = 0 := by
    rw [pow_succ',← Matrix.mul_assoc,← Matrix.mul_assoc _ (W+R)]
    rw [Matrix.mul_assoc J R,Matrix.mul_assoc J,Matrix.mul_assoc J]
    rw [l,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
  have z : (J * W * J * D * (R * D)).trace = 0 := by
    rcases s with e|e
    · rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc,e,Matrix.zero_mul,Matrix.zero_mul,trace_zero]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc J W,Matrix.mul_assoc J,
        Matrix.mul_assoc J,e,Matrix.mul_zero,Matrix.zero_mul,trace_zero]
  have h : ((W + R) * D)^3 = (W * D)^3 := by
    rw [Matrix.add_mul]
    apply cube <;> rw [← Matrix.mul_assoc] <;> simp only [a,b,c,Matrix.zero_mul]
  unfold moment
  simp only [Matrix.mul_add J W R,Matrix.add_mul _ (J*R),Matrix.add_mul _ (J*R*J),
    Matrix.add_mul _ (J*R*J*D)]
  rw [g 0,g 2,add_zero,add_zero,h,pow_one,pow_one,Matrix.add_mul W R,
    Matrix.mul_add,trace_add,z,add_zero]
  exact ⟨rfl,rfl⟩

#print axioms cross
#print axioms delete
end SP03.SymTraceResidual
end
