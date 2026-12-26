module
public import SP03.SymPlaceBoundary

/-! A signed trace test for a rank-two summand of a rank-three leading matrix.
The existence of the summand and nonvanishing of the trace are explicit hypotheses. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Three
open Matrix
set_option maxHeartbeats 1000000

variable {K ι : Type} [Field K] [Fintype ι]

abbrev Pair (K : Type) := Matrix (Fin 2) (Fin 2) K

def signed (H : Pair K) : Pair K :=
  !![H 0 0, -H 0 1; -H 1 0, H 1 1]

def moment (J Y D : Matrix ι ι K) := (J * Y * J * D * Y * D).trace

theorem two_trace (H B : Pair K) {s : K} (sq : (H * B) * (H * B) = s • 1) :
    H.det * (signed H * B * H * B).trace = 2 * s * (H 0 0 * H 1 1 + H 0 1 * H 1 0) := by
  have r : H.det • (B * H * B) = s • H.adjugate := by
    have e := congrArg (fun X => H.adjugate * X) sq
    simpa only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one] using e
  have t : H.det • (signed H * B * H * B) = s • (signed H * H.adjugate) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_smul,← Matrix.mul_assoc B,r,
      Matrix.mul_smul]
  rw [← smul_eq_mul,← trace_smul,t,trace_smul,Matrix.adjugate_fin_two]
  simp [signed,trace,Fin.sum_univ_two]
  ring

/-- On a two-plane with one eigenline of each sign, an off-diagonal
operator has scalar square. -/
theorem scalar_square (A : Pair K) (a : A 0 0=0) (b : A 1 1=0) :
    A * A = (A 0 1 * A 1 0) • (1 : Pair K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,a,b,mul_comm]

/-- D is the transpose of the datum. The equation for J W J expresses the
action of J in two frames ordered by its two opposite eigenvalues. -/
theorem signed_nonzero (J Y D W : Matrix ι ι K)
    (U : Matrix ι (Fin 2) K) (V : Matrix (Fin 2) ι K) (H : Pair K)
    (split : Y * D * J * Y = W * D * J * W) (factor : W = U * H * V)
    (frame : J * W * J = U * signed H * V)
    (a : (H * (V * D * U)) 0 0 = 0) (b : (H * (V * D * U)) 1 1 = 0)
    (inv : H.det ≠ 0) (nz : moment J Y D ≠ 0) :
    H 0 0 * H 1 1 + H 0 1 * H 1 0 ≠ 0 := by
  let B := V * D * U
  have m (Z : Matrix ι ι K) : moment J Z D = (Z * D * J * Z * J * D).trace := by
    unfold moment
    simpa only [Matrix.mul_assoc] using
      trace_mul_comm (J * Z * J * D) (Z * D)
  have e : moment J Y D = (signed H * B * H * B).trace := by
    rw [m,split,← m,moment,frame,factor]
    unfold B
    simpa only [Matrix.mul_assoc] using
      trace_mul_comm U (signed H * V * D * U * H * V * D)
  intro z
  have h := two_trace H B (scalar_square _ a b)
  rw [z,mul_zero,← e] at h
  exact mul_ne_zero inv nz h

#print axioms signed_nonzero

end SP03.SymmetricCut.Place.Three
end
