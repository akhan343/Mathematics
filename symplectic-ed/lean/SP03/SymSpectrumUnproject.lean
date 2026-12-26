module
public import SP03.SymSpectrumJoint

/-! The datum may be replaced by its compression inside both traces
on a matching summand. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix Series.Gauge.Plane.Pole.Compress TracePole.Spectrum
set_option maxHeartbeats 900000
variable {m : ℕ} {K : Type} [Field K] {P Q Z : Mat m K}

private theorem cut_left (j : Joint Z P Q) (D : Mat m K) :
    P*Z*(P*D*Q)ᵀ = P*Z*Dᵀ*P := by
  have a : P * Z * Q = P * Z := by rw [j.matchZ,Matrix.mul_assoc,j.qi]
  rw [transpose_mul,transpose_mul,j.qs,j.ps,← Matrix.mul_assoc,a,← Matrix.mul_assoc]

private theorem cut_signed (j : Joint Z P Q) (D : Mat m K) :
    J₀ m K * (P*Z) * J₀ m K * (P*D*Q)ᵀ = J₀ m K * (P*Z) * J₀ m K * Dᵀ * P := by
  have a : P * Z * Q = P * Z := by rw [j.matchZ,Matrix.mul_assoc,j.qi]
  rw [transpose_mul,transpose_mul,j.qs,j.ps,← Matrix.mul_assoc,Matrix.mul_assoc _ (J₀ m K) Q,
    ← j.qj,← Matrix.mul_assoc,Matrix.mul_assoc (J₀ m K) (P*Z),← Matrix.mul_assoc (P*Z),a,← Matrix.mul_assoc]

private theorem push_right {B C : Mat m K} (b : P * B = B) (n : ℕ) :
    C * P * (B * P)^n = C * B^n * P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc _ P,← Matrix.mul_assoc P,b,
      ← Matrix.mul_assoc,Matrix.mul_assoc C (B^n),pow_succ]

theorem unproject_linear (j : Joint Z P Q) (D : Mat m K) :
    (P*Z * Dᵀ).trace = (P*Z*(P*D*Q)ᵀ).trace := by
  rw [cut_left j,trace_mul_comm _ P,← Matrix.mul_assoc,← Matrix.mul_assoc,j.pi]

theorem unproject_mixed (j : Joint Z P Q) (D : Mat m K) (n : ℕ) :
    (J₀ m K * (P*Z) * J₀ m K * Dᵀ * ((P*Z)*Dᵀ)^(2*n+1)).trace =
    (J₀ m K * (P*Z) * J₀ m K * (P*D*Q)ᵀ * ((P*Z)*(P*D*Q)ᵀ)^(2*n+1)).trace := by
  have b : P * (P*Z*Dᵀ) = P*Z*Dᵀ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,j.pi]
  have c : P * (J₀ m K * (P*Z) * J₀ m K * Dᵀ) = J₀ m K * (P*Z) * J₀ m K * Dᵀ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,j.pj,
      Matrix.mul_assoc (J₀ m K) P,← Matrix.mul_assoc P,j.pi]
  rw [cut_left j,cut_signed j,push_right b,trace_mul_comm _ P,← Matrix.mul_assoc P,c]

#print axioms unproject_linear
#print axioms unproject_mixed
end SP03.SymmetricCut.Place.Adapt
end
