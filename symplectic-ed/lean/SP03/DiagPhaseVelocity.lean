module
public import SP03.DiagPhaseTangent

/-! The differential of (X,S) ↦ X+JXS intersects every nonzero conic test. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

variable {d : I → ℂ} {X W S : M} {e : ℂ}

def velocity (X S H T : M) := X*H+J*(X*H)*S+J*X*T

theorem normal_tangent (o : ∀ T : M, skew T → pairing W (J*X*T)=0) :
    Wᵀ*J*X= -(Xᵀ*J*W) := by
  let A := Wᵀ*J*X
  have u : Aᵀ=A := by
    ext i j
    have k := o (single i j 1 - single j i 1) (by simp [skew])
    rw [pairing,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,Matrix.sub_mul,
      trace_sub,trace_single_mul,trace_single_mul,one_smul,one_smul] at k
    exact sub_eq_zero.mp k
  unfold A at u
  rw [transpose_mul,transpose_mul,transpose_transpose,std_transpose,Matrix.neg_mul,
    Matrix.mul_neg,← Matrix.mul_assoc] at u
  exact u.symm

theorem data_tangent (o : ∀ H : M, lie H → pairing W (X*H+J*(X*H)*S)=0) :
    Balance (Wᵀ*X+S*Wᵀ*J*X) := by
  rw [← bal_skew,← trace_test]
  intro Y y
  have k := o (J*Y) (lie_iff.mpr ⟨Y,y,rfl⟩)
  rw [pairing,Matrix.mul_add,trace_add,← Matrix.mul_assoc _ _ S,
    trace_mul_comm (_ * _) S] at k
  simpa only [J,Matrix.add_mul,trace_add,Matrix.mul_assoc] using k

theorem meets (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : J*W=e • W) (h : Direction d W) (x : Sp X)
    (r : skew S) (u : diagonal d=X+J*X*S) :
    ∃ H T : M, lie H ∧ skew T ∧ pairing W (velocity X S H T) ≠ 0 := by
  by_contra! o
  have p := normal_tangent (X:=X) (W:=W) (fun T k => by
    simpa [velocity] using o 0 T (by simp [lie]) k)
  have b := data_tangent (X:=X) (W:=W) (S:=S) (fun H l => by
    simpa [velocity] using o H 0 l (by simp [skew]))
  have w : Wᵀ*J= -(e • Wᵀ) := by
    have k := congrArg Matrix.transpose s
    rwa [transpose_mul,std_transpose,Matrix.mul_neg,transpose_smul,neg_eq_iff_eq_neg] at k
  have v : Wᵀ*X=Xᵀ*W := by
    rw [w,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_assoc Xᵀ,s,Matrix.mul_smul,neg_inj] at p
    exact (smul_right_injective M (left_ne_zero_of_mul
      (n.trans_ne (neg_ne_zero.mpr one_ne_zero)))) p
  have t : diagonal d*W = Xᵀ*W + S*(Xᵀ*J*W) := by
    conv => lhs; rw [← diagonal_transpose d,u]
    simp only [transpose_add,transpose_mul,J,show Sᵀ= -S from r,std_transpose,
      Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.add_mul,Matrix.mul_assoc]
  rw [v,Matrix.mul_assoc S Wᵀ,Matrix.mul_assoc S (Wᵀ * J),p] at b
  have y := dw_balance a n s h
  rw [t] at y
  have m : Balance (Xᵀ*W) := by
    simp only [Balance,transpose_add,transpose_neg,Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,
      Matrix.mul_neg] at b y ⊢
    ext i j
    have t₁ := congrArg (fun A : M => A i j) b
    have t₂ := congrArg (fun A : M => A i j) y
    simp only [Matrix.add_apply,Matrix.neg_apply] at t₁ t₂
    linear_combination (t₁+t₂)/2
  exact not_balanced a n s h x (by rw [transpose_mul,transpose_transpose,v]) m

end SP03.Series.DiagPhase
end
