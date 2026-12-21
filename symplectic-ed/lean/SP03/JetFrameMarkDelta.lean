module
public import SP03.JetFrameMarkStationary

/-! At third order the extra angular freedom gives exactly the same
trace slope. Free second-order blocks disappear from the skew gap. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000
variable {P T T' H : M ℂ} {q a b c d f u v : B ℂ}

def markDelta (P : M ℂ) (q : B ℂ) (A B : M ℂ) :=
  linearDeriv P (spinDir P q) + A * spinDir P q + spinDir P q * B

theorem markAccel_shift (P T T' A B C H : M ℂ) (q : JetFrame.B ℂ) (θ : ℂ) :
    markAccel P T (T' + θ • spinDir P q) A B C H =
      markAccel P T T' A B C H + θ • markDelta P q A B := by
  simp only [markAccel,markDelta,linearDeriv_add_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add]
  abel

theorem spinDir_mid (s : Shape P) (hR : P 2 2 = 0) (q : B ℂ) : spinDir P q 2 2 = 0 := by
  simp only [spinDir,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  simp [spinLeft,spinA,spinB,Fin.sum_univ_succ,s.row,hR]

theorem markDelta_trace (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (t : FreeBlocks T)
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0) :
    spinTrace P q (markDelta P q (actA a b c d) (spinB f u)) = spinSlope P q := by
  have h := spinDir_free s hq hR
  have j := spinDir_mid s hR q
  simp only [spinTrace,markDelta,Matrix.add_apply,Matrix.mul_apply]
  simp [h.col,h.row,actA,spinB,Fin.sum_univ_succ,j,linearDeriv_30,spinSlope,
    force_f s hq hR t z,Matrix.mul_assoc,sub_eq_add_neg]

theorem markAccel_gap (t : FreeBlocks T') (m : (H 3 0)ᵀ = H 3 0) (A B C : M ℂ) :
    skewGap (markAccel P T T' A B C H) =
      skewGap (markThird P T A B (spinAccel P T A B C)) := by
  have h : (A*T') 3 0 = 0 := by rw [Matrix.mul_apply]; simp [t.col]
  have k : (T'*B) 3 0 = 0 := by rw [Matrix.mul_apply]; simp [t.row]
  have n : H 3 0 0 1 = H 3 0 1 0 := congrArg (fun X : JetFrame.B ℂ => X 1 0) m
  simp only [skewGap,markAccel,markThird,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,
    linearDeriv_30,h,k,Matrix.zero_apply,n]
  abel

theorem spinTrace_angle (P : M ℂ) (q : B ℂ) (X Y : M ℂ) (θ : ℂ) :
    spinTrace P q (X + θ • Y) = spinTrace P q X + θ * spinTrace P q Y := by
  simp only [spinTrace,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul]
  ring

#print axioms markDelta_trace
#print axioms markAccel_gap
end SP03.Series.JetFrame
end
