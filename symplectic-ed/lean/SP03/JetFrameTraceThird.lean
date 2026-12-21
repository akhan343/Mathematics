module
public import SP03.JetFrameTraceGood

/-! The first scalar equation in the trace chart is r(lin+r quad)=0.
The second root cancels the third-order term with a nonzero derivative. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3700000
variable {P Y : M ℂ} {q : B ℂ}

def cubic (P : M ℂ) (q : B ℂ) (r : ℂ) :=
  R P q r + extra3 (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r)
    (spinDir P q) (Q P q r)

def changeRate (P : M ℂ) (q : B ℂ) (r : ℂ) :=
  H P q + r • N P q + r • N P q + drift P q

theorem motionK (P : M ℂ) (q : B ℂ) (r : ℂ) :
    traceK P q (motionT P q r) = H P q + r • N P q :=
  traceK_add_smul P q _ _ r

theorem cubic_eq (P : M ℂ) (q : B ℂ) (r : ℂ) :
    cubic P q r = offset P q + r • (drift P q + H P q) + r • (r • N P q) := by
  simp only [cubic,R,Q,motionA,motionB,offset,extra3,drift,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

theorem tau_add (P : M ℂ) (q : B ℂ) (X Y : M ℂ) :
    tau P q (X + Y) = tau P q X + tau P q Y := by
  simpa [spinTrace,tau] using spinTrace_angle P q X Y 1

theorem tau_smul (P : M ℂ) (q : B ℂ) (X : M ℂ) (r : ℂ) :
    tau P q (r • X) = r * tau P q X := by
  simp [tau,← smul_sub,← smul_add]

theorem cubic_corner (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0) (r : ℂ) :
    (cubic P q r 3 0)ᵀ = cubic P q r 3 0 ∧
    (changeRate P q r 3 0)ᵀ = changeRate P q r 3 0 := by
  simp only [cubic_eq,changeRate,H,N,traceN,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    (offset_blocks s hq hR).1,traceK_30,transpose_add,transpose_smul,transpose_sub,
    drift_corner s hq hR,transpose_zero]
  simp

theorem cubic_tau (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0) (hz : quad P q ≠ 0) :
    tau P q (cubic P q (rate P q)) = 0 := by
  obtain ⟨a,b,c⟩ := offset_blocks s hq hR
  have w : tau P q (offset P q) = 0 := by simp [tau,a,b,c]
  rw [cubic_eq,tau_add,tau_add,w,zero_add,tau_smul,tau_smul,tau_smul,← mul_add,
    ← lin,← quad,show rate P q * quad P q = -lin P q from div_mul_cancel₀ _ hz,
    add_neg_cancel,mul_zero]

theorem delta_tau (P : M ℂ) (q : B ℂ) (hz : quad P q ≠ 0) :
    tau P q (changeRate P q (rate P q)) = -lin P q := by
  rw [changeRate,tau_add,tau_add,tau_add,tau_smul,← quad,
    show rate P q * quad P q = -lin P q from div_mul_cancel₀ _ hz,lin,tau_add]
  abel

theorem cubic_move (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0) (hz : quad P q ≠ 0) :
    ∃ W : M ℂ, ∃ a b c d f j v : B ℂ, FreeBlocks W ∧ jᵀ = j ∧ vᵀ = v ∧
      W + actC v * anchor + actA a b c d * P + P * actB f j + cubic P q (rate P q) = 0 := by
  let G := cubic P q (rate P q)
  have x : ((-G) 3 0)ᵀ = (-G) 3 0 := by
    rw [Matrix.neg_apply,transpose_neg,show (G 3 0)ᵀ=G 3 0 from (cubic_corner s hq hR _).1]
  have y : spinTrace P q (-G) = 0 := by
    rw [← zero_sub G,spinTrace_sub,show spinTrace P q G = 0 from cubic_tau s hq hR hz,sub_zero]
    simp [spinTrace]
  obtain ⟨W,a,b,c,d,f,j,v,t,w,u,e⟩ := span s hq hR x y
  refine ⟨W,a,b,c,d,f,j,v,t,w,u,?_⟩
  unfold G at e
  linear_combination (norm := abel) -e

end SP03.Series.JetFrame.TraceFlow
end
