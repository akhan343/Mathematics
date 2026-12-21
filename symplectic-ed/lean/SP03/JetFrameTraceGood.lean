module
public import SP03.JetFrameTraceOffset
public import SP03.JetFourthActionFrame
public import SP03.JetTraceTiltLinear

/-! The two first-order frame velocities are infinitesimal symplectic
isometries. The order-two velocities depend linearly on the scale. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3300000
variable {P T Y : M ℂ} {q : B ℂ} {L R : ComplexMat 4}

theorem good_add {X Y : M ℂ} (x : Fourth.good L X) (y : Fourth.good L Y) (r : ℂ) :
    Fourth.good L (X+r • Y) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  rw [Fourth.good,← Third.data_add,← Third.data_scale]
  constructor
  · rw [lie] at a c ⊢
    rw [transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,add_add_add_comm,a,← smul_add,c,smul_zero,zero_add]
  rw [skew] at b d ⊢
  rw [transpose_add,transpose_smul,b,d,smul_neg,neg_add]

theorem good_left (f : DiagPole.Frame L R DiagPole.e) (P Y : M ℂ) (q : B ℂ) :
    Fourth.good L (left P q Y) := by
  unfold left
  dsimp only
  exact left_act f _ _ _ _

theorem good_right (f : DiagPole.Frame L R DiagPole.e) (q : B ℂ) (Y : M ℂ) :
    Fourth.good R (right q Y) := spinB_act f _ _ (by simp)

theorem zeroStep (P : M ℂ) (q : B ℂ) :
    spinDir P q + spinLeft P q * P + P * spinB 0 k = 0 := by
  rw [spinDir]
  abel

theorem free_add {X Y : M ℂ} (x : FreeBlocks X) (y : FreeBlocks Y) (r : ℂ) :
    FreeBlocks (X + r • Y) :=
  ⟨fun i => by simp [x.col,y.col],fun i => by simp [x.row,y.row]⟩

theorem motion_free (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0) (r : ℂ) :
    FreeBlocks (motionT P q r) :=
  free_add (adj_free s hq hR (E_blocks s hq hR).1) (adj_free s hq hR (traceL_30 P q)) r

theorem motion_sym (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0)
    (ht : tau P q (traceL P q) = 0) (r : ℂ) :
    (motionV P q r)ᵀ = motionV P q r := by
  rw [motionV,(zero_input s hq hR).1,zero_add,transpose_smul,stretch_sym (traceL_30 P q) ht]

theorem motion_step (P : M ℂ) (q : B ℂ) (r : ℂ) :
    motionT P q r + r • traceL P q + actC (motionV P q r)*anchor = Q P q r := by
  have c (v w : B ℂ) : actC (v + r • w) = markC v + r • markC w := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [actC,markC]
  rw [motionT,motionV,c,Matrix.add_mul,Matrix.smul_mul,show anchor=(markW : M ℂ) from rfl,
    Q,Z₀,lift,smul_add,smul_add]
  abel

theorem motion_eq (P : M ℂ) (q : B ℂ) (r : ℂ) :
    Q P q r + motionA P q r * P + P * motionB P q r +
      extra2 (spinLeft P q) (spinB 0 k) (spinDir P q) = 0 := by
  change Q P q r + motionA P q r * P + P * motionB P q r + E P q = 0
  simp only [Q,Z₀,lift,adj,motionA,motionB,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.mul_smul,smul_add,smul_sub,smul_neg]
  abel

end SP03.Series.JetFrame.TraceFlow
end
