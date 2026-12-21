module
public import SP03.JetFrameTraceThird

/-! Dependence on the first correction to the scale. The lower-left
skew part of the fourth term is independent of the third cancellation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 4000000
variable {P W : M ℂ} {q v : B ℂ}

def thirdInput (P : M ℂ) (q : B ℂ) (r : ℂ) (W : M ℂ) (v : B ℂ) :=
  W + R P q r + actC v * anchor

def quartic (P : M ℂ) (q : B ℂ) (r : ℂ) (W A B : M ℂ) (v : JetFrame.B ℂ) :=
  extra4 (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r) A B
    (spinDir P q) (Q P q r) (thirdInput P q r W v)

theorem third_input (P : M ℂ) (q : B ℂ) (r : ℂ) (W : M ℂ) (v : B ℂ) (μ : ℂ) :
    W + μ • adj P q (traceL P q) + r • traceK P q (motionT P q r) + μ • traceL P q +
      actC (v + μ • stretch q (traceL P q)) * anchor =
        thirdInput P q r W v + μ • lift P q (traceL P q) := by
  have c (v w : B ℂ) : actC (v + μ • w) = actC v + μ • markC w := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [actC,markC]
  rw [c,Matrix.add_mul,Matrix.smul_mul,thirdInput,motionK,R,lift,
    show (markW : M ℂ)=anchor from rfl,smul_add μ,smul_add μ]
  abel

theorem third_eq {A D : M ℂ} {r : ℂ}
    (z : W + actC v * anchor + A * P + P * D + cubic P q r = 0) (μ : ℂ) :
    thirdInput P q r W v + μ • lift P q (traceL P q) +
      (A + μ • left P q (traceL P q)) * P + P * (D + μ • right q (traceL P q)) +
      extra3 (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r)
        (spinDir P q) (Q P q r) = 0 := by
  have e : lift P q (traceL P q) = -(left P q (traceL P q)*P) - P*right q (traceL P q) := by
    unfold lift adj
    abel
  rw [thirdInput,e,Matrix.add_mul,Matrix.mul_add P D,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_neg]
  rw [cubic] at z
  linear_combination (norm := abel) z

theorem fourth_eq (P : M ℂ) (q : B ℂ) (W A D J X : M ℂ) (v : B ℂ) (r μ : ℂ) :
    X + J + μ • (traceK P q (motionT P q r) + r • traceN P q (adj P q (traceL P q))) +
      extra4 (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r)
        (A + μ • left P q (traceL P q)) (D + μ • right q (traceL P q)) (spinDir P q)
        (Q P q r) (thirdInput P q r W v + μ • lift P q (traceL P q)) =
      X + (J + quartic P q r W A D v + μ • changeRate P q r) := by
  rw [motionK]
  simp only [quartic,changeRate,N,extra4,drift,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

theorem free_corner (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0)
    (w : FreeBlocks W) (A D : M ℂ) (v : B ℂ) :
    (spinLeft P q * (W + actC v*anchor) + (W + actC v*anchor)*spinB 0 k +
      A*spinDir P q + spinDir P q*D : M ℂ) 3 0 = v := by
  have x := spinDir_free s hq hR
  simp only [Matrix.add_apply,Matrix.mul_apply]
  simp [spinLeft,spinA,spinB,actC,anchor,Fin.sum_univ_succ,w.col,w.row,x.col,x.row,
    Matrix.mul_assoc,k_square]

theorem quartic_aux (A B A₂ B₂ A₃ B₃ V Q R W X : M ℂ) :
    extra4 A B A₂ B₂ A₃ B₃ V Q (W+R+X) =
      extra4 A B A₂ B₂ 0 0 V Q R +
      (1/2:ℂ) • (A * (W+X) + (W+X)*B + A₃*V + V*B₃) := by
  simp only [extra4,Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,smul_add]
  module

theorem quarter_gap_aux (X Y Z : M ℂ) (v : B ℂ) (hv : vᵀ=v)
    (w : Y 3 0 = v) (e : Z = X + (1/2:ℂ) • Y) : skewGap Z = tGap (X 3 0) := by
  have y : v 0 1 = v 1 0 := congrArg (fun X : B ℂ => X 1 0) hv
  rw [skewGap,e,Matrix.add_apply,Matrix.smul_apply,w,tGap]
  simp only [Matrix.add_apply,Matrix.smul_apply,y]
  abel

theorem quartic_gap (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0)
    (w : FreeBlocks W) (A D : M ℂ) (hv : vᵀ=v) :
    skewGap (quartic P q (rate P q) W A D v) = radial P q := by
  let r := rate P q
  let G := extra4 (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r)
    0 0 (spinDir P q) (Q P q r) (R P q r)
  exact quarter_gap_aux G _ _ v hv (free_corner s hq hR w A D v)
    (quartic_aux (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r)
      A D (spinDir P q) (Q P q r) (R P q r) W (actC v * anchor))

#print axioms quartic_gap
end SP03.Series.JetFrame.TraceFlow
end
