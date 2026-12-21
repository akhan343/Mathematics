module
public import SP03.JetFrameTraceFourth
public import SP03.JetFrameTraceFinish

/-! At a simple trace contact the two tests choose a nonzero scale,
the fourth radial obstruction fixes the target multiple, and the change
of scale removes the last angular discrepancy. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 4800000

theorem gap_shift {J : M ℂ} (j : J 3 0=0) (G : M ℂ) : skewGap (J+G) = skewGap G := by
  rw [skewGap,Matrix.add_apply,j,zero_add,skewGap]

theorem rearrange {T X D E A B C W : M ℂ}
    (h : T+X = D+E) (w : D+E+A+B+C = W) : T+A+B+C+X = W := by
  rw [← h] at w
  linear_combination (norm := abel) w

theorem solve {L R : ComplexMat 4} {P Y : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0)
    (hy : (Y 3 0)ᵀ ≠ Y 3 0) (ht : tau P q (traceL P q) = 0)
    (hx : lin P q≠0) (hz : quad P q≠0) (hg : radial P q≠0) :
    ∃ (r : ℂ) (V W X : M ℂ) (v₂ : B ℂ), r≠0 ∧ FreeBlocks V ∧ FreeBlocks W ∧ FreeBlocks X ∧
      ∀ J : M ℂ, J 3 0 = 0 →
      ∃ (μ b : ℂ) (C A B₁ A₂ B₂ A₃ B₃ A₄ B₄ : M ℂ) (v₃ v₄ : B ℂ),
        b≠0 ∧ FreeBlocks C ∧
        Fourth.good L A ∧ Fourth.good R B₁ ∧ Fourth.good L A₂ ∧ Fourth.good R B₂ ∧
        Fourth.good L A₃ ∧ Fourth.good R B₃ ∧ Fourth.good L A₄ ∧ Fourth.good R B₄ ∧
        v₂ᵀ=v₂ ∧ v₃ᵀ=v₃ ∧ v₄ᵀ=v₄ ∧
        spinDir P q + A*P + P*B₁ = 0 ∧
        V + r • traceL P q + actC v₂ * anchor + A₂*P + P*B₂ + extra2 A B₁ (spinDir P q) = 0 ∧
        W + μ • X + r • traceK P q V + μ • traceL P q + actC v₃ * anchor + A₃*P + P*B₃ +
          extra3 A B₁ A₂ B₂ (spinDir P q) (V + r • traceL P q + actC v₂ * anchor) = 0 ∧
        C + J + μ • (traceK P q V + r • traceN P q X) + actC v₄ * anchor + A₄*P + P*B₄ +
          extra4 A B₁ A₂ B₂ A₃ B₃ (spinDir P q) (V + r • traceL P q + actC v₂ * anchor)
            (W + μ • X + r • traceK P q V + μ • traceL P q + actC v₃ * anchor) = b • Y := by
  let r := TraceFlow.rate P q
  let X := adj P q (traceL P q)
  let V := motionT P q r
  have nr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hz
  obtain ⟨W,a,m,c,d,f₃,j₃,v,w,hj,hv,z⟩ := cubic_move s hq hR hz
  let A₃ := actA a m c d
  let B₃ := actB f₃ j₃
  have t : FreeBlocks X := adj_free s hq hR (traceL_30 P q)
  refine ⟨r,V,W,X,motionV P q r,nr,motion_free s hq hR r,w,t,?_⟩
  intro J j
  have g : skewGap (J + quartic P q r W A₃ B₃ v) ≠ 0 := by
    rw [gap_shift j]
    exact (quartic_gap s hq hR w A₃ B₃ hv).trans_ne hg
  have l : tau P q (changeRate P q r) ≠ 0 := (delta_tau P q hz).trans_ne (neg_ne_zero.mpr hx)
  obtain ⟨μ,b,C,a₄,m₄,c₄,d₄,f₄,j₄,v₄,nb,t₄,k₄,h₄,y₄⟩ :=
    transverse s hq hR hy g (cubic_corner s hq hR r).2 l
  have gl : Fourth.good L (spinLeft P q) := by
    unfold spinLeft
    exact left_act f _ _ _ _
  have gb : Fourth.good R (spinB 0 k) := spinB_act f _ _ k_tr
  have l₂ : Fourth.good L (motionA P q r) := good_add (good_left f _ _ _) (good_left f _ _ _) r
  have m₂ : Fourth.good R (motionB P q r) := good_add (good_right f _ _) (good_right f _ _) r
  have l₃ : Fourth.good L (A₃ + μ • left P q (traceL P q)) :=
    good_add (left_act f a m c d) (good_left f _ _ _) μ
  have m₃ : Fourth.good R (B₃ + μ • right q (traceL P q)) :=
    good_add (right_act f f₃ j₃ hj) (good_right f _ _) μ
  have v₃ : (v + μ • stretch q (traceL P q))ᵀ = v + μ • stretch q (traceL P q) := by
    rw [transpose_add,transpose_smul,hv,stretch_sym (traceL_30 P q) ht]
  refine ⟨μ,b,C,_,_,_,_,_,_,actA a₄ m₄ c₄ d₄,actB f₄ j₄,_,v₄,nb,t₄,gl,gb,l₂,m₂,l₃,m₃,
    left_act f _ _ _ _,right_act f _ _ k₄,motion_sym s hq hR ht r,v₃,h₄,zeroStep _ _,?_,?_,?_⟩
  · unfold V
    rw [motion_step]
    exact motion_eq P q r
  · unfold V X
    rw [motion_step,third_input]
    exact third_eq z μ
  unfold V X
  rw [motion_step,third_input]
  exact rearrange (fourth_eq P q W A₃ B₃ J C v r μ) y₄

#print axioms solve
end SP03.Series.JetFrame.TraceFlow
end
