module
public import SP03.JetFrameTraceTest
public import SP03.JetSpotTraceSample

/-! Explicit checks of the three rational obstructions at the four trace
contacts, for each residue of the imaginary unit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot.Trace
open Matrix JetFrame JetFrame.TraceFlow
set_option maxHeartbeats 9500000
set_option maxRecDepth 21000

def tests (i t : K) :=
  let P := grid i t
  let q := qq i t
  (spinDir P q 1 1).trace ≠ 0 ∧ lin P q ≠ 0 ∧ quad P q ≠ 0 ∧ radial P q ≠ 0

set_option Elab.async false

private theorem test_4_0 : tests 4 (angles 0) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_4_1 : tests 4 (angles 1) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_4_2 : tests 4 (angles 2) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_4_3 : tests 4 (angles 3) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_13_0 : tests 13 (angles 0) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_13_1 : tests 13 (angles 1) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_13_2 : tests 13 (angles 2) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem test_13_3 : tests 13 (angles 3) := by
  simp only [tests,radial,TraceFlow.rate,lin,quad,tau,drift,TraceFlow.H,N,motionA,motionB,Q,TraceFlow.R,
    traceN,traceK,traceL,tS',tZ',tS,tZ,tA,tAlpha,tBeta,tBeta',tRight,tLeft,
    qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

private theorem both_tests : ∀ j : Fin 4, tests 4 (angles j) ∧ tests 13 (angles j) := by
  intro j
  fin_cases j
  · exact ⟨test_4_0,test_13_0⟩
  · exact ⟨test_4_1,test_13_1⟩
  · exact ⟨test_4_2,test_13_2⟩
  · exact ⟨test_4_3,test_13_3⟩

theorem checks (i : K) (h : i=4 ∨ i=13) (j : Fin 4) : tests i (angles j) := by
  rcases h with rfl|rfl
  · exact (both_tests j).1
  exact (both_tests j).2

#print axioms checks
end SP03.Series.JetSpot.Trace
end
