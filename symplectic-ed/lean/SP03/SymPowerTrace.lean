module
public import SP03.SymPowerTraceExpand
public import SP03.SymPowerTraceChecks

/-! The two certified trace rows in the same quadratic column order
used by the projective power certificates. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower.Trace
open SymBoundary SymHidden SymmetricCut.Compressed
open SymmetricCut.Place.TracePole.Macaulay.Steps

theorem relation (p : Bool) :
    (∑ i : Fin 528, ∑ k : Fin 528, (SymHidden.read (row (table p) i.val) k.val : F) •
      (mon Tables.cols i * mon Tables.cols k)) ∈ valid Marked.chart p 4 := by
  have h := coefficient (u:=left) b_frame c_frame left_ok right_0_64 trace_ok p
  rw [expand_trace p h]
  exact expanded_mem p

#print axioms relation
end SP03.SymPower.Trace
end
