module
public import SP03.JetFrameLyap

/-! Reduction of all polynomial frame coefficients under simultaneous lift. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

open Jet
namespace Plan.Over
variable {p : Plan ℂ} {w : Plan F}

theorem middle (a : Plan.Over p w) : OverM p.middle w.middle := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact a.Z
  · exact Over₂.one
  · exact Over₂.zero
  · exact a.O
  · exact (a.S.mul a.Z).sub Over₂.one
  · exact a.S
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero

theorem last (a : Plan.Over p w) : OverM p.last w.last := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact (Over₂.k.mul a.O.tr).mul a.Z
  · exact Over₂.k.mul a.O.tr
  · exact Over₂.k

theorem linear (a : Plan.Over p w) : OverM p.linear w.linear := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact (a.Z.mul a.U.tr).neg.sub a.B₀.tr
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact (((a.S.mul a.Z).sub Over₂.one).mul a.U.tr).add (a.S.mul a.B₀.tr)
  · exact (a.O.mul a.U).neg
  · exact (a.O.mul a.B₀).neg
  · exact (a.O.mul a.C).neg
  · exact Over₂.zero
  · exact Over₂.k.mul ((Over₂.one.sub (a.O.tr.mul ((a.Z.mul a.A).add a.N.tr))).add a.P.tr)
  · exact Over₂.k.mul (a.Q.tr.sub (a.O.tr.mul (a.H.sub (a.Z.mul a.N))))
  · exact Over₂.k.mul (a.O.tr.mul ((a.Z.sub (a.Z.mul a.P)).sub a.Q))

theorem quadratic (a : Plan.Over p w) : OverM p.quadratic w.quadratic := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.k.mul ((a.O.tr.mul ((a.Z.mul a.U.tr).add a.B₀.tr)).add a.C.tr)
  · exact Over₂.zero
  · exact Over₂.zero
  · exact Over₂.zero

end Plan.Over

end SP03.Series.JetFrame
end
