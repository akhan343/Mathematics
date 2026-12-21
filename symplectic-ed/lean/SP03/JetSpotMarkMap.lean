module
public import SP03.JetSpotSpin
public import SP03.JetFrameMark

/-! Transporting block derivatives at a marked point through the place. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {s : Place} {P T A B₁ : M ℂ} {D E J H : M K} {q : B ℂ} {v : B K}

theorem Fits.add (a : Fits s P D) (t : Fits s T E) : Fits s (P+T) (D+E) :=
  fun i j => (a i j).add (t i j)

theorem Fits.scale {x : ℂ} {y : K} (a : Fits s P D) (t : At s x y) :
    Fits s (x • P) (y • D) := fun i j => (a i j).scale t

theorem Fits.spinA {a b c d : B ℂ} {x y z w : B K}
    (l : Match s a x) (r : Match s b y) (u : Match s c z) (m : Match s d w) :
    Fits s (JetFrame.spinA a b c d) (JetFrame.spinA x y z w) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Match.zero | exact l | exact r | exact u | exact m | exact l.tr.neg | exact r.tr.neg | exact u.tr.neg | exact m.tr.neg

theorem Fits.spinB {a b : B ℂ} {x y : B K} (l : Match s a x) (r : Match s b y) :
    Fits s (JetFrame.spinB a b) (JetFrame.spinB x y) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact Match.zero | exact l | exact l.neg | exact r | exact r.neg |
      exact l.tr.neg | exact l.tr

theorem Fits.markC {a : B ℂ} {x : B K} (l : Match s a x) :
    Fits s (JetFrame.markC a) (JetFrame.markC x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Match.zero | exact l

theorem Fits.markW : Fits s JetFrame.markW JetFrame.markW := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Match.zero | exact Match.k.neg

namespace PlanMatch
variable {p x : Plan ℂ} {d y : Plan K}
theorem linear (a : PlanMatch s p d) : Fits s p.linear d.linear := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact (a.Z.mul a.U.tr).neg.sub a.B₀.tr
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact a.col
  · exact (a.O.mul a.U).neg
  · exact (a.O.mul a.B₀).neg
  · exact (a.O.mul a.C).neg
  · exact Match.zero
  · exact a.row
  · exact Match.k.mul (a.Q.tr.sub (a.O.tr.mul (a.H.sub (a.Z.mul a.N))))
  exact Match.k.mul (a.O.tr.mul ((a.Z.sub (a.Z.mul a.P)).sub a.Q))

theorem quadratic (a : PlanMatch s p d) : Fits s p.quadratic d.quadratic := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Match.zero | exact a.quad

theorem dquad (a : PlanMatch s p d) (b : PlanMatch s x y) :
    Fits s (p.dquad x) (d.dquad y) := by
  have z := Match.k.mul (((b.O.tr.mul ((a.Z.mul a.U.tr).add a.B₀.tr)).add
    (a.O.tr.mul (((b.Z.mul a.U.tr).add (a.Z.mul b.U.tr)).add b.B₀.tr))).add b.C.tr)
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Match.zero | exact z

theorem dlin (a : PlanMatch s p d) (b : PlanMatch s x y) :
    Fits s (p.dlin x) (d.dlin y) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact ((b.Z.mul a.U.tr).add (a.Z.mul b.U.tr)).neg.sub b.B₀.tr
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact a.dcol b
  · exact ((b.O.mul a.U).add (a.O.mul b.U)).neg
  · exact ((b.O.mul a.B₀).add (a.O.mul b.B₀)).neg
  · exact ((b.O.mul a.C).add (a.O.mul b.C)).neg
  · exact Match.zero
  · exact Match.k.mul (((b.O.tr.mul ((a.Z.mul a.A).add a.N.tr)).add
      (a.O.tr.mul (((b.Z.mul a.A).add (a.Z.mul b.A)).add b.N.tr))).neg.add b.P.tr)
  · exact a.drow b
  exact Match.k.mul ((b.O.tr.mul ((a.Z.sub (a.Z.mul a.P)).sub a.Q)).add
    (a.O.tr.mul ((b.Z.sub ((b.Z.mul a.P).add (a.Z.mul b.P))).sub b.Q)))
end PlanMatch

#print axioms PlanMatch.dlin

end SP03.Series.JetSpot
end
