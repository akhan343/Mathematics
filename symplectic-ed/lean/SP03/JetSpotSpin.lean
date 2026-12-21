module
public import SP03.JetSpotAxis
public import SP03.JetFrameSpin

/-! Reduction of the two transverse second-order obstructions at a stationary direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3600000

variable {s : Place} {P T : M ℂ} {D E : M K} {q : B ℂ} {v : B K}

namespace Fits

theorem mul (a : Fits s P D) (b : Fits s T E) : Fits s (P*T) (D*E) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_four]
  exact ((((a i 0).mul (b 0 j)).add ((a i 1).mul (b 1 j))).add ((a i 2).mul (b 2 j))).add
    ((a i 3).mul (b 3 j))

theorem neg (a : Fits s P D) : Fits s (-P) (-D) := fun i j => (a i j).neg

theorem sub (a : Fits s P D) (b : Fits s T E) : Fits s (P-T) (D-E) :=
  fun i j => (a i j).sub (b i j)

theorem spin_left (a : Fits s P D) (e : Match s q v) :
    Fits s (spinLeft P q) (spinLeft D v) := by
  have u := (At.two s).inv (by decide +kernel)
  have x := ((Match.k.mul e).mul (a 2 3)).tr
  have b := ((a 0 2).mul Match.k).scale u
  have c := (Match.k.mul e).neg.tr
  have d := ((a 1 2).mul Match.k).scale u
  intro i j
  fin_cases i <;> fin_cases j
  · exact x
  · exact b
  · exact Match.zero
  · exact Match.zero
  · exact c
  · exact d
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact Match.zero
  · exact d.tr.neg
  · exact b.tr.neg
  · exact Match.zero
  · exact Match.zero
  · exact c.tr.neg
  exact x.tr.neg

theorem spin_right : Fits s (spinB 0 k) (spinB 0 k) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spinB] <;>
    first | exact Match.zero | exact Match.k | exact Match.k.neg

theorem spin_dir (a : Fits s P D) (e : Match s q v) :
    Fits s (spinDir P q) (spinDir D v) :=
  ((a.spin_left e).mul a).neg.sub (a.mul spin_right)
end Fits

structure PlanMatch (s : Place) (p : Plan ℂ) (d : Plan K) : Prop where
  U : Match s p.U d.U
  B₀ : Match s p.B₀ d.B₀
  C : Match s p.C d.C
  A : Match s p.A d.A
  N : Match s p.N d.N
  P : Match s p.P d.P
  H : Match s p.H d.H
  Q : Match s p.Q d.Q
  O : Match s p.O d.O
  S : Match s p.S d.S
  Z : Match s p.Z d.Z

theorem Fits.plan (a : Fits s P D) (hd : (D 1 1).det≠0) (ht : (D 1 1).trace≠0) :
    PlanMatch s (canonical P) (canonical D) := by
  have t := (a 1 1).left (a 2 1) hd ht
  have z := (a 1 1).right (a 1 2) hd ht
  have x := (a 2 1).add (t.mul (a 1 1))
  have n := ((a 1 1).sub (z.mul x)).tr
  have o := (((a 2 2).add n).add (t.mul (a 1 2))).half
  have p := (((a 2 3).add Match.one).sub (t.mul z)).add (t.mul ((a 1 3).sub z))
  exact ⟨(Match.k.mul (a 0 1)).neg,(Match.k.mul (a 0 2)).neg,(Match.k.mul (a 0 3)).neg,
    x,n,p,(a 1 2).add (z.mul n),((a 1 3).sub z).sub (z.mul p),o,t,z⟩

theorem Fits.deriv (a : Fits s P D) (t : Fits s T E)
    (hd : (D 1 1).det≠0) (ht : (D 1 1).trace≠0) :
    PlanMatch s (derivPlan P T) (derivPlan D E) := by
  have p := a.plan hd ht
  have m := (a 1 1).left ((t 2 1).add (p.S.mul (t 1 1))) hd ht
  have z := (a 1 1).right ((t 1 2).add ((t 1 1).mul p.Z)) hd ht
  have x := (t 2 1).add ((m.mul (a 1 1)).add (p.S.mul (t 1 1)))
  have n := ((t 1 1).sub ((z.mul p.A).add (p.Z.mul x))).tr
  have h := (t 1 2).add ((z.mul p.N).add (p.Z.mul n))
  have o := (((t 2 2).add n).add ((m.mul (a 1 2)).add (p.S.mul (t 1 2)))).half
  have v := ((t 2 3).sub ((m.mul p.Z).add (p.S.mul z))).add
    ((m.mul ((a 1 3).sub p.Z)).add (p.S.mul ((t 1 3).sub z)))
  exact ⟨(Match.k.mul (t 0 1)).neg,(Match.k.mul (t 0 2)).neg,(Match.k.mul (t 0 3)).neg,
    x,n,v,h,((t 1 3).sub z).sub ((z.mul p.P).add (p.Z.mul v)),o,m,z⟩

namespace PlanMatch
variable {p x : Plan ℂ} {d y : Plan K}
theorem quad (a : PlanMatch s p d) : Match s (p.quadratic 3 0) (d.quadratic 3 0) :=
  Match.k.mul ((a.O.tr.mul ((a.Z.mul a.U.tr).add a.B₀.tr)).add a.C.tr)

theorem row (a : PlanMatch s p d) : Match s (p.linear 3 1) (d.linear 3 1) :=
  Match.k.mul ((Match.one.sub (a.O.tr.mul ((a.Z.mul a.A).add a.N.tr))).add a.P.tr)

theorem col (a : PlanMatch s p d) : Match s (p.linear 2 0) (d.linear 2 0) :=
  (((a.S.mul a.Z).sub Match.one).mul a.U.tr).add (a.S.mul a.B₀.tr)

theorem drow (a : PlanMatch s p d) (b : PlanMatch s x y) :
    Match s (p.dlin x 3 2) (d.dlin y 3 2) :=
  Match.k.mul (b.Q.tr.sub ((b.O.tr.mul (a.H.sub (a.Z.mul a.N))).add
    (a.O.tr.mul (b.H.sub ((b.Z.mul a.N).add (a.Z.mul b.N))))))

theorem dcol (a : PlanMatch s p d) (b : PlanMatch s x y) :
    Match s (p.dlin x 2 0) (d.dlin y 2 0) :=
  ((((b.S.mul a.Z).add (a.S.mul b.Z)).mul a.U.tr).add
    (((a.S.mul a.Z).sub Match.one).mul b.U.tr)).add ((b.S.mul a.B₀.tr).add (a.S.mul b.B₀.tr))
end PlanMatch

theorem Fits.spin_at (h : Fits s P D) (e : Match s q v)
    (hd : (D 1 1).det≠0) (ht : (D 1 1).trace≠0) :
    At s (spinSkew P q) (spinSkew D v) ∧ At s (spinSlope P q) (spinSlope D v) := by
  have p := h.plan hd ht
  have a := p.quad.sub ((p.row.mul e).mul p.col)
  have t := h.spin_dir e
  have b := h.deriv t hd ht
  exact ⟨(a 0 1).sub (a 1 0),
    ((p.drow b).add (e.mul ((p.dcol b).sub (((t 2 1).mul e).mul p.col)))).trace⟩

#print axioms Fits.spin_at

end SP03.Series.JetSpot
end
