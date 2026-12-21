module
public import SP03.JetSpotMarkUnits

/-! Parity of the two lanes at the coordinate mark. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

namespace Parity

def Even (A : B ℂ) := A 0 1=0 ∧ A 1 0=0
def Odd (A : B ℂ) := A 0 0=0 ∧ A 1 1=0

variable {A C : B ℂ}

theorem Even.one : Even 1 := by simp [Even]
theorem Even.zero : Even 0 := by simp [Even]
theorem Odd.k : Odd JetFrame.k := by simp [Odd,JetFrame.k]

theorem Even.add (a : Even A) (c : Even C) : Even (A+C) := by
  simp [Even,a.1,a.2,c.1,c.2]
theorem Even.sub (a : Even A) (c : Even C) : Even (A-C) := by
  simp [Even,a.1,a.2,c.1,c.2]
theorem Even.tr (a : Even A) : Even Aᵀ := by simp [Even,a.1,a.2]
theorem Even.neg (a : Even A) : Even (-A) := by simp [Even,a.1,a.2]
theorem Even.scale (a : Even A) (u : ℂ) : Even (u • A) := by simp [Even,a.1,a.2]
theorem Even.mul (a : Even A) (c : Even C) : Even (A*C) := by
  simp [Even,Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2,c.1,c.2]
theorem Even.cross (a : Even A) (c : Odd C) : Odd (A*C) := by
  simp [Odd,Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2,c.1,c.2]

theorem Odd.add (a : Odd A) (c : Odd C) : Odd (A+C) := by
  simp [Odd,a.1,a.2,c.1,c.2]
theorem Odd.sub (a : Odd A) (c : Odd C) : Odd (A-C) := by
  simp [Odd,a.1,a.2,c.1,c.2]
theorem Odd.tr (a : Odd A) : Odd Aᵀ := by simp [Odd,a.1,a.2]
theorem Odd.neg (a : Odd A) : Odd (-A) := by simp [Odd,a.1,a.2]
theorem Odd.scale (a : Odd A) (u : ℂ) : Odd (u • A) := by simp [Odd,a.1,a.2]
theorem Odd.mul (a : Odd A) (c : Even C) : Odd (A*C) := by
  simp [Odd,Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2,c.1,c.2]
theorem Odd.cross (a : Odd A) (c : Odd C) : Even (A*C) := by
  simp [Even,Matrix.mul_apply,Fin.sum_univ_two,a.1,a.2,c.1,c.2]

theorem Even.inv (a : Even A) : Even A⁻¹ := by
  rw [Matrix.inv_def,adjugate_fin_two]
  apply Even.scale
  simp [Even,a.1,a.2]

theorem Even.left (a : Even A) (c : Even C) : Even (Jet.lyapLeft A C) := by
  apply Even.scale
  simp [Even,Jet.lyapNum,a.1,a.2,c.1,c.2]

theorem Even.right (a : Even A) (c : Even C) : Even (Jet.lyapRight A C) :=
  a.tr.left c.tr

theorem Odd.trace (a : Odd A) : A.trace = 0 := by rw [trace_fin_two,a.1,a.2,add_zero]

def Same (P : M ℂ) := ∀ i j, Even (P i j)

theorem same_reduced {P Q : Four} {U V : Tall} {S : B ℂ} {i : ℂ}
    (f : Even (Uᵀ*P*U)) (t : Even (Uᵀ*Q*U)) (h : Even (Uᵀ*P*V))
    (j : Even (Uᵀ*Q*V)) (l : Even (Vᵀ*P*V)) (w : Even (Vᵀ*Q*V)) (s : Even S) :
    Same (reduced i P Q U V S) := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact Even.zero
  · exact (j.tr.sub ((h.tr.mul s).mul t)).scale _
  · exact (l.sub ((h.tr.mul s).mul h)).neg
  · exact (w.sub ((h.tr.mul s).mul j)).scale _
  · exact (Even.one.add Even.one).neg
  · exact (s.mul t).scale _
  · exact (s.mul h).scale _
  · exact (s.mul j).scale _
  · exact Even.zero
  · exact f.scale _
  · exact Even.zero
  · exact h.scale _
  · exact Even.zero
  · exact Even.zero
  · exact Even.zero
  exact Even.one

theorem pair (d : Fin 4 → ℂ) :
    Even ((nx 0)ᵀ*diagonal d*nx 0) ∧ Even ((nx 0)ᵀ*diagonal d*vx 0) ∧
    Even ((vx 0)ᵀ*diagonal d*vx 0) := by
  simp only [Even,Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  simp [nx,vx,normalN,normalV,diagonal]

theorem same (d : Idx 4 → ℂ) : Same (px d 0) ∧ Even (qx d 0) := by
  have a := pair (pD d)
  have b := pair (qD d)
  rw [px,qx,sx,fx,product_eq,sum_eq]
  exact ⟨same_reduced a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 a.1.inv,a.1.inv.scale _⟩

theorem zeros {P : M ℂ} {q : B ℂ} (h : Same P) (e : Even q) :
    axis P q = 0 ∧ spinSkew P q = 0 := by
  have t := (h 1 1).left (h 2 1)
  have z := (h 1 1).right (h 1 2)
  have a := (h 2 1).add (t.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have o : Even (canonical P).O := (((h 2 2).add n).add (t.mul (h 1 2))).neg.scale _
  have p := (((h 2 3).add Even.one).sub (t.mul z)).add (t.mul ((h 1 3).sub z))
  have r := ((h 1 3).sub z).sub (z.mul p)
  have u := (Odd.k.mul (h 0 1)).neg
  have w := (Odd.k.mul (h 0 2)).neg
  have c := (Odd.k.mul (h 0 3)).neg
  have m := (((t.mul z).sub Even.one).cross u.tr).add (t.cross w.tr)
  have l := Odd.k.mul (r.tr.sub (o.tr.mul (((h 1 2).add (z.mul n)).sub (z.mul n))))
  have y := Odd.k.mul ((Even.one.sub (o.tr.mul ((z.mul a).add n.tr))).add p.tr)
  have j := Odd.k.cross ((o.tr.cross ((z.cross u.tr).add w.tr)).add c.tr)
  have i := j.sub ((y.mul e).cross m)
  exact ⟨(l.add (e.cross m)).trace,sub_eq_zero.mpr (i.1.trans i.2.symm)⟩

end Parity

theorem mark_zero (d : Idx 4 → ℂ) : angle d 0 = 0 ∧ spinSkew (px d 0) (qx d 0) = 0 :=
  Parity.zeros (Parity.same d).1 (Parity.same d).2

#print axioms mark_zero

end SP03.Series.JetSpot
end
