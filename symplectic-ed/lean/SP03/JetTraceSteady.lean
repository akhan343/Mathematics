module
public import SP03.JetTraceNormalize
public import SP03.JetTraceBlock

/-! Reduction and integral support of the regularized fourth-order remainder. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

open Jet
def Paired (a : B ℂ) (x : B F) := Over₂ a x ∧ FixedB x
def Pairs (a : M ℂ) (x : M F) := ∀ i j, Paired (a i j) (x i j)
variable {A C : B ℂ} {X Z : B F}
namespace Paired
theorem zero : Paired 0 0 := ⟨Over₂.zero,FixedB.zero⟩
theorem one : Paired 1 1 := ⟨Over₂.one,FixedB.one⟩
theorem blade : Paired k k := ⟨Over₂.k,FixedB.k⟩
theorem add (x : Paired A X) (y : Paired C Z) : Paired (A+C) (X+Z) := ⟨x.1.add y.1,x.2.add y.2⟩
theorem sub (x : Paired A X) (y : Paired C Z) : Paired (A-C) (X-Z) := ⟨x.1.sub y.1,x.2.sub y.2⟩
theorem mul (x : Paired A X) (y : Paired C Z) : Paired (A*C) (X*Z) := ⟨x.1.mul y.1,x.2.mul y.2⟩
theorem tr (x : Paired A X) : Paired Aᵀ Xᵀ := ⟨x.1.tr,x.2.tr⟩
theorem neg (x : Paired A X) : Paired (-A) (-X) := ⟨x.1.neg,x.2.neg⟩
theorem half (x : Paired A X) : Paired (halfNeg A) (halfNeg X) := ⟨x.1.half,x.2.half⟩
theorem sm (x : Paired A X) : Paired ((0:ℂ) • A) (parameter • X) :=
  ⟨x.1.scale Tri.param.over,x.2.scale turn_s⟩
theorem sm2 (x : Paired A X) : Paired ((0:ℂ)^2 • A) (parameter^2 • X) := by
  rw [sq,sq,← smul_smul,← smul_smul]
  exact x.sm.sm
end Paired

namespace Pairs
variable {P T : M ℂ} {Q Y : M F} {S z a : B ℂ} {s v b : B F}

theorem add (h : Pairs P Q) (t : Pairs T Y) : Pairs (P+T) (Q+Y) := fun i j => (h i j).add (t i j)
theorem sub (h : Pairs P Q) (t : Pairs T Y) : Pairs (P-T) (Q-Y) := fun i j => (h i j).sub (t i j)
theorem mul (h : Pairs P Q) (t : Pairs T Y) : Pairs (P*T) (Q*Y) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_four]
  exact ((((h i 0).mul (t 0 j)).add ((h i 1).mul (t 1 j))).add ((h i 2).mul (t 2 j))).add
    ((h i 3).mul (t 3 j))

theorem o (h : Pairs P Q) (u : Paired S s) (w : Paired z v) (t : Paired a b) :
    Paired (regO P S z a) (regO Q s v b) :=
  (((h 2 2).add ((h 1 1).sub (w.mul t)).tr).add (u.mul (h 1 2))).half

theorem adjust (h : Pairs P Q) (g : Paired A X) : Pairs (topAdjust P A) (topAdjust Q X) := by
  intro i j
  by_cases l : i=0
  · simp only [topAdjust,of_apply,ite_eq_left l]
    exact g.tr.mul (h 0 j)
  simp only [topAdjust,of_apply,ite_eq_right l]
  exact h i j

theorem both (g : Paired A X) (f : Paired C Z) : Pairs (liftBoth A C) (liftBoth X Z) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact Paired.zero | exact Paired.one | exact g.tr | exact f
theorem cor (g : Paired A X) : Pairs (corner A) (corner X) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Paired.zero | exact g

theorem bend (h : Pairs P Q) (u : Paired S s) (w : Paired z v) (t : Paired a b) :
    Pairs (regBend P S z a 0) (regBend Q s v b parameter) := by
  have O := h.o u w t
  have U := (Paired.blade.mul (h 0 1)).neg
  have B₀ := (Paired.blade.mul (h 0 2)).neg
  have C := (Paired.blade.mul (h 0 3)).neg
  have W := ((Paired.blade.mul w).mul u).mul w
  intro i j
  fin_cases i <;> fin_cases j
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.blade.mul ((O.tr.mul ((w.mul U.tr).sm.add B₀.tr.sm2)).add C.tr.sm2)
  · exact (W.mul U).neg
  · exact (W.mul B₀).neg
  · exact (W.mul C).neg

theorem tilt (h : Pairs P Q) (u : Paired S s) (w : Paired z v) (t : Paired a b) :
    Pairs (normTilt P S z a 0) (normTilt Q s v b parameter) := by
  have O := h.o u w t
  have U := (Paired.blade.mul (h 0 1)).neg
  have B₀ := (Paired.blade.mul (h 0 2)).neg
  have C := (Paired.blade.mul (h 0 3)).neg
  have L := (((h 2 3).add Paired.one).add (u.mul (h 1 3))).sm.sub ((u.mul w).add (u.mul w))
  have D := ((h 1 3).sm.sub (w.add w)).sub (w.mul ((h 2 3).add (u.mul (h 1 3))))
  intro i j
  fin_cases i <;> fin_cases j
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact (w.mul U.tr).neg.sub B₀.tr.sm
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact (((u.mul w).sub Paired.one.sm).mul U.tr).add (u.mul B₀.tr).sm
  · exact (O.mul U).sm.neg
  · exact (O.mul B₀).sm.neg
  · exact (O.mul C).sm.neg
  · exact Paired.zero
  · exact Paired.blade.mul ((Paired.one.sub (O.tr.mul (h 1 1))).sm.add L.tr)
  · exact Paired.blade.mul (D.tr.sub (O.tr.mul (h 1 2)).sm)
  · exact Paired.zero

theorem top (h : Pairs P Q) (u : Paired S s) (w : Paired z v) (t : Paired a b) (g : Paired A X) :
    Pairs (tZero P S z a 0 A) (tZero Q s v b parameter X) := by
  have O := h.o u w t
  have U := Paired.blade.mul (g.tr.mul (h 0 1))
  have B₀ := Paired.blade.mul (g.tr.mul (h 0 2))
  have C := Paired.blade.mul (g.tr.mul (h 0 3))
  intro i j
  fin_cases i <;> fin_cases j
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact (w.mul U.tr).neg.sub B₀.tr.sm
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact (((u.mul w).sub Paired.one.sm).mul U.tr).add (u.mul B₀.tr).sm
  · exact (O.mul U).sm.neg
  · exact (O.mul B₀).sm.neg
  · exact (O.mul C).sm.neg
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
  · exact Paired.zero
end Pairs

theorem steady_rem {P₀ : M ℂ} {P : M F} {S₀ z₀ a₀ : B ℂ} {S z a H G : B F}
    (p : OverM P₀ P) (pf : FixedM P) (u : Over₂ S₀ S) (uf : FixedB S)
    (v : Over₂ z₀ z) (vf : FixedB z) (w : Over₂ a₀ a) (wf : FixedB a)
    (h : Over₂ 1 H) (hf : FixedB H) (g : Over₂ 1 G) (gf : FixedB G) :
    OverM (tRem P₀ S₀ z₀ a₀ 0 1 1) (tRem P S z a parameter H G) ∧
    FixedM (tRem P S z a parameter H G) := by
  have x : Pairs P₀ P := fun i j => ⟨p i j,pf i j⟩
  have b : Paired S₀ S := ⟨u,uf⟩
  have c : Paired z₀ z := ⟨v,vf⟩
  have d : Paired a₀ a := ⟨w,wf⟩
  have y : Paired 1 H := ⟨h,hf⟩
  have l : Paired 1 G := ⟨g,gf⟩
  have o := x.o b c d
  have m := l.mul (Paired.blade.mul (o.tr.mul ((c.add c).sub (x 1 3).sm)))
  have k := ((x.top b c d m).sub ((Pairs.cor m).mul (x.tilt b c d))).add
    ((Pairs.both y l).mul ((x.adjust l).bend b c d))
  exact ⟨fun i j => (k i j).1,fun i j => (k i j).2⟩

#print axioms steady_rem

end SP03.Series.JetFrame
end
