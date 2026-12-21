module
public import SP03.JetFrameCurveBlock

/-! Differentiation of the moving Lyapunov solve using uniqueness. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet

namespace Diff
variable {A C U V : B ℂ} {X Y : B F}

theorem sym (x : Diff A X U) (s : Xᵀ = X) : Uᵀ = U := by
  rw [← x.slope]
  exact congrArg readOne s

theorem skew (x : Diff A X U) (s : Xᵀ = -X) : Uᵀ = -U := by
  have z := x.tr.slope
  rw [s,x.neg.slope] at z
  exact z.symm

theorem left (x : Diff A X U) (y : Diff C Y V) (d : A.det ≠ 0) (t : A.trace ≠ 0) :
    Diff (lyapLeft A C) (lyapLeft X Y) (lyapLeft A (V + lyapLeft A C * U)) := by
  have e := x.over.det.ne d
  have h := x.over.trace.ne t
  have l : Diff (lyapLeft A C) (lyapLeft X Y) (readOne (lyapLeft X Y)) :=
    ⟨x.over.left y.over d t, x.fixed.left y.fixed e h, rfl⟩
  refine ⟨l.over,l.fixed,lyapLeft_unique _ _ _ d t (l.sym (lyapLeft_sym X Y)) ?_⟩
  have a := (y.add (l.mul x)).skew (lyapLeft_skew X Y e h)
  rwa [add_right_comm,add_assoc]

theorem right (x : Diff A X U) (y : Diff C Y V) (d : A.det ≠ 0) (t : A.trace ≠ 0) :
    Diff (lyapRight A C) (lyapRight X Y) (lyapRight A (V + U * lyapRight A C)) := by
  simpa only [lyapRight,transpose_add,transpose_mul,lyapLeft_sym] using
    x.tr.left y.tr (by simpa using d) (by simpa using t)

theorem gap (x : Diff A X U) (i j : Fin 2) (r : ℚ) (u : r < 2) :
    (X i j - (HahnSeries.single 0 (A i j) + HahnSeries.single 1 (U i j))).coeff r = 0 := by
  rw [HahnSeries.coeff_sub,HahnSeries.coeff_add]
  by_cases z : r=0
  · simp [z,(x.over i j).2]
  by_cases w : r=1
  · simp [w,x.coeff]
  rcases lt_or_ge r 0 with v|v
  · simp [(x.over i j).1 _ v,z,w]
  simp [gap_two (x.fixed_entry i j) v u z w,z,w]
end Diff

def DiffM (D : M ℂ) (Y : M F) (T : M ℂ) := ∀ i j, Diff (D i j) (Y i j) (T i j)

theorem DiffM.over {D T : M ℂ} {Y : M F} (h : DiffM D Y T) : OverM D Y :=
  fun i j => (h i j).over

theorem DiffM.fixed {D T : M ℂ} {Y : M F} (h : DiffM D Y T) : FixedM Y :=
  fun i j => (h i j).fixed

theorem DiffM.jet {D T : M ℂ} {Y : M F} (h : DiffM D Y T) :
    DiagPhase.Jet (join Y) (join D) (join T) :=
  fun i j => (h (place i) (place j)).gap (lane i) (lane j)

structure Plan.DiffAt (p : Plan ℂ) (w : Plan F) (t : Plan ℂ) : Prop where
  U : Diff p.U w.U t.U
  B₀ : Diff p.B₀ w.B₀ t.B₀
  C : Diff p.C w.C t.C
  A : Diff p.A w.A t.A
  N : Diff p.N w.N t.N
  P : Diff p.P w.P t.P
  H : Diff p.H w.H t.H
  Q : Diff p.Q w.Q t.Q
  O : Diff p.O w.O t.O
  S : Diff p.S w.S t.S
  Z : Diff p.Z w.Z t.Z

theorem diff_solve {D T : M ℂ} {Y : M F} (h : DiffM D Y T)
    (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    Plan.DiffAt (canonical D) (canonical Y) (derivPlan D T) := by
  have s := (h 1 1).left (h 2 1) hd ht
  have z := (h 1 1).right (h 1 2) hd ht
  have a := (h 2 1).add (s.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have v := ((h 2 3).add_one.sub (s.mul z)).add (s.mul ((h 1 3).sub z))
  exact ⟨(h 0 1).pre_k.neg,(h 0 2).pre_k.neg,(h 0 3).pre_k.neg,
    a,n,v,(h 1 2).add (z.mul n),((h 1 3).sub z).sub (z.mul v),
    (((h 2 2).add n).add (s.mul (h 1 2))).half,s,z⟩

namespace Plan.DiffAt
variable {p t : Plan ℂ} {w : Plan F}

theorem linear (a : Plan.DiffAt p w t) : DiffM p.linear w.linear (p.dlin t) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact (a.Z.mul a.U.tr).neg.sub a.B₀.tr
  · exact Diff.zero
  · exact Diff.zero
  · exact Diff.zero
  · exact ((a.S.mul a.Z).sub_one.mul a.U.tr).add (a.S.mul a.B₀.tr)
  · exact (a.O.mul a.U).neg
  · exact (a.O.mul a.B₀).neg
  · exact (a.O.mul a.C).neg
  · exact Diff.zero
  · exact ((a.O.tr.mul ((a.Z.mul a.A).add a.N.tr)).one_sub.add a.P.tr).pre_k
  · exact (a.Q.tr.sub (a.O.tr.mul (a.H.sub (a.Z.mul a.N)))).pre_k
  exact (a.O.tr.mul ((a.Z.sub (a.Z.mul a.P)).sub a.Q)).pre_k

theorem fixed (a : Plan.DiffAt p w t) : Plan.Fixed w :=
  ⟨a.U.fixed,a.B₀.fixed,a.C.fixed,a.A.fixed,a.N.fixed,a.P.fixed,a.H.fixed,a.Q.fixed,a.O.fixed,a.S.fixed,a.Z.fixed⟩
end Plan.DiffAt

end SP03.Series.JetFrame
end
