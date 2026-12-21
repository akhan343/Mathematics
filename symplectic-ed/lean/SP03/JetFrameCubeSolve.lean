module
public import SP03.JetFrameCubeBlock

/-! The differential also governs the second coefficient difference when the first jet is fixed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet

namespace Twin
variable {A C U V : B ℂ} {X Y W Z : B F}

theorem sym (x : Twin A X Y U) (s₁ : Xᵀ = X) (s₂ : Yᵀ = Y) : Uᵀ = U := by
  have z := x.tr.delta
  rw [s₁,s₂,x.delta] at z
  exact z.symm

theorem skew (x : Twin A X Y U) (s₁ : Xᵀ = -X) (s₂ : Yᵀ = -Y) : Uᵀ = -U := by
  have z := x.tr.delta
  rw [s₁,s₂,x.neg.delta] at z
  exact z.symm

theorem left (x : Twin A X Y U) (w : Twin C W Z V) (d : A.det ≠ 0) (t : A.trace ≠ 0) :
    Twin (lyapLeft A C) (lyapLeft X W) (lyapLeft Y Z) (lyapLeft A (V + lyapLeft A C * U)) := by
  obtain ⟨_,a,b⟩ := x.same
  obtain ⟨_,c,e⟩ := w.same
  have l : Twin (lyapLeft A C) (lyapLeft X W) (lyapLeft Y Z)
      (readTwo (lyapLeft X W - lyapLeft Y Z)) :=
    ⟨⟨_,a.left c d t,b.left e d t⟩,rfl⟩
  refine ⟨l.same,lyapLeft_unique _ _ _ d t (l.sym (lyapLeft_sym _ _) (lyapLeft_sym _ _)) ?_⟩
  have k := (w.add (l.mul x)).skew
    (lyapLeft_skew X W (a.over.det.ne d) (a.over.trace.ne t))
    (lyapLeft_skew Y Z (b.over.det.ne d) (b.over.trace.ne t))
  rwa [add_right_comm,add_assoc]

theorem right (x : Twin A X Y U) (w : Twin C W Z V) (d : A.det ≠ 0) (t : A.trace ≠ 0) :
    Twin (lyapRight A C) (lyapRight X W) (lyapRight Y Z) (lyapRight A (V + U * lyapRight A C)) := by
  simpa only [lyapRight,transpose_add,transpose_mul,lyapLeft_sym] using
    x.tr.left w.tr (by simpa using d) (by simpa using t)
end Twin

def TwinM (D : M ℂ) (Y W : M F) (T : M ℂ) := ∀ i j, Twin (D i j) (Y i j) (W i j) (T i j)

structure Plan.TwinAt (p : Plan ℂ) (w y : Plan F) (t : Plan ℂ) : Prop where
  U : Twin p.U w.U y.U t.U
  B₀ : Twin p.B₀ w.B₀ y.B₀ t.B₀
  C : Twin p.C w.C y.C t.C
  A : Twin p.A w.A y.A t.A
  N : Twin p.N w.N y.N t.N
  P : Twin p.P w.P y.P t.P
  H : Twin p.H w.H y.H t.H
  Q : Twin p.Q w.Q y.Q t.Q
  O : Twin p.O w.O y.O t.O
  S : Twin p.S w.S y.S t.S
  Z : Twin p.Z w.Z y.Z t.Z

theorem twin_solve {D T : M ℂ} {Y W : M F} (h : TwinM D Y W T)
    (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0) :
    Plan.TwinAt (canonical D) (canonical Y) (canonical W) (derivPlan D T) := by
  have s := (h 1 1).left (h 2 1) hd ht
  have z := (h 1 1).right (h 1 2) hd ht
  have a := (h 2 1).add (s.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have v := ((h 2 3).add_one.sub (s.mul z)).add (s.mul ((h 1 3).sub z))
  exact ⟨(h 0 1).pre_k.neg,(h 0 2).pre_k.neg,(h 0 3).pre_k.neg,
    a,n,v,(h 1 2).add (z.mul n),((h 1 3).sub z).sub (z.mul v),
    (((h 2 2).add n).add (s.mul (h 1 2))).half,s,z⟩

namespace Plan.TwinAt
variable {p t : Plan ℂ} {w y : Plan F}

theorem linear (a : Plan.TwinAt p w y t) : TwinM p.linear w.linear y.linear (p.dlin t) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Twin.zero
  · exact Twin.zero
  · exact Twin.zero
  · exact Twin.zero
  · exact (a.Z.mul a.U.tr).neg.sub a.B₀.tr
  · exact Twin.zero
  · exact Twin.zero
  · exact Twin.zero
  · exact ((a.S.mul a.Z).sub_one.mul a.U.tr).add (a.S.mul a.B₀.tr)
  · exact (a.O.mul a.U).neg
  · exact (a.O.mul a.B₀).neg
  · exact (a.O.mul a.C).neg
  · exact Twin.zero
  · exact ((a.O.tr.mul ((a.Z.mul a.A).add a.N.tr)).one_sub.add a.P.tr).pre_k
  · exact (a.Q.tr.sub (a.O.tr.mul (a.H.sub (a.Z.mul a.N)))).pre_k
  exact (a.O.tr.mul ((a.Z.sub (a.Z.mul a.P)).sub a.Q)).pre_k


end Plan.TwinAt

end SP03.Series.JetFrame
end
