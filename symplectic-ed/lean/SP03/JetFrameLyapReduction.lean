module
public import SP03.JetFrameLyapBasic
public import SP03.JetFrameJoin

/-! Specialization of all eleven solved blocks of the moving frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 2500000

theorem OverCoeff.zero : OverCoeff 0 0 := ⟨fun _ _ => rfl,rfl⟩

theorem OverCoeff.one : OverCoeff 1 1 := by
  refine ⟨fun r l => ?_,by simp⟩
  simp [HahnSeries.coeff_one,l.ne]

theorem OverCoeff.neg {a : ℂ} {x : F} (h : OverCoeff a x) : OverCoeff (-a) (-x) :=
  by simpa only [zero_sub] using OverCoeff.zero.sub h

namespace Over₂
variable {A₀ B₀ : Block ℂ} {A B : Block F}

theorem zero : Over₂ 0 0 := fun _ _ => OverCoeff.zero

theorem one : Over₂ 1 1 := by
  intro i j
  by_cases h : i=j
  · simp only [Matrix.one_apply,h,↓reduceIte]
    exact OverCoeff.one
  simp only [Matrix.one_apply,h,↓reduceIte]
  exact OverCoeff.zero

theorem neg (a : Over₂ A₀ A) : Over₂ (-A₀) (-A) := fun i j => (a i j).neg

theorem add (a : Over₂ A₀ A) (b : Over₂ B₀ B) : Over₂ (A₀+B₀) (A+B) :=
  fun i j => (a i j).add (b i j)

theorem sub (a : Over₂ A₀ A) (b : Over₂ B₀ B) : Over₂ (A₀-B₀) (A-B) :=
  fun i j => (a i j).sub (b i j)

theorem mul (a : Over₂ A₀ A) (b : Over₂ B₀ B) : Over₂ (A₀*B₀) (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  exact ((a i 0).mul (b 0 j)).add ((a i 1).mul (b 1 j))

theorem scale {x : ℂ} {y : F} (a : Over₂ A₀ A) (v : OverCoeff x y) : Over₂ (x • A₀) (y • A) :=
  fun i j => v.mul (a i j)

theorem half (a : Over₂ A₀ A) : Over₂ (JetFrame.halfNeg A₀) (JetFrame.halfNeg A) := by
  have two : OverCoeff 2 2 := by simpa only [one_add_one_eq_two] using OverCoeff.one.add OverCoeff.one
  exact a.neg.scale (two.inv (by norm_num))

theorem k : Over₂ JetFrame.k JetFrame.k := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact OverCoeff.zero
  · exact OverCoeff.one.neg
  · exact OverCoeff.one
  exact OverCoeff.zero

end Over₂
end SP03.Series.Jet

namespace SP03.Series.JetFrame
open Matrix Jet
set_option maxHeartbeats 2800000

def OverM (D₀ : M ℂ) (D : M F) := ∀ i j, Over₂ (D₀ i j) (D i j)

structure Plan.Over (p : Plan ℂ) (w : Plan F) : Prop where
  U : Over₂ p.U w.U
  B₀ : Over₂ p.B₀ w.B₀
  C : Over₂ p.C w.C
  A : Over₂ p.A w.A
  N : Over₂ p.N w.N
  P : Over₂ p.P w.P
  H : Over₂ p.H w.H
  Q : Over₂ p.Q w.Q
  O : Over₂ p.O w.O
  S : Over₂ p.S w.S
  Z : Over₂ p.Z w.Z

variable {D₀ : M ℂ} {D : M F}

theorem over_join : OverM D₀ D ↔ Series.over (join D₀) (join D) := by
  constructor
  · intro h
    exact ⟨fun i j => (h (place i) (place j) (lane i) (lane j)).1,
      Matrix.ext fun i j => (h (place i) (place j) (lane i) (lane j)).2⟩
  rintro ⟨h,t⟩ i j a b
  have z (x y : Idx 4) : OverCoeff (join D₀ x y) (join D x y) :=
    ⟨h x y,congrArg (fun A => A x y) t⟩
  fin_cases a <;> fin_cases b
  · exact z (.inl i) (.inl j)
  · exact z (.inl i) (.inr j)
  · exact z (.inr i) (.inl j)
  exact z (.inr i) (.inr j)

theorem over_solve {S₀ Z₀ : B ℂ} {S Z : B F}
    (h : OverM D₀ D) (s : Over₂ S₀ S) (z : Over₂ Z₀ Z) :
    Plan.Over (solve D₀ S₀ Z₀) (solve D S Z) := by
  have a := (h 2 1).add (s.mul (h 1 1))
  have n := ((h 1 1).sub (z.mul a)).tr
  have v := (((h 2 3).add Over₂.one).sub (s.mul z)).add (s.mul ((h 1 3).sub z))
  exact ⟨(Over₂.k.mul (h 0 1)).neg,(Over₂.k.mul (h 0 2)).neg,(Over₂.k.mul (h 0 3)).neg,
    a,n,v,(h 1 2).add (z.mul n),((h 1 3).sub z).sub (z.mul v),
    (((h 2 2).add n).add (s.mul (h 1 2))).half,s,z⟩

theorem over_canonical (h : OverM D₀ D) (hd : (D₀ 1 1).det ≠ 0) (ht : (D₀ 1 1).trace ≠ 0) :
    Plan.Over (canonical D₀) (canonical D) :=
  over_solve h ((h 1 1).left (h 2 1) hd ht) ((h 1 1).right (h 1 2) hd ht)

theorem canonical_lift (h : OverM D₀ D) (s : Shape D)
    (hd : (D₀ 1 1).det ≠ 0) (ht : (D₀ 1 1).trace ≠ 0) :
    (canonical D).Valid ∧ (canonical D).finite=D ∧ Plan.Over (canonical D₀) (canonical D) :=
  ⟨canonical_valid ((h 1 1).det.ne hd) ((h 1 1).trace.ne ht),
    canonical_finite s,over_canonical h hd ht⟩

end SP03.Series.JetFrame
end
