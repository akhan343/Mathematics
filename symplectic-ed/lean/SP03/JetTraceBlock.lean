module
public import SP03.JetTraceScalar

/-! Quadratic Taylor arithmetic for two by two blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

open Jet
def TriB (X : B F) (A B₁ C : B ℂ) := ∀ i j, Tri (X i j) (A i j) (B₁ i j) (C i j)

namespace TriB
variable {X Y : B F} {A B₁ C D E H : B ℂ} {x : F} {a b c : ℂ}

theorem diff (h : TriB X A B₁ C) : Diff A X B₁ :=
  ⟨fun i j => (h i j).over,Matrix.ext fun i j => (h i j).fixed,Matrix.ext fun i j => (h i j).one⟩
theorem two (h : TriB X A B₁ C) : readTwo X=C := Matrix.ext fun i j => (h i j).two
theorem const (A : B ℂ) : TriB (putB A) A 0 0 := fun _ _ => Tri.const _
theorem blade : TriB k k 0 0 := by simpa only [put_k] using const k
theorem add (h : TriB X A B₁ C) (l : TriB Y D E H) : TriB (X+Y) (A+D) (B₁+E) (C+H) :=
  fun i j => (h i j).add (l i j)
theorem sub (h : TriB X A B₁ C) (l : TriB Y D E H) : TriB (X-Y) (A-D) (B₁-E) (C-H) :=
  fun i j => (h i j).sub (l i j)
theorem neg (h : TriB X A B₁ C) : TriB (-X) (-A) (-B₁) (-C) := fun i j => (h i j).neg
theorem tr (h : TriB X A B₁ C) : TriB Xᵀ Aᵀ B₁ᵀ Cᵀ := fun i j => h j i
theorem scale (h : TriB X A B₁ C) (l : Tri x a b c) :
    TriB (x • X) (a • A) (b • A + a • B₁) (c • A + b • B₁ + a • C) :=
  fun i j => l.mul (h i j)
theorem step (h : TriB X A B₁ C) : TriB (parameter • X) 0 A B₁ := by
  simpa only [one_smul,zero_smul,zero_add,add_zero] using h.scale Tri.param

theorem mul (h : TriB X A B₁ C) (l : TriB Y D E H) :
    TriB (X*Y) (A*D) (B₁*D+A*E) (C*D+B₁*E+A*H) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  convert ((h i 0).mul (l 0 j)).add ((h i 1).mul (l 1 j)) using 1 <;> ring

theorem trace (h : TriB X A B₁ C) : Tri X.trace A.trace B₁.trace C.trace := by
  simp only [trace_fin_two]
  exact (h 0 0).add (h 1 1)

theorem gap (h : TriB X A B₁ C) : Tri (tGap X) (tGap A) (tGap B₁) (tGap C) :=
  (h 0 1).sub (h 1 0)

theorem adj (h : TriB X A B₁ C) :
    TriB X.adjugate A.adjugate B₁.adjugate C.adjugate := by
  simp only [adjugate_fin_two]
  intro i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  exact h 0 0

theorem inv (h : TriB X A B₁ C) (d : A.det≠0) :
    ∃ U V, TriB X⁻¹ A⁻¹ U V := by
  obtain ⟨s,t,w⟩ : ∃ s t, Tri X.det A.det s t := by
    simp only [det_fin_two]
    exact ⟨_,_,((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))⟩
  have e := (Tri.const 1).div w d
  simp only [map_one,one_div] at e
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact ⟨_,_,h.adj.scale e⟩

theorem unique (h : TriB X A B₁ C) (l : TriB X D E H) : A=D ∧ B₁=E ∧ C=H :=
  ⟨Matrix.ext fun i j => (h i j).over.2.symm.trans (l i j).over.2,
   h.diff.slope.symm.trans l.diff.slope,h.two.symm.trans l.two⟩

end TriB

#print axioms TriB.inv

end SP03.Series.JetFrame
end
