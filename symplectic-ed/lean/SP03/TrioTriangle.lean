module
public import SP03.TrioFlip

/-! A closed triangle of traceless symmetric matrices controls the remaining signs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


variable {V W : Fin 3 → Slice.Four.V ℂ}
def xx (P : Frame 3 ℂ) (i : Fin 3) := P (.inl i) 0
def yy (P : Frame 3 ℂ) (i : Fin 3) := P (.inl i) 1
def line (d : Idx 3 → ℂ) (u s t : ℂ) (i : Fin 3) := 1-slope3 d u s t i^2
def hor (P : Frame 3 ℂ) (L : Triple ℂ) (i : Fin 3) := L i*(xx P i^2-yy P i^2)
def ver (P : Frame 3 ℂ) (L : Triple ℂ) (i : Fin 3) := L i*(xx P i*yy P i)

theorem Model.partner (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) (i : Fin 3) :
    P (.inr i) 0= -(slope3 d u s t i * yy P i) ∧
    P (.inr i) 1=slope3 d u s t i * xx P i :=
  ⟨neg_eq_iff_eq_neg.mp (h.tilt g h.rows.2 i),h.tilt g h.rows.1 i⟩

theorem Model.triangle (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) :
    ∑ i, hor P (line d u s t) i=0 ∧ ∑ i,ver P (line d u s t) i=0 := by
  have f (a b : Fin 2) := congrArg (fun M => M a b) h.norm
  have i := f 0 0
  have j := f 1 1
  have w := f 0 1
  simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_sum_type,Matrix.one_apply,
    ite_true,Fin.zero_ne_one,ite_false] at i j w
  constructor
  · rw [← sub_eq_zero.mpr (i.trans j.symm),← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(h.partner g r).1,(h.partner g r).2]
    unfold hor line xx yy
    ring
  · rw [← w,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(h.partner g r).1,(h.partner g r).2]
    unfold ver line xx yy
    ring

variable {l₃ : Triple ℂ}
theorem square (P : Frame 3 ℂ) (l : Triple ℂ) (i : Fin 3) :
    hor P l i ^ 2 + 4*ver P l i ^ 2 = (l i * mass P i)^2 := by
  unfold hor ver mass xx yy
  ring

theorem hinge {a b c e f : ℂ} (q : a≠0) (p : b^2+4*c^2=e^2+4*f^2)
    (r : (a+b)^2+4*c^2=(a+e)^2+4*f^2) : b=e := by
  apply mul_left_cancel₀ q
  linear_combination (r-p)/2

theorem horizontal (m : mass P=mass E) (a : Aligned P) (b : Aligned E)
    (f : ∑ i,hor P l₃ i=0 ∧ ∑ i,ver P l₃ i=0)
    (k : ∑ i,hor E l₃ i=0 ∧ ∑ i,ver E l₃ i=0)
    (n : l₃ 0≠0) (p : mass P 0≠0) : hor P l₃=hor E l₃ := by
  have x : hor P l₃ 0=hor E l₃ 0 := by
    simp [hor,xx,yy,a.2,b.2,a.1,b.1,m]
  have y : ver P l₃ 0=0 := by simp [ver,yy,a.2]
  have z : ver E l₃ 0=0 := by simp [ver,yy,b.2]
  have e : hor E l₃ 0≠0 := by
    have u := square P l₃ 0
    intro h
    rw [x,h,y] at u
    exact pow_ne_zero 2 (mul_ne_zero n p) (by rw [← u];ring)
  have r (i) : hor P l₃ i^2+4*ver P l₃ i^2=hor E l₃ i^2+4*ver E l₃ i^2 := by
    rw [square,square,m]
  simp [Fin.sum_univ_succ,x,y,z] at f k
  have a₁ : hor P l₃ 2= -(hor E l₃ 0+hor P l₃ 1) := by linear_combination f.1
  have a₂ : ver P l₃ 2= -ver P l₃ 1 := by linear_combination f.2
  have b₁ : hor E l₃ 2= -(hor E l₃ 0+hor E l₃ 1) := by linear_combination k.1
  have b₂ : ver E l₃ 2= -ver E l₃ 1 := by linear_combination k.2
  have v := r 2
  rw [a₁,a₂,b₁,b₂,neg_sq,neg_sq,neg_sq,neg_sq] at v
  have t := hinge e (r 1) v
  funext i
  fin_cases i
  exacts [x,t,a₁.trans (by rw [t];exact b₁.symm)]

end Trio

end SP03.Series.Gauge.Plane
end

