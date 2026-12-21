module
public import SP03.PlaneFinite

/-! A cofactor identity for normalized frames with distinct eigenvalues. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


def defect (p : V ℂ) := p 2^2-p 0*p 1*p 3^2
def gradient (a b : ℂ) (p : V ℂ) : V ℂ :=
  ![p 1*(1-p 3^2)-b^2,p 0*(1-p 3^2)-a^2,p 2*(1-p 3^2)+a*b*p 3,
    a*b*p 2+p 3*(p 0*p 1-p 2^2)]

theorem proportional_three {C D E : ℂ}
    (h : C*x=E*y) (g : D*y=E*x) (n : x≠0 ∨ y≠0)
    (l : C=0 → D=0 → E=0 → False) :
    ∃ c : ℂ, x^2=c*D ∧ y^2=c*C ∧ x*y=c*E := by
  by_cases e : E=0
  · rw [e,zero_mul] at h g
    rcases n with k|k
    · have z := (mul_eq_zero.mp h).resolve_right k
      have m : D≠0 := fun t => l z t e
      have j := (mul_eq_zero.mp g).resolve_left m
      exact ⟨x^2/D,by simp [m],by simp [j,z],by simp [e,j]⟩
    · have z := (mul_eq_zero.mp g).resolve_right k
      have m : C≠0 := fun t => l t z e
      have j := (mul_eq_zero.mp h).resolve_left m
      exact ⟨y^2/C,by simp [j,z],by simp [m],by simp [e,j]⟩
  refine ⟨x*y/E,?_,?_,by field_simp⟩
  · field_simp
    linear_combination -x*g
  · field_simp
    linear_combination -y*h

theorem nondegenerate (i : a≠0) (k : s^2-u*v*t^2≠0)
    (c : u*(1-t^2)-a^2=0) (d : v*(1-t^2)-b^2=0) (e : s*(1-t^2)+a*b*t=0) :
    False := by
  have w : 1-t^2≠0 := by intro j; simp [j,i] at c
  apply mul_ne_zero k (pow_ne_zero 2 w)
  linear_combination (s*(1-t^2)-a*b*t)*e-v*t^2*(1-t^2)*c-a^2*t^2*d

theorem cell_gradient (h : Slice.Four.Cell a b p q) (i : a≠0) (j : b≠0)
    (k : defect p≠0) : ∃ c : ℂ, row q=c • gradient a b p := by
  by_cases z : q=0
  · exact ⟨0,by rw [z,Slice.Four.row_zero,zero_smul]⟩
  have f : Slice.Four.F a b p=0 := by
    by_contra l
    exact z (h.zero (isUnit_iff_ne_zero.mpr l))
  obtain ⟨h,g,u,v⟩ := h
  have n : q 0≠0 ∨ q 1≠0 := by
    by_contra! r
    have c : a*q 2=0 := by rw [← h,r.1,r.2]; ring
    have e : b*q 3=0 := by rw [← g,r.1,r.2]; ring
    apply z
    funext l
    fin_cases l
    exacts [r.1,r.2,(mul_eq_zero.mp c).resolve_left i,(mul_eq_zero.mp e).resolve_left j]
  obtain ⟨c,m,l,e⟩ := proportional_three (x:=q 0) (y:=q 1)
    (l:=nondegenerate (b:=b) (s:=p 2) (t:=p 3) (u:=p 0) (v:=p 1) i k)
    (by linear_combination (1-p 3^2)*h+a*u+a*p 3*v)
    (by linear_combination (1-p 3^2)*g+b*v+b*p 3*u) n
  refine ⟨c,?_⟩
  funext r
  fin_cases r
  · exact m
  · exact l
  · exact e
  · change q 2*q 3=c*(a*b*p 2+p 3*(p 0*p 1-p 2^2))
    apply mul_left_cancel₀ (mul_ne_zero i j)
    unfold Slice.Four.F at f
    linear_combination -b*q 3*h-(p 0*q 0-p 2*q 1)*g+(p 0*p 1+p 2^2)*e-
      p 0*p 2*m-p 1*p 2*l-c*p 2*f

end Trio

end SP03.Series.Gauge.Plane
end

