module
public import SP03.TrioDouble

/-! Nonzero denominators and the common slope of both oriented cells. -/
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

def denom (d : Idx 3 → ℂ) (u t : ℂ) (i : Fin 3) :=
  u*(1-t^2)-bot d i^2
def slope3 (d : Idx 3 → ℂ) (u s t : ℂ) (i : Fin 3) :=
  (s*(1-t^2)+top d i*bot d i*t)/denom d u t i

theorem Model.clear (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) :
    defect (pointU u s t)≠0 ∧ ∀ i, denom d u t i≠0 := by
  obtain ⟨_,_,v,w⟩ := Equal.good (free_top g) h.lines
  constructor
  · have n : Equal.disc u (s*t) ((u^2-s^2)*(1-t^2))=defect (pointU u s t)^2 := by
      simp [pointU,Equal.disc,defect]; ring
    rw [n] at v
    exact fun e => v (by rw [e];ring)
  intro i e
  unfold denom at e
  have a := h.lines i
  have b : (s*(1-t^2)+top d i*bot d i*t)^2=0 := by
    linear_combination (1-t^2)*a + (u*(1-t^2)-top d i^2)*e
  have y := sq_eq_zero_iff.mp b
  have k : 1-t^2≠0 := by
    intro m
    have l : bot d i≠0 := (distinct_data g).1 _
    simp [m,l] at e
  apply mul_ne_zero k (w i)
  linear_combination bot d i*t*y+top d i*e

theorem Model.tilt (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t)
    (b : eqs d u s t V) (i : Fin 3) : V i 1=slope3 d u s t i * V i 0 := by
  obtain ⟨a,c,f,j⟩ := b i
  simp [pointU] at a c f j
  unfold slope3
  rw [div_mul_eq_mul_div,eq_div_iff ((h.clear g).2 i)]
  unfold denom
  linear_combination (1-t^2)*c+bot d i*j+bot d i*t*f

theorem Model.slope_ne (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t) (i : Fin 3) :
    1-slope3 d u s t i^2≠0 := by
  have j : (u*(1-t^2)-top d i^2)*denom d u t i=(s*(1-t^2)+top d i*bot d i*t)^2 := by
    unfold denom
    linear_combination -(1-t^2)*h.lines i
  have z : top d i^2≠bot d i^2 := by
    simp only [pow_two]
    exact fun e => Pole.other_ne (.inl i) ((distinct_data g).2.1 e)
  intro k
  unfold slope3 at k
  rw [div_pow,sub_eq_zero,eq_div_iff (pow_ne_zero 2 ((h.clear g).2 i)),one_mul,← j,
    sq] at k
  have v := mul_right_cancel₀ ((h.clear g).2 i) k
  apply z
  unfold denom at v
  linear_combination v

end Trio

end SP03.Series.Gauge.Plane
end

