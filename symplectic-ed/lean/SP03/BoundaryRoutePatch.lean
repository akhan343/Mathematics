module
public import SP03.BoundaryRouteQuadratic

/-! Completeness of the finite-coordinate chart for the perturbed section. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge

variable {d : Idx 4 → ℂ} {V W : ComplexMat 4}
variable {b : Bool} {e t x y z u : ℂ}

open Complex

theorem scaled (d : Idx 4 → ℂ) (b : Bool) (e t r x y z : ℂ) :
    AlgBridge.turn b (family d e t (r*x) (r*y) (r*z)) =
    r • AlgBridge.turn b (family d e t x y z) := by
  have w : blade t (r*x) (r*y) (r*z) = r • blade t x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade,six] <;> ring
  rw [← AlgBridge.turn_scale]
  simp only [family,w,pull,AlgBridge.lift,Matrix.mul_smul,Matrix.smul_mul]

theorem affine (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (n : e*e= -1) (k : t^2=1) (q : x^2+y^2+z^2=0)
    (r : x≠0 ∨ y≠0 ∨ z≠0)
    (m : form d V b e t x y z=0) :
    ∃ (c u : ℂ), c≠0 ∧ AlgBridge.turn b (family d e t x y z)=c • projective d b e t u := by
  let v := x-I*y
  have w : v*(x+I*y)= -(z^2) := by
    unfold v
    linear_combination q - y^2 * I_sq
  have l : v≠0 := by
    intro g
    have zx : z=0 := by simpa [g] using w.symm
    have h' : x=I*y := sub_eq_zero.mp g
    have e' : I*y≠0 := by
      by_contra e'
      have p := (mul_eq_zero.mp e').resolve_left I_ne_zero
      simp [p,h',zx] at r
    have f := scaled d b e t (-x) (-1) I 0
    have y' : -x*I=y := by
      rw [h',neg_mul,mul_comm _ I,← mul_assoc,I_mul_I]; ring
    rw [neg_mul_neg,mul_one,mul_zero,y'] at f
    rw [zx] at m
    rw [form,f,pairing,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul] at m
    exact (mul_ne_zero (neg_ne_zero.mpr (show x ≠ 0 by rw [h']; exact e')) (top_ne h n k b)) m
  let u := z/v
  have s : v*u=z := mul_div_cancel₀ _ l
  have j : x+I*y= -(v*u^2) := by
    apply mul_left_cancel₀ l
    rw [w,← s]
    ring
  have x' : x = (v/2)*(1-u^2) := by
    unfold v at j ⊢
    linear_combination j/2
  have y' : y = (v/2)*(I*(1+u^2)) := by
    have a : I*y = -(v/2)*(1+u^2) := by
      unfold v at j ⊢
      linear_combination j/2
    linear_combination -I*a + y*I_sq
  have z' : z = (v/2)*(2*u) := by linear_combination -s
  refine ⟨v/2,u,div_ne_zero l two_ne_zero,?_⟩
  conv => lhs; rw [x',y',z',scaled]
  rfl

end SP03.Series.BoundaryRoute
end
