module
public import SP03.BoundaryRouteSlope

/-! The two perturbation roots on each projective conic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge

variable {d : Idx 4 → ℂ} {V W : ComplexMat 4}
variable {b : Bool} {e t x y z u : ℂ}

open Complex
def radical (a g r : ℂ) := (IsAlgClosed.exists_pow_nat_eq (g^2-a*r) (n:=2) (by decide)).choose

def root (a g r : ℂ) (s : Bool) := (signBit s * radical a g r -g)/a

theorem radical_sq (a g r : ℂ) : radical a g r ^ 2=g^2-a*r :=
  (IsAlgClosed.exists_pow_nat_eq (g^2-a*r) (n:=2) (by decide)).choose_spec

theorem root_inj {a g r : ℂ} (k : a≠0) (n : g^2-a*r≠0) :
    Function.Injective (root a g r) := by
  have z : radical a g r≠0 := fun h => n (by rw [← radical_sq,h]; simp)
  intro i j h
  exact signBit_inj (mul_right_cancel₀ z (sub_left_inj.mp ((div_left_inj₀ k).mp h)))

theorem root_iff {a g r : ℂ} (k : a≠0) (u : ℂ) :
    u^2 * a + (2*u)*g+r=0 ↔ ∃ i, root a g r i=u := by
  have l : u^2*a+(2*u)*g+r=0 ↔ (u*a+g)^2=radical a g r^2 := by
    rw [radical_sq]
    constructor
    · intro w; linear_combination a*w
    intro w
    apply mul_left_cancel₀ k
    linear_combination w
  rw [l,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h|h)
    · exact ⟨true,(div_eq_iff k).mpr (by simp [signBit]; linear_combination -h)⟩
    exact ⟨false,(div_eq_iff k).mpr (by simp [signBit]; linear_combination -h)⟩
  rintro ⟨i,rfl⟩
  cases i <;> simp [root,signBit,div_mul_cancel₀ _ k]

theorem chart_form (d : Idx 4 → ℂ) (V : ComplexMat 4) (b : Bool) (e t u : ℂ) :
    pairing (projective d b e t u) V =
       u^2*topCoeff d V b e t + (2*u)*middle d V b e t + bottom d V b e t := by
  have w : blade t (1-u^2) (I*(1+u^2)) (2*u) =
      u^2 • blade t (-1) I 0 + (2*u) • blade t 0 0 1 + blade t 1 I 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade,six] <;> ring
  cases b <;> simp only [projective,chart,topCoeff,bottom,middle,form,AlgBridge.turn,
    Bool.false_eq_true,ite_false,ite_true,family,w,AlgBridge.lift,pull,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,pairing,transpose_add,transpose_smul,trace_add,trace_smul,
    smul_eq_mul]

def solution (d : Idx 4 → ℂ) (V : ComplexMat 4) (b : Bool) (e t : ℂ) :=
  root (topCoeff d V b e t) (middle d V b e t) (bottom d V b e t)

theorem solution_inj (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (n : e*e= -1) (k : t^2=1) (b : Bool) :
    Function.Injective (solution d V b e t) :=
  root_inj (top_ne h n k b) (discr_ne h n k b)

theorem projective_iff (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (n : e*e= -1) (k : t^2=1) (b : Bool) (u : ℂ) :
    pairing (projective d b e t u) V=0 ↔ ∃ i, solution d V b e t i=u := by
  rw [chart_form]
  exact root_iff (top_ne h n k b) _

end SP03.Series.BoundaryRoute
end
