module
public import SP03.AlgBridgeAtlas

/-! An explicit one-parameter family on each conic and its transpose.
The resulting directions are pairwise distinct even after rescaling. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole

variable {d : Idx 4 → ℂ} {e t f s u v c : ℂ}

def chart (d : Idx 4 → ℂ) (e t u : ℂ) :=
  family d e t (1-u^2) (Complex.I*(1+u^2)) (2*u)

def projective (d : Idx 4 → ℂ) (b : Bool) (e t u : ℂ) :=
  if b then (chart d e t u)ᵀ else chart d e t u

private theorem basis_nonzero (u : ℂ) :
    1-u^2≠0 ∨ Complex.I*(1+u^2)≠0 ∨ 2*u≠0 := by
  by_contra! h
  have w : u=0 := (mul_eq_zero.mp h.2.2).resolve_left two_ne_zero
  simpa [w] using h.1

theorem chart_direction (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (u : ℂ) : Direction d (chart d e t u) ∧ std 4 ℂ * chart d e t u=e • chart d e t u := by
  apply (conic_direction_iff a n).mpr
  refine ⟨t,_,_,_,q,?_,basis_nonzero u,rfl⟩
  rw [mul_pow,Complex.I_sq]
  ring

theorem projective_direction (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (b : Bool) (u : ℂ) :
    Direction d (projective d b e t u) ∧ (projective d b e t u).rank=2 := by
  obtain ⟨h,k⟩ := chart_direction a n q u
  have r := rank_four a n k h
  cases b
  · exact ⟨h,r⟩
  exact ⟨h.flip,(rank_transpose _).trans r⟩

theorem chart_eq (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (p : f*f= -1) (r : s^2=1) (h : chart d e t u=c • chart d f s v) :
    e=f ∧ t=s ∧ u=v ∧ c=1 := by
  obtain ⟨w,k⟩ := chart_direction a n q u
  have l := (chart_direction a p r v).2
  have eq : e=f := smul_left_injective ℂ w.nz (by
    change e • chart d e t u=f • chart d e t u
    rw [← k,h,Matrix.mul_smul,l,smul_comm])
  subst f
  have g := congrArg (fun A => normalize d (core d A)) h
  change normalize d (core d (chart d e t u))=normalize d (core d (c • chart d e s v)) at g
  have lin (A : ComplexMat 4) : normalize d (core d (c • A))=c • normalize d (core d A) := by
    rw [normalize,normalize,core,core,show corner (c • A)=c • corner A from rfl,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [lin,chart,chart,recover a n,recover a n] at g
  have x : 1-u^2=c*(1-v^2) := congrArg (fun A => A 0 1) g
  have y : Complex.I*(1+u^2)=c*(Complex.I*(1+v^2)) := congrArg (fun A => A 0 2) g
  have z : 2*u=c*(2*v) := congrArg (fun A => A 0 3) g
  rw [mul_left_comm] at y
  have j := mul_left_cancel₀ Complex.I_ne_zero y
  have i : c=1 := by linear_combination -(x+j)/2
  subst c
  rw [one_smul] at g
  exact ⟨rfl,(blade_inj (basis_nonzero u) g).1,by simpa using z,rfl⟩

theorem chart_transpose_ne (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (p : f*f= -1) (r : s^2=1) : (chart d e t u)ᵀ≠c • chart d f s v := by
  obtain ⟨w,k⟩ := chart_direction a n q u
  have l := (chart_direction a p r v).2
  intro h
  apply independent_of_transpose a n k w p
  rw [h,Matrix.mul_smul,l,smul_comm]

theorem projective_injective (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (q : t^2=1)
    (p : f*f= -1) (r : s^2=1) {b b' : Bool}
    (h : projective d b e t u=c • projective d b' f s v) :
    b=b' ∧ e=f ∧ t=s ∧ u=v ∧ c=1 := by
  cases b <;> cases b' <;> simp only [projective,Bool.false_eq_true,ite_false,ite_true] at h
  · exact ⟨rfl,chart_eq a n q p r h⟩
  · have x := congrArg Matrix.transpose h
    rw [transpose_smul,transpose_transpose] at x
    exact (chart_transpose_ne a n q p r x).elim
  · exact (chart_transpose_ne a n q p r h).elim
  have x := congrArg Matrix.transpose h
  rw [transpose_smul,transpose_transpose,transpose_transpose] at x
  exact ⟨rfl,chart_eq a n q p r x⟩

end SP03.Series.AlgBridge
end

