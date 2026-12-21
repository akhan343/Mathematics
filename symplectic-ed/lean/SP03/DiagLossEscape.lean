module
public import SP03.DiagLossSaturation

/-! Separating the finite and infinite parts of a deformed ED fibre. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open MvPolynomial

abbrev Solutions (U : Mat m F) := {Z // critical U Z}
abbrev Bdd (U : Mat m F) := {Z : Solutions U // low 0 Z.val}
abbrev Esc (U : Mat m F) := {Z : Solutions U // ¬low 0 Z.val}

theorem single_escape (h : ¬low 0 Z) : ∃ R : Pol m integral,
    MvPolynomial.map reduction R = 1 ∧ eval (PrimeFiber.entries Z) (embedPoly m R)=0 := by
  obtain ⟨i,j,b⟩ : ∃ i j, Z i j ∉ integral := by
    by_contra! no
    exact h (fun i j => nonneg (no i j))
  have nz : Z i j ≠ 0 := fun e => b (e.symm ▸ integral.zero_mem)
  let c : integral := ⟨(Z i j)⁻¹, (ordered _).resolve_left b⟩
  have z : reduction c = 0 := by
    by_contra ne
    have q : ((Z i j)⁻¹)⁻¹ ∈ integral := test c ne
    exact b (by simpa using q)
  refine ⟨1-C c * X (i,j),by simp [z],?_⟩
  simp only [embedPoly,map_sub,map_one,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,
    eval_C,eval_X]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ nz).symm

theorem escape_product (U : Mat m F) [Finite (Solutions U)] :
    ∃ R : Pol m integral, MvPolynomial.map reduction R = 1 ∧
      ∀ Z : Esc U, eval (PrimeFiber.entries Z.val.val) (embedPoly m R)=0 := by
  classical
  let := Fintype.ofFinite (Esc U)
  choose p r s using fun Z : Esc U => single_escape Z.property
  refine ⟨∏ Z, p Z, by simp [r], fun Z => ?_⟩
  rw [map_prod,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ Z) (s Z)

theorem bounded_membership (f : Finite {Y // critical D Y}) (h : over D U)
    [Finite (Solutions U)] (reg : Regular U) (Q : Pol m integral)
    (w : ∀ Z : Bdd U, eval (PrimeFiber.entries Z.val.val) (embedPoly m Q)=0) :
    MvPolynomial.map reduction Q ∈ PrimeFiber.ideal D := by
  obtain ⟨A,u,l⟩ := integral_represent h.1
  obtain ⟨R,r,s⟩ := escape_product U
  have a : integral.subtype.mapMatrix A = U := u
  suffices MvPolynomial.map reduction (Q*R) ∈ PrimeFiber.ideal D by
    simpa only [map_mul,r,mul_one] using this
  apply contract f (A:=A) (l.trans h.2)
  rw [a]
  let := algebraically_closed
  apply (PrimeFiber.regular_membership reg _).mpr
  intro Y e
  have c : critical U Y := by
    obtain ⟨g⟩ := complex_model
    rw [Series.transport g U Y,complex_equations]
    exact (eqs_map g.toRingHom U Y).symm.trans (by rw [e,map_zero])
  rw [map_mul,map_mul]
  by_cases b : low 0 Y
  · exact mul_eq_zero.mpr (.inl (w ⟨⟨Y,c⟩,b⟩))
  exact mul_eq_zero.mpr (.inr (s ⟨⟨Y,c⟩,b⟩))

end SP03.Series.DiagonalLoss
end
