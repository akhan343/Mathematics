module
public import SP03.RayPencil

/-! A transversal slice of the ED correspondence by a generic value, with a prescribed quadratic shift. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {s : F} {h : ℂ} {P : ℂ[X][Y]}

theorem trans_of_nonconstant (w : ∀ c : ℂ, s ≠ HahnSeries.C c) : Transcendental ℂ s := by
  intro t
  have e := IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible t.isIntegral)
  let p := minpoly ℂ s
  have k : aeval s p=0 := minpoly.aeval _ _
  have g : p.leadingCoeff=1 := minpoly.monic t.isIntegral
  change p.degree=1 at e
  rw [eq_X_add_C_of_degree_eq_one e,g,C_1,one_mul,aeval_add,aeval_X,aeval_C,
    add_eq_zero_iff_eq_neg] at k
  apply w (-p.coeff 0)
  rw [map_neg]
  exact k

theorem root_trans (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (k : (levelPoly P h).IsRoot s) : Transcendental ℂ s := by
  apply trans_of_nonconstant
  rintro c rfl
  exact level_ne_constant a b h c k

theorem pair_trans {Z : Mat m F} (c : critical (s • datum D) Z)
    (e : value (s • datum D) Z=parameter + HahnSeries.C h*s^2) : Transcendental ℂ s := by
  apply trans_of_nonconstant
  rintro z rfl
  have g : md (differentiate 1 0) ((HahnSeries.C z:F) • datum D)=0 := by
    ext i j : 1
    change differentiate 1 0 ((HahnSeries.C z:F)*HahnSeries.C (D i j))=0
    rw [← map_mul,diff_C,zero_apply,map_zero]
  have y := series_envelope c (differentiate 1 0)
  rw [g,pairing,Matrix.mul_zero,trace_zero,mul_zero,e,map_add,← map_pow,← map_mul,
    diff_C,zero_apply,map_zero,add_zero,diff_parameter,map_one,one_mul] at y
  exact nonzero y

theorem solve_level (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (t : Transcendental ℂ s) :
    (levelPoly P h).IsRoot s ↔
      ∃! Z, critical (s • datum D) Z ∧ value (s • datum D) Z=parameter+HahnSeries.C h*s^2 := by
  obtain ⟨φ,w⟩ := specialize_line a t
  obtain ⟨f⟩ := complex_model
  let V := s • datum D
  let e : F →ₐ[ℚ] ℂ := { f.toRingHom with commutes' := by intro r; simp }
  have u : AlgebraicIndependent ℚ (flat (f.mapMatrix V)) :=
    (independent_line a t).map (f:=e) f.injective.injOn
  have y : ∀ i, (f.toRingHom.comp φ) (dataVar m i)=flat (f.mapMatrix V) i :=
    fun i => congrArg f (w i)
  let x := parameter+HahnSeries.C h*s^2
  have p := (independent_values u _ y).2 (f.toRingHom x)
  rw [Polynomial.IsRoot.def,← Polynomial.map_map,eval_map_apply,map_eq_zero_iff f.toRingHom f.injective] at p
  rw [Polynomial.IsRoot.def,level_at,b t w]
  refine p.trans ?_
  have eq (Z : Mat m F) : (critical (f.mapMatrix V) (f.mapMatrix Z) ∧
      value (f.mapMatrix V) (f.mapMatrix Z)=f x) ↔ (critical V Z ∧ value V Z=x) := by
    have v : f (value V Z)=value (f.mapMatrix V) (f.mapMatrix Z) :=
      value_change f.toRingHom V Z
    rw [← transport f,← v,f.injective.eq_iff]
  constructor
  · rintro ⟨W,k,j⟩
    obtain ⟨Z,rfl⟩ := f.mapMatrix.surjective W
    exact ⟨Z,(eq Z).mp k,fun A i => f.mapMatrix.injective (j _ ((eq A).mpr i))⟩
  rintro ⟨Z,k,j⟩
  refine ⟨f.mapMatrix Z,(eq Z).mpr k,fun W i => ?_⟩
  obtain ⟨A,rfl⟩ := f.mapMatrix.surjective W
  exact congrArg _ (j _ ((eq A).mp i))

end SP03.Series.Ray
end
