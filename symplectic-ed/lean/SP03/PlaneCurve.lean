module
public import SP03.PlaneCancel

/-! Simultaneous evaluation along a polynomial path in the complex and Hahn fields. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

open Polynomial Filter Topology
open scoped NNReal
attribute [local instance 2000] HahnSeries.instAlgebra

abbrev Curve (m : ℕ) := Entry m → Polynomial ℂ
def spec (P : Curve m) (t : ℂ) : Coords m := fun i => (P i).eval t
def formal (P : Curve m) : Mat m F := of fun i j => aeval parameter (P (i,j))
def image (f : F ≃+* ℂ) (P : Curve m) : ComplexMat m := f.mapMatrix (formal P)
def liftPoly (P : Curve m) (x : MvPolynomial (Entry m) ℚ) :=
  MvPolynomial.aeval P x

variable {P : Curve m} {φ : DataField m →+* ℂ}

theorem spec_lift (P : Curve m) (x : MvPolynomial (Entry m) ℚ) (t : ℂ) :
    (liftPoly P x).eval t=MvPolynomial.aeval (spec P t) x := by
  unfold liftPoly
  induction x using MvPolynomial.induction_on with
  | C c => simp
  | add a b u v => rw [map_add,eval_add,u,v,map_add]
  | mul_X a i u => rw [map_mul,eval_mul,u,MvPolynomial.aeval_X,map_mul,MvPolynomial.aeval_X]; rfl

theorem image_lift (f : F ≃+* ℂ) (P : Curve m) (x : MvPolynomial (Entry m) ℚ) :
    f (aeval parameter (liftPoly P x))=MvPolynomial.aeval (flat (image f P)) x := by
  unfold liftPoly
  induction x using MvPolynomial.induction_on with
  | C c => simp
  | add a b u v => rw [map_add,map_add,map_add,u,v,map_add]
  | mul_X a i u =>
    rw [map_mul,map_mul,map_mul,u,MvPolynomial.aeval_X,map_mul,MvPolynomial.aeval_X]
    rfl

theorem independent_image (f : F ≃+* ℂ) (a : AlgebraicIndependent ℚ (spec P 1)) :
    AlgebraicIndependent ℚ (flat (image f P)) := by
  apply algebraicIndependent_iff.mpr
  intro p e
  rw [← image_lift,map_eq_zero_iff _ f.injective] at e
  have z := (transcendental_iff.mp parameter_trans) _ e
  apply algebraicIndependent_iff.mp a
  rw [← spec_lift,z,eval_zero]

theorem over_formal (P : Curve m) : over (matrixOf (spec P 0)) (formal P) := by
  constructor
  · intro i j
    obtain ⟨x,r,_⟩ := eval_over (P (i,j))
    change ∀ q < 0, (aeval parameter (P (i,j))).coeff q=0
    rw [← r]
    exact nonneg x.property
  ext i j
  obtain ⟨x,r,s⟩ := eval_over (P (i,j))
  change (aeval parameter (P (i,j))).coeff 0=(P (i,j)).eval 0
  rw [← r]
  exact s

theorem rational_bound (g : ∀ i, φ (dataVar m i)=flat (image f P) i)
    {x : DataField m} (h : f.symm (φ x) ∈ integral) :
    ∃ M : ℝ≥0, ∀ᶠ t in 𝓝 (0:ℂ), ∀ ψ : DataField m →+* ℂ,
      (∀ i, ψ (dataVar m i)=spec P t i) → ‖ψ x‖₊≤M := by
  obtain ⟨a,b,n,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Entry m) ℚ) x
  have ne := (map_ne_zero_iff φ φ.injective).mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n)
  have q (p : MvPolynomial (Entry m) ℚ) :
      f (aeval parameter (liftPoly P p))=φ (algebraMap _ (DataField m) p) := by
    rw [image_lift,data_eval φ g]
  have nb : liftPoly P b≠0 := fun v => ne (by rw [← q,v,map_zero,map_zero])
  obtain ⟨M,k⟩ := local_bound h (liftPoly P a) (liftPoly P b) nb (by
    apply f.injective
    rw [q,map_mul,RingEquiv.apply_symm_apply,q,map_div₀,div_mul_cancel₀ _ ne])
  refine ⟨M,k.mono fun t e ψ z => ?_⟩
  rw [map_div₀,data_eval ψ z,data_eval ψ z,← spec_lift,← spec_lift]
  apply e
  rw [spec_lift,← data_eval ψ z]
  exact (map_ne_zero_iff ψ ψ.injective).mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n)

end Pole

end SP03.Series.Gauge.Plane
end

