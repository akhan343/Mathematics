module
public import SP03.RayInfinity
public import Mathlib.Algebra.Polynomial.Bivariate

/-! Exchange the squared distance and the scalar variable in a bivariate eliminant. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {s : F} {φ : DataField m →+* F}

def sectionAt (s : F) (P : ℂ[X][Y]) : Polynomial F := P.map (aeval s).toRingHom

theorem section_coeff (s : F) (P : ℂ[X][Y]) (i : ℕ) :
    (sectionAt s P).coeff i=aeval s (P.coeff i) := Polynomial.coeff_map _ _

theorem exchange (s t : F) (P : ℂ[X][Y]) :
    (sectionAt t (Bivariate.swap P)).eval s=(sectionAt s P).eval t := by
  have e (x y : F) (R : ℂ[X][Y]) :
      (sectionAt x R).eval y=aevalAeval x y R := by
    unfold sectionAt
    induction R using Polynomial.induction_on' with
    | add c d p q => rw [Polynomial.map_add,eval_add,map_add,p,q]
    | monomial n c => simp [← C_mul_X_pow_eq_monomial]
  rw [e,e,Bivariate.aevalAeval_swap]

theorem swap_coeff (P : ℂ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j=(P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add a b h k => simp only [map_add,coeff_add,h,k]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add a b h k => simp only [map_add,coeff_add,h,k]
    | monomial m x =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases u : m=i <;> by_cases v : n=j <;> simp [coeff_monomial,u,v]

def Realizes (D : ComplexMat m) (P : ℂ[X][Y]) :=
  ∀ {s : F}, Transcendental ℂ s → ∀ {φ : DataField m →+* F}, Takes D s φ →
    sectionAt s P=(distanceEliminant m).map φ

theorem exists_pencil (a : AlgebraicIndependent ℚ (flat D)) :
    ∃ P, Realizes D P := by
  choose R w using fun i => (polynomial_coefficient a i).exists
  let P : ℂ[X][Y] := ∑ i ∈ Finset.range (edDegree m+1), monomial i (R i)
  refine ⟨P,fun {s} t {φ} k => ?_⟩
  ext i : 2
  rw [section_coeff,Polynomial.coeff_map]
  simp only [P,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq',Finset.mem_range]
  split
  · exact w i t k
  next n => rw [map_zero,coeff_eq_zero_of_natDegree_lt (by rw [eliminant_degree]; omega),map_zero]

variable {P : ℂ[X][Y]}

theorem Realizes.coefficient (b : Realizes D P) (i : ℕ) :
    Represents D ((distanceEliminant m).coeff i) (P.coeff i) := by
  intro s t φ k
  rw [← section_coeff,b t k,Polynomial.coeff_map]


theorem Realizes.monic (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P) :
    P.Monic := by
  obtain ⟨φ,g⟩ := specialize_line a parameter_trans
  let := function_field_finite m
  have e : (sectionAt parameter P).Monic := by
    rw [b parameter_trans g]
    exact (minpoly.monic (IsIntegral.of_finite _ (valueClass m))).map _
  exact Polynomial.monic_of_injective (f:=(aeval parameter).toRingHom)
    (transcendental_iff_injective.mp parameter_trans) e

def shift (P : ℂ[X][Y]) (h : ℂ) : ℂ[X][Y] := P.comp (Y+C (C h * X^2))

theorem shift_image (P : ℂ[X][Y]) (s : F) (h : ℂ) :
    sectionAt s (shift P h) = (sectionAt s P).comp (X+C (HahnSeries.C h*s^2)) := by
  rw [sectionAt,shift,Polynomial.map_comp,Polynomial.map_add,map_X,map_C]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_mul,map_pow,aeval_X,aeval_C]
  rfl

theorem top_at_constant (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (c : ℂ) : (sectionAt (HahnSeries.C c) P).Monic := (b.monic a).map _

def levelPoly (P : ℂ[X][Y]) (h : ℂ) :=
  sectionAt parameter (Bivariate.swap (shift P h))

theorem level_at (P : ℂ[X][Y]) (h : ℂ) (s : F) :
    (levelPoly P h).eval s = (sectionAt s P).eval (parameter+HahnSeries.C h*s^2) := by
  rw [levelPoly,exchange,shift_image,eval_comp,eval_add,eval_X,eval_C]

theorem level_ne_constant (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (h c : ℂ) : (levelPoly P h).eval (HahnSeries.C c) ≠ 0 := by
  let Q : Polynomial ℂ := P.map (evalRingHom c)
  have y : sectionAt (HahnSeries.C c) P = Q.map (algebraMap ℂ F) := by
    have u : (aeval (HahnSeries.C c : F)).toRingHom = (algebraMap ℂ F).comp (evalRingHom c) := by
      apply Polynomial.ringHom_ext
      · intro z; change aeval (HahnSeries.C c : F) (C z) = algebraMap ℂ F ((C z).eval c)
        rw [aeval_C,eval_C]
      · rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,RingHom.comp_apply,
          coe_evalRingHom,eval_X]; rfl
    rw [sectionAt,u,← Polynomial.map_map]
  rw [level_at,y,eval_map]
  have e : (HahnSeries.C h:F)*HahnSeries.C c^2=HahnSeries.C (h*c^2) := by rw [map_mul,map_pow]
  rw [e]
  exact fun z => ((b.monic a).map (evalRingHom c)).ne_zero
    ((transcendental_iff.mp (translated_trans (h*c^2))) Q z)

end SP03.Series.Ray
end
