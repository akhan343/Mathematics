module
public import SP03.RayValue

/-! Specializing the rational function field to an indeterminate scale in a generic direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {s : F}

def entriesF (U : Mat m F) (i : Entry m) := U i.1 i.2

def line (D : ComplexMat m) : Curve m := fun i => X * C (flat D i)
def Takes (D : ComplexMat m) (s : F) (φ : DataField m →+* F) :=
  ∀ i, φ (dataVar m i)=entriesF (s • datum D) i

theorem along (D : ComplexMat m) (s : F) (p : MvPolynomial (Entry m) ℚ) :
    aeval s (liftPoly (line D) p) = MvPolynomial.aeval (entriesF (s • datum D)) p := by
  unfold liftPoly
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b u v => rw [map_add,map_add,u,v,map_add]
  | mul_X a i u =>
    rw [map_mul,map_mul,u,MvPolynomial.aeval_X,map_mul,MvPolynomial.aeval_X,line,map_mul,
      aeval_X,aeval_C]
    rfl

theorem independent_line (a : AlgebraicIndependent ℚ (flat D)) (t : Transcendental ℂ s) :
    AlgebraicIndependent ℚ (entriesF (s • datum D)) := by
  apply algebraicIndependent_iff.mpr
  intro p z
  have h := (transcendental_iff.mp t) _ ((along D s p).trans z)
  have w : spec (line D) 1=flat D := by funext i; simp [spec,line]
  apply algebraicIndependent_iff.mp a
  rw [← w,← spec_lift,h,eval_zero]

theorem specialize_line (a : AlgebraicIndependent ℚ (flat D)) (t : Transcendental ℂ s) :
    ∃ φ : DataField m →+* F, Takes D s φ := by
  have inj : Function.Injective (MvPolynomial.aeval (R:=ℚ) (entriesF (s • datum D))).toRingHom :=
    independent_line a t
  refine ⟨IsFractionRing.lift inj,fun i => ?_⟩
  rw [dataVar,IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

theorem along_data {φ : DataField m →+* F} (k : Takes D s φ)
    (p : MvPolynomial (Entry m) ℚ) :
    aeval s (liftPoly (line D) p)=φ (algebraMap _ (DataField m) p) := by
  rw [along]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.C_eq_algebraMap,← IsScalarTower.algebraMap_apply]; simp
  | add a b u v => rw [map_add,map_add,map_add,u,v]
  | mul_X a i u =>
    rw [map_mul,map_mul,map_mul,u,MvPolynomial.aeval_X,← k]; rfl

def Represents (D : ComplexMat m) (x : DataField m) (P : Polynomial ℂ) :=
  ∀ {s : F}, Transcendental ℂ s → ∀ {φ : DataField m →+* F}, Takes D s φ → aeval s P = φ x

def Regular (D : ComplexMat m) (x : DataField m) :=
  ∀ (c : ℂ) (φ : DataField m →+* F), Takes D (parameter+HahnSeries.C c) φ → φ x∈integral


theorem translated_trans (c : ℂ) : Transcendental ℂ (parameter + HahnSeries.C c) := by
  intro b
  have t := b.sub (isAlgebraic_algebraMap (A:=F) c)
  have e : algebraMap ℂ F c = HahnSeries.C c := rfl
  rw [e,add_sub_cancel_right] at t
  exact parameter_trans t

theorem translated_eval (c : ℂ) (P : Polynomial ℂ) :
    ∃ x : integral, x.val=aeval (parameter + HahnSeries.C c) P ∧ reduction x=P.eval c := by
  obtain ⟨x,h,e⟩ := eval_over (P.comp (X+C c))
  rw [aeval_comp, map_add, aeval_X, aeval_C] at h
  rw [eval_comp,eval_add,eval_X,eval_C,zero_add] at e
  exact ⟨x,h,e⟩

theorem remove_denominator (a : AlgebraicIndependent ℚ (flat D)) {x : DataField m}
    (r : Regular D x) (A B : Polynomial ℂ) (n : B≠0)
    (h : ∀ {s : F}, Transcendental ℂ s → ∀ {φ : DataField m →+* F}, Takes D s φ →
      aeval s A = φ x * aeval s B) :
    ∃ P : Polynomial ℂ, Represents D x P := by
  by_cases k : B.degree=0
  · have e := eq_C_of_natDegree_eq_zero (show B.natDegree=0 by rw [natDegree,k]; rfl)
    have w : B.coeff 0 ≠ 0 := fun z => n (e.trans (by rw [z,map_zero]))
    refine ⟨A*C (B.coeff 0)⁻¹,fun {s} t {φ} u => ?_⟩
    rw [map_mul,h t u,aeval_C,map_inv₀,show aeval s B=algebraMap ℂ F (B.coeff 0) by
      conv_lhs => rw [e,aeval_C]]
    exact mul_inv_cancel_right₀ ((map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr w) _
  obtain ⟨c,y⟩ := IsAlgClosed.exists_root B k
  have z : A.IsRoot c := by
    obtain ⟨φ,u⟩ := specialize_line a (translated_trans c)
    obtain ⟨v,e,g⟩ := translated_eval c A
    obtain ⟨w,f,j⟩ := translated_eval c B
    have q : v=⟨φ x,r c φ u⟩ * w := Subtype.ext
      (e.trans ((h (translated_trans c) u).trans (by rw [Subring.coe_mul,f])))
    rw [IsRoot.def,← g,q,map_mul,j,show B.eval c = 0 from y,mul_zero]
  obtain ⟨A',e⟩ := dvd_iff_isRoot.mpr z
  obtain ⟨B',f⟩ := dvd_iff_isRoot.mpr y
  have l : B'≠0 := fun z => n (by rw [f,z,mul_zero])
  refine remove_denominator a r A' B' l fun {s} t {φ} u => ?_
  have m := h t u
  rw [e,f,map_mul,map_mul,mul_left_comm (φ x)] at m
  exact mul_left_cancel₀ (fun p => X_sub_C_ne_zero c ((transcendental_iff.mp t) _ p)) m
termination_by B.natDegree
decreasing_by rw [f,natDegree_mul (X_sub_C_ne_zero _) l,natDegree_X_sub_C]; omega


theorem regular_polynomial (a : AlgebraicIndependent ℚ (flat D)) {x : DataField m}
    (r : Regular D x) : ∃ P : Polynomial ℂ, Represents D x P := by
  obtain ⟨A,B,n,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Entry m) ℚ) x
  have ne := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K:=DataField m) n
  refine remove_denominator a r (liftPoly (line D) A) (liftPoly (line D) B) ?_ ?_
  · obtain ⟨φ,w⟩ := specialize_line a parameter_trans
    intro z
    exact (map_ne_zero_iff φ φ.injective).mpr ne ((along_data w B).symm.trans
      (by rw [z,map_zero]))
  intro s t φ w
  rw [along_data w,along_data w,map_div₀,div_mul_cancel₀ _ ((map_ne_zero_iff φ φ.injective).mpr ne)]

theorem unique_polynomial (a : AlgebraicIndependent ℚ (flat D)) {x : DataField m}
    {P Q : Polynomial ℂ} (p : Represents D x P) (q : Represents D x Q) : P=Q := by
  obtain ⟨φ,w⟩ := specialize_line a parameter_trans
  apply sub_eq_zero.mp
  apply (transcendental_iff.mp parameter_trans)
  rw [map_sub,p parameter_trans w,q parameter_trans w,sub_self]

end SP03.Series.Ray
end
