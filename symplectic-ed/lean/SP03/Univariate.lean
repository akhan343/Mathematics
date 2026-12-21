module
public import SP03.Independent
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.RingTheory.AdjoinRoot

/-! A rational univariate representation of the *whole* generic fiber.
The variable is the squared distance. A lower certificate reduces the
64 matrix equations and the objective modulo a candidate polynomial in
rank four. An upper certificate expresses the relation in the ideal. -/
@[expose] public section
noncomputable section
namespace SP03
open Module
variable {m : ℕ}

section
variable {F A : Type} [Field F] [CommRing A] [Algebra F A] [Module.Finite F A]

theorem generates_of_degree (x : A) (eq : (minpoly F x).natDegree = finrank F A) :
    Algebra.adjoin F ({x} : Set A) = ⊤ := by
  let S := Algebra.adjoin F ({x} : Set A)
  let b := Algebra.adjoin.powerBasis (IsIntegral.of_finite F x)
  have h : finrank F S = finrank F A := b.finrank.trans eq
  exact Algebra.toSubmodule_eq_top.mp (Submodule.eq_top_of_finrank_eq (S.finrank_toSubmodule.trans h))

theorem present_of_degree (x : A) (eq : (minpoly F x).natDegree = finrank F A) :
    ∃ e : A ≃ₐ[F] AdjoinRoot (minpoly F x), e x = AdjoinRoot.root (minpoly F x) := by
  have int := IsIntegral.of_finite F x
  let a := PowerBasis.ofAdjoinEqTop int (generates_of_degree x eq)
  let b := AdjoinRoot.powerBasis (minpoly.ne_zero int)
  have h : minpoly F a.gen = minpoly F b.gen := by
    change minpoly F x = minpoly F (AdjoinRoot.root (minpoly F x))
    rw [AdjoinRoot.minpoly_root (minpoly.ne_zero int),(minpoly.monic int).leadingCoeff,
      inv_one,Polynomial.C_1,mul_one]
  exact ⟨a.equivOfMinpoly b h,a.equivOfMinpoly_gen b h⟩
end

theorem generated_by_value (m : ℕ) :
    Algebra.adjoin (DataField m) ({valueClass m} : Set (GenericRing m)) = ⊤ := by
  have := function_field_finite m
  exact generates_of_degree (valueClass m) ((eliminant_degree m).trans (function_field_degree m).symm)

theorem value_presentation (m : ℕ) :
    ∃ e : GenericRing m ≃ₐ[DataField m] AdjoinRoot (distanceEliminant m),
      e (valueClass m) = AdjoinRoot.root (distanceEliminant m) := by
  have := function_field_finite m
  exact present_of_degree (F:=DataField m) (valueClass m)
    ((eliminant_degree m).trans (function_field_degree m).symm)

def modEval (p : Polynomial (DataField m)) (x : Entry m → Polynomial (DataField m)) :
    GenericPolys m →ₐ[DataField m] AdjoinRoot p :=
  MvPolynomial.aeval fun i => AdjoinRoot.mk p (x i)

/-- All substitutions and equalities in this condition are modulo p. -/
def Reconstruction (p : Polynomial (DataField m)) : Prop :=
  ∃ x : Entry m → Polynomial (DataField m),
    (∀ i, modEval p x (symbolicEquations m i) = 0) ∧
    modEval p x (distancePoly m) = AdjoinRoot.root p

theorem reconstruction_lower {p : Polynomial (DataField m)} (ne : p ≠ 0)
    (h : Reconstruction p) : p.natDegree ≤ edDegree m := by
  obtain ⟨x,zero,eq⟩ := h
  let I := Ideal.span (Set.range (symbolicEquations m))
  have le : I ≤ RingHom.ker (modEval p x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact zero i
  let f : GenericRing m →ₐ[DataField m] AdjoinRoot p :=
    Ideal.Quotient.liftₐ I (modEval p x) (fun _ ht => le ht)
  have q : f (valueClass m) = AdjoinRoot.root p := eq
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨Polynomial.aeval (valueClass m) r,?_⟩
    rw [← Polynomial.aeval_algHom_apply,q,AdjoinRoot.aeval_eq]
  have := function_field_finite m
  have z := LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap) sur
  rwa [function_field_degree,(AdjoinRoot.powerBasis ne).finrank,AdjoinRoot.powerBasis_dim] at z

theorem eliminant_reconstruction (m : ℕ) : Reconstruction (distanceEliminant m) := by
  obtain ⟨e,he⟩ := value_presentation m
  let I := Ideal.span (Set.range (symbolicEquations m))
  let π := Ideal.Quotient.mkₐ (DataField m) I
  let f := e.toAlgHom.comp π
  choose x hx using fun i => AdjoinRoot.mk_surjective (f (MvPolynomial.X i))
  have act : modEval (distanceEliminant m) x = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [modEval,MvPolynomial.aeval_X]
    exact hx i
  refine ⟨x,?_,?_⟩
  · intro i
    have z : π (symbolicEquations m i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    rw [act,show f = _ from rfl,AlgHom.comp_apply,z,map_zero]
  · rw [act]
    exact he

theorem univariate_criterion (m d : ℕ) :
    GenericCount m d ↔ ∃ p : Polynomial (DataField m),
      p ≠ 0 ∧ p.natDegree = d ∧ ValueIdentity m p ∧ Reconstruction p := by
  constructor
  · intro g
    exact ⟨_,eliminant_ne m,(eliminant_degree m).trans (generic_iff_degree.mp g),
      eliminant_identity m,eliminant_reconstruction m⟩
  · rintro ⟨p,h,rfl,u,l⟩
    exact generic_iff_degree.mpr (le_antisymm (value_upper h u) (reconstruction_lower h l))

theorem rank_four_univariate :
    GenericCount 4 31392 ↔ ∃ p : Polynomial (DataField 4),
      p ≠ 0 ∧ p.natDegree = 31392 ∧ ValueIdentity 4 p ∧ Reconstruction p :=
  univariate_criterion 4 31392

end SP03
end
