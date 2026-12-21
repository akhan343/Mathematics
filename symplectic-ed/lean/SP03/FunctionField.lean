module
public import SP03.Reduced
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The SP-03 degree is the dimension of a concrete finite algebra over
the rational function field ℚ(U). No genericity hypothesis on a
specialized matrix is part of this statement. -/
@[expose] public section
noncomputable section
namespace SP03
open MvPolynomial Matrix Module
open scoped TensorProduct
variable {m : ℕ} {ι F : Type} [Field F]

/-- Extension of the coefficient field commutes with imposing a list
of relations. The index type labels both the variables and generators. -/
theorem extend_dimension [Algebra F ℂ] (p : ι → MvPolynomial ι F) :
    finrank F (MvPolynomial ι F ⧸ Ideal.span (Set.range p)) =
      finrank ℂ (CoordinateRing (fun i => MvPolynomial.map (algebraMap F ℂ) (p i))) := by
  let I := Ideal.span (Set.range p)
  let t := Algebra.TensorProduct.tensorQuotientEquiv (R:=F) ℂ (MvPolynomial ι F) ℂ I
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=ι) F ℂ
  have h : systemIdeal (fun i => MvPolynomial.map (algebraMap F ℂ) (p i)) =
      Ideal.map e.toRingEquiv.toRingHom (Ideal.map
        (Algebra.TensorProduct.includeRight (A:=ℂ) (R:=F)) I) := by
    unfold I systemIdeal
    rw [Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp]
    congr 2
    funext i
    change MvPolynomial.map (algebraMap F ℂ) (p i) =
      e (Algebra.TensorProduct.includeRight (A:=ℂ) (R:=F) (p i))
    unfold e
    rw [Algebra.TensorProduct.includeRight_apply,algebraTensorAlgEquiv_tmul,one_smul]
  let q := t.trans (Ideal.quotientEquivAlg _ _ e h)
  have k := q.toLinearEquiv.finrank_eq
  rw [finrank_baseChange] at k
  exact k

abbrev DataField (m : ℕ) := FractionRing (MvPolynomial (Entry m) ℚ)
def dataVar (m : ℕ) (i : Entry m) : DataField m :=
  algebraMap (MvPolynomial (Entry m) ℚ) (DataField m) (X i)

def symbolicEquations (m : ℕ) (i : Entry m) : MvPolynomial (Entry m) (DataField m) :=
  let U : Mat m (MvPolynomial (Entry m) (DataField m)) :=
    of fun j k => C (dataVar m (j,k))
  let Z : Mat m (MvPolynomial (Entry m) (DataField m)) := of fun j k => X (j,k)
  let J := (std m (DataField m)).map (C : DataField m →+* MvPolynomial (Entry m) (DataField m))
  let R := (U-Z)ᵀ * Z * J
  (Zᵀ * J * Z - J + (R+Rᵀ)) i.1 i.2

abbrev GenericRing (m : ℕ) :=
  MvPolynomial (Entry m) (DataField m) ⧸ Ideal.span (Set.range (symbolicEquations m))

theorem embed_data {u : Coords m} (a : AlgebraicIndependent ℚ u) :
    ∃ φ : DataField m →+* ℂ, ∀ i, φ (dataVar m i) = u i := by
  have inj : Function.Injective (aeval (R:=ℚ) u).toRingHom := a
  refine ⟨IsFractionRing.lift inj,fun i => ?_⟩
  rw [dataVar,IsFractionRing.lift_algebraMap]
  exact aeval_X _ _

theorem map_std (φ : F →+* ℂ) (i j : Idx m) :
    φ (std m F i j) = std m ℂ i j := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [std_blocks,Matrix.one_apply,apply_ite φ]

theorem specialize_form {u : Coords m} (φ : DataField m →+* ℂ)
    (e : ∀ i, φ (dataVar m i) = u i) :
    (fun i => MvPolynomial.map φ (symbolicEquations m i)) = fixedQuadrics u := by
  funext i
  simp only [symbolicEquations,fixedQuadrics,polynomialForm,Matrix.mul_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.map_apply,
    map_add,map_sub,map_mul,map_sum,map_X,map_C,e,map_std]

theorem independent_dimension {u : Coords m} (a : AlgebraicIndependent ℚ u) :
    finrank (DataField m) (GenericRing m) = finrank ℂ (CriticalRing u) := by
  obtain ⟨φ,h⟩ := embed_data a
  let := φ.toAlgebra
  have t := extend_dimension (symbolicEquations m)
  rw [RingHom.algebraMap_toAlgebra,specialize_form φ h] at t
  exact t

theorem function_field_degree (m : ℕ) :
    finrank (DataField m) (GenericRing m) = edDegree m := by
  obtain ⟨u,a,_,_,h⟩ := independent_on_open (generic_dimension m)
  exact (independent_dimension a).trans h

theorem function_field_finite (m : ℕ) : Module.Finite (DataField m) (GenericRing m) :=
  Module.finite_of_finrank_pos (by rw [function_field_degree]; exact (degree_bounds m).1)

theorem symbolic_count (m d : ℕ) :
    GenericCount m d ↔ finrank (DataField m) (GenericRing m) = d := by
  rw [function_field_degree,generic_iff_degree]

theorem rank_four_symbolic :
    GenericCount 4 31392 ↔ finrank (DataField 4) (GenericRing 4) = 31392 :=
  symbolic_count 4 31392

end SP03
end
