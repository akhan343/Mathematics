module
public import SP03.SymPlaceRows
public import Mathlib.RingTheory.Flat.Basic

/-! Existence of coordinate eliminants for the symmetric family. The projected
rank over the ten-variable fraction field is bounded by the complex joint rank. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module Series.Gauge.Plane.Pole
open scoped nonZeroDivisors TensorProduct
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] {x : Params}

theorem field_embedding (a : AlgebraicIndependent ℚ x) :
    ∃ φ : Frac →+* ℂ, φ.mapMatrix genericData = data x := by
  have inj : Function.Injective (atParams x) :=
    a.restrictScalars (IsFractionRing.injective ℤ ℚ)
  let φ : Frac →+* ℂ := IsFractionRing.lift inj
  refine ⟨φ,?_⟩
  exact (Matrix.ext fun i j => IsFractionRing.lift_algebraMap inj (model i j)).trans (at_model x)

theorem gen_length : finrank Frac (AlgebraAt genericData) = edDegree 4 := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨φ,h⟩ := field_embedding a
  rw [base_dimension φ,h]
  exact (length a).2

theorem gen_finite : Module.Finite Frac (AlgebraAt genericData) :=
  Module.finite_of_finrank_pos (gen_length.symm ▸ (degree_bounds 4).1)

theorem sym_relation (i : Entry 4) :
    ∃ n, ∃ a : Fin n → Frac, powerRow i 1 a ∈ ideal genericData := by
  let π := cls genericData
  let := gen_finite
  obtain ⟨q,h,r⟩ := IsIntegral.of_finite Frac (π (X i))
  change Polynomial.aeval (π (X i)) q = 0 at r
  rw [Polynomial.aeval_algHom_apply] at r
  have g : Polynomial.aeval (X i : polys Frac) q ∈ ideal genericData :=
    Ideal.Quotient.eq_zero_iff_mem.mp r
  refine ⟨q.natDegree,fun j => q.coeff j.val,?_⟩
  rw [h.as_sum] at g
  simp only [map_add,map_pow,map_sum,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] at g
  rw [powerRow,map_one,one_mul]
  rw [← Fin.sum_univ_eq_sum_range] at g
  exact g

theorem sym_integral_row (i : Entry 4) :
    ∃ d : BaseRing, d ≠ 0 ∧ ∃ n, ∃ b : Fin n → BaseRing, powerRow i d b ∈ ideal model := by
  obtain ⟨n,a,h⟩ := sym_relation i
  obtain ⟨d,g⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors BaseRing) a
  choose b t using g
  have t₀ (j) : ιB (b j) = ιB d * a j := by rw [show ιB (b j) = _ from t j,Algebra.smul_def]
  have l : MvPolynomial.map ιB (powerRow i d.val b) = C (ιB d) * powerRow i 1 a := by
    simp only [powerRow,map_add,map_mul,map_sum,map_C,map_pow,map_X,map_one,one_mul,
      mul_add,Finset.mul_sum,t₀,mul_assoc]
  obtain ⟨c,z,s⟩ := clear_ideal (K:=Frac) (U:=model) (q:=powerRow i d.val b)
    (l.symm ▸ Ideal.mul_mem_left (ideal genericData) _ h)
  refine ⟨c*d.val,mul_ne_zero z (nonZeroDivisors.ne_zero d.property),n,fun j => c*b j,?_⟩
  simpa only [powerRow,map_mul,mul_add,Finset.mul_sum,mul_assoc] using s

theorem power_open :
    ∃ F : BaseRing, F ≠ 0 ∧ ∀ (K : Type) [Field K] (z : Label → K),
      atParams z F ≠ 0 → PowerTest z := by
  choose d t n b h using sym_integral_row
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => t i),?_⟩
  intro K _ z v i
  rw [map_prod,Finset.prod_ne_zero_iff] at v
  exact ⟨_,v i (Finset.mem_univ _),_,_,h i⟩

abbrev projectedSpace (U : Mat 4 K) := LinearMap.range ((cls U).toLinearMap.comp (cut K))

theorem field_rank (a : AlgebraicIndependent ℚ x) :
    finrank Frac (projectedSpace genericData) ≤ finrank ℂ (joint x) := by
  obtain ⟨φ,hφ⟩ := field_embedding a
  let := φ.toAlgebra
  let I := ideal genericData
  let t := Algebra.TensorProduct.tensorQuotientEquiv (R:=Frac) ℂ (polys Frac) ℂ I
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=Entry 4) Frac ℂ
  have h : ideal (data x) = Ideal.map e.toRingEquiv.toRingHom
      (Ideal.map (Algebra.TensorProduct.includeRight (A:=ℂ) (R:=Frac)) I) := by
    rw [← hφ]
    unfold I ideal
    rw [Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp]
    congr 2
    funext i
    rw [← map_equations]
    change MvPolynomial.map φ (equations genericData i) =
      e (Algebra.TensorProduct.includeRight (A:=ℂ) (R:=Frac) (equations genericData i))
    unfold e
    rw [Algebra.TensorProduct.includeRight_apply,algebraTensorAlgEquiv_tmul,one_smul]
    rfl
  let q := t.trans (Ideal.quotientEquivAlg _ _ e h)
  let W := projectedSpace genericData
  let g := q.toLinearMap.comp (W.subtype.baseChange ℂ)
  have inj : Function.Injective g := q.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=ℂ) _ W.injective_subtype)
  have inside (v) : g v ∈ joint x := by
    induction v using TensorProduct.inductionOn with
    | add _ _ l r => rw [map_add]; exact Submodule.add_mem _ l r
    | tmul z u =>
      obtain ⟨p,hp⟩ := u.property
      change cls genericData (cut Frac p) = u.val at hp
      rw [show g _ = q (z ⊗ₜ[Frac] u.val) by rfl,← hp]
      change (Ideal.quotientEquivAlg _ _ e h) (Ideal.Quotient.mk _
        (z ⊗ₜ[Frac] (cut Frac p))) ∈ joint x
      change Q x (e (z ⊗ₜ[Frac] (cut Frac p))) ∈ joint x
      unfold e
      rw [algebraTensorAlgEquiv_tmul,map_smul]
      apply Submodule.smul_mem
      change Q x (MvPolynomial.map φ (cut Frac p)) ∈ joint x
      rw [map_cut,projected]
      exact in_joint x (Q x (MvPolynomial.map φ p))
  let := (length a).1
  have inj' : Function.Injective (g.codRestrict (joint x) inside) :=
    fun _ _ v => inj (congrArg Subtype.val v)
  have b := LinearMap.finrank_le_finrank_of_injective inj'
  rw [finrank_baseChange] at b
  exact b

#print axioms power_open
#print axioms field_rank

end SP03.SymmetricCut.Place
end
