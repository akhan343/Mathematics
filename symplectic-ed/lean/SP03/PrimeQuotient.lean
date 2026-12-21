module
public import SP03.PrimeRadical
public import SP03.FunctionField

/-! Passing the residue-field count down to the dimension of the quotient
over the finite field of definition. The determinant test lives in the same quotient. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


open Module

theorem interpolation {n : ℕ} {ι : Type} (x : Fin n → ι → K) (inj : Function.Injective x)
    (w : Fin n → K) : ∃ q : MvPolynomial ι K, ∀ i, eval (x i) q = w i := by
  classical
  have sep (i j : Fin n) : ∃ q : MvPolynomial ι K, eval (x i) q = 1 ∧
      (i ≠ j → eval (x j) q = 0) := by
    by_cases h : i = j
    · exact ⟨1,by simp,by simp [h]⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (inj.ne h)
    exact ⟨C (x i k - x j k)⁻¹ * (X k - C (x j k)),
      by simp [inv_mul_cancel₀ (sub_ne_zero.mpr hk)],by simp⟩
  choose l hl using sep
  let q := fun i => C (w i) * ∏ j, l i j
  refine ⟨∑ i, q i,fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i]
  · simp [q,fun j => (hl i j).1]
  · intro j _ h
    rw [show q j = _ from rfl,map_mul,map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ((hl j i).2 h),mul_zero]
  · simp

theorem split_dimension [IsAlgClosed K] {U : Mat m K} {n : ℕ} (reg : Regular U)
    (e : Roots U ≃ Fin n) : finrank K (AlgebraAt U) = n := by
  let x := fun i => entries (e.symm i).val
  let F : Pol m K →ₐ[K] (Fin n → K) :=
    AlgHom.pi (fun i => aeval (x i) : Fin n → Pol m K →ₐ[K] K)
  have sur : Function.Surjective F := by
    intro w
    obtain ⟨q,hq⟩ := interpolation x
      (entries_injective.comp (Subtype.val_injective.comp e.symm.injective)) w
    exact ⟨q,funext fun i => hq i⟩
  have ker : ideal U = RingHom.ker F := by
    ext q
    rw [regular_membership reg,RingHom.mem_ker]
    constructor
    · intro h
      exact funext fun i => h _ (e.symm i).property
    · intro h a ha
      have v := congrFun h (e ⟨a,ha⟩)
      change eval (entries (e.symm (e ⟨a,ha⟩)).val) q = 0 at v
      rwa [e.symm_apply_apply] at v
  unfold AlgebraAt
  rw [ker]
  simpa using (Ideal.quotientKerAlgEquivOfSurjective sur).toLinearEquiv.finrank_eq

section
variable {K L : Type} [CommRing K] [CommRing L]

theorem change_data (φ : K →+* L) (U : Mat m K) :
    (MvPolynomial.map φ).mapMatrix (constMat U) = constMat (φ.mapMatrix U) ∧
    (MvPolynomial.map φ).mapMatrix (generic m K) = generic m L :=
  ⟨Matrix.ext fun i j => MvPolynomial.map_C φ (U i j),
   Matrix.ext fun i j => MvPolynomial.map_X φ (i,j)⟩

theorem map_equations (φ : K →+* L) (U : Mat m K) (i : Entry m) :
    MvPolynomial.map φ (equations U i) = equations (φ.mapMatrix U) i := by
  change (MvPolynomial.map φ).mapMatrix (eqs (constMat U) (generic m K)) i.1 i.2 = _
  rw [eqs_map,(change_data φ U).1,(change_data φ U).2]
  rfl

theorem map_ideal (φ : K →+* L) (U : Mat m K) :
    Ideal.map (MvPolynomial.map φ) (ideal U) = ideal (φ.mapMatrix U) := by
  rw [ideal,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext (map_equations φ U))

end
variable {L : Type} [Field L]

theorem base_dimension (φ : K →+* L) (U : Mat m K) :
    finrank K (AlgebraAt U) = finrank L (AlgebraAt (φ.mapMatrix U)) := by
  let := φ.toAlgebra
  let I := ideal U
  let t := Algebra.TensorProduct.tensorQuotientEquiv (R:=K) L (Pol m K) L I
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=Entry m) K L
  have h : ideal (φ.mapMatrix U) = Ideal.map e.toRingEquiv.toRingHom
      (Ideal.map (Algebra.TensorProduct.includeRight (A:=L) (R:=K)) I) := by
    unfold I ideal
    rw [Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp]
    congr 2
    funext x
    rw [← map_equations]
    change MvPolynomial.map φ (equations U x) =
      e (Algebra.TensorProduct.includeRight (A:=L) (R:=K) (equations U x))
    unfold e
    rw [Algebra.TensorProduct.includeRight_apply,algebraTensorAlgEquiv_tmul,one_smul]
    rfl
  let q := t.trans (Ideal.quotientEquivAlg _ _ e h)
  have a := q.toLinearEquiv.finrank_eq
  rw [finrank_baseChange] at a
  exact a

def UnitJac (U : Mat m K) : Prop := IsUnit (Ideal.Quotient.mk (ideal U) (determinant U))

theorem regular_of_unit (φ : K →+* L) {U : Mat m K} (h : UnitJac U) :
    Regular (φ.mapMatrix U) := by
  intro Y r
  obtain ⟨q,t⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  have s : determinant U * a - 1 ∈ ideal U :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,map_one,t,sub_self])
  have z := mem_zero r (show MvPolynomial.map φ (determinant U*a-1) ∈ ideal (φ.mapMatrix U) by
    rw [← map_ideal]; exact Ideal.mem_map_of_mem _ s)
  have g : MvPolynomial.map φ (determinant U) = determinant (φ.mapMatrix U) := by
    rw [determinant,RingHom.map_det,jac_map,(change_data φ U).1,(change_data φ U).2]
    rfl
  rw [map_sub,map_mul,map_one,g,map_sub,map_mul,map_one,det_eq] at z
  exact left_ne_zero_of_mul_eq_one (sub_eq_zero.mp z)

variable {p : ℕ} [Fact p.Prime]

theorem quotient_degree (φ : K →+* k p) {U : Mat m K} (free : Clear (φ.mapMatrix U))
    (h : UnitJac U) : finrank K (AlgebraAt U) = edDegree m := by
  let := closed p
  have s := regular_of_unit φ h
  obtain ⟨e⟩ := good_reduction free s
  exact (base_dimension φ U).trans (split_dimension s e)

end SP03.PrimeFiber
