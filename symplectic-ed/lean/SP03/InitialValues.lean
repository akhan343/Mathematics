module
public import SP03.ScalarFormula
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Factorization at both ends of the scalar degeneration. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r : ℕ} {U : ComplexMat m}
  {L : Type} [Field L] {ι : Type} [Fintype ι]

theorem split_values {p : Polynomial L} (b : p.Monic) (v : ι → L)
    (h : Function.Injective v) (e : p.natDegree=Fintype.card ι)
    (k : ∀ i, p.IsRoot (v i)) : p=valueProduct v := by
  have d : (valueProduct v).natDegree=Fintype.card ι := by
    rw [valueProduct,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
    simp
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C v _) b _ (e.trans d.symm).le
  have n := (Finset.univ (α:=ι)).nodup.map h
  have le : (Finset.univ.val.map v) ≤ p.roots := by
    apply (Multiset.le_iff_subset n).mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots b.ne_zero).mpr (k i)
  have g := (Multiset.prod_X_sub_C_dvd_iff_le_roots b.ne_zero _).mpr le
  rw [Multiset.map_map] at g
  exact g

theorem factor_product [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    (h : r ≤ m) (b : Fin (centreCount m r) ≃ Centre U r) :
    (factor h).map (algebraMap (DataField m) ℂ)=valueProduct (fun i => value U (b i).val) := by
  refine split_values ((factor_spec h).1.map _) _ ?_ ?_ ?_
  · intro i j e
    exact b.injective (Subtype.ext (centre_value_injective a (b i).property.1 (b j).property.1 e))
  · rw [natDegree_map,Fintype.card_fin,test_count (factor_spec h).2]
  · intro i
    exact (test_roots a g (factor_spec h).2 _).mpr
      ⟨_,rfl,fun y e => Subtype.ext (centre_value_injective a y.property.1 (b i).property.1 e)⟩

def blowup (φ : DataField m →+* F) :=
  ((distanceEliminant m).map φ).scaleRoots (parameter^2)

theorem blowup_degree (φ : DataField m →+* F) : (blowup φ).natDegree=edDegree m := by
  rw [blowup,natDegree_scaleRoots,natDegree_map,eliminant_degree]

theorem blowup_monic (φ : DataField m →+* F) : (blowup φ).Monic := by
  let := function_field_finite m
  exact (monic_scaleRoots_iff _).mpr ((minpoly.monic (IsIntegral.of_finite _ (valueClass m))).map φ)

theorem blowup_embedding (a : AlgebraicIndependent ℚ (flat U)) :
    ∃ φ : DataField m →+* F, ∀ i, φ (dataVar m i)=rescaled U i.1 i.2 := by
  obtain ⟨f⟩ := complex_model
  obtain ⟨ψ,k⟩ := embed_data (model_independent a f)
  exact ⟨f.symm.toRingHom.comp ψ,fun i => by
    rw [RingHom.comp_apply,k]; exact f.symm_apply_apply _⟩

theorem price_scale (Y : Mat m F) :
    value (datum U) (scale Y)=value (rescaled U) Y * parameter^2 := by
  have v : scale Y-datum U=scale (Y-rescaled U) := by
    rw [scale_sub,show scale (rescaled U)=datum U from Matrix.ext fun i j =>
      mul_inv_cancel_left₀ nonzero _]
  rw [value,pairing,v,value,pairing]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let z := (Y-rescaled U) j i
  change parameter*z*(parameter*z)=z*z*parameter^2
  ring

theorem blowup_root (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2)
    {Y : Mat m F} (c : critical (rescaled U) Y) :
    (blowup φ).IsRoot (value (datum U) (scale Y)) := by
  obtain ⟨f⟩ := complex_model
  have k : ∀ i, (f.toRingHom.comp φ) (dataVar m i)=flat (f.mapMatrix (rescaled U)) i :=
    fun i => congrArg f (g i)
  have z := value_root _ k ((transport f _ _).mp c) (eliminant_identity m)
  have t : f.toRingHom (value (rescaled U) Y)=
      value (f.mapMatrix (rescaled U)) (f.mapMatrix Y) := value_change f.toRingHom _ _
  rw [Polynomial.IsRoot.def,← Polynomial.map_map,← t,eval_map_apply] at z
  rw [Polynomial.IsRoot.def,price_scale,mul_comm,blowup,scaleRoots_eval_mul,
    (map_eq_zero_iff _ f.injective).mp z,mul_zero]

theorem price_inj (a : AlgebraicIndependent ℚ (flat U)) :
    Function.Injective fun x : Branches U => value (datum U) (scale x.val) := by
  intro x y h
  dsimp only at h
  rw [price_scale,price_scale,mul_left_inj' (pow_ne_zero 2 nonzero)] at h
  obtain ⟨f⟩ := complex_model
  have t := congrArg f.toRingHom h
  rw [value_change,value_change] at t
  exact Subtype.ext (Matrix.map_injective f.injective
    (value_injective (independent_free (model_independent a f))
      ((transport f _ _).mp x.property) ((transport f _ _).mp y.property) t))

end SP03.Series
end
