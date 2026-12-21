module
public import SP03.FlowRayTransfer

/-! A free velocity simultaneously avoiding countably many prescribed hyperplanes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 3600000

open Cardinal in
theorem free_avoid {ι : Type} [Countable ι] (d : Idx 4 → ℂ)
    (W : ι → ComplexMat 4) (n : ∀ i, W i ≠ 0) :
    ∃ V, FreeRay d V ∧ ∀ i, pairing (W i) V ≠ 0 := by
  let z : CoefficientIndex ⊕ (ι × Entry 4) → ℂ :=
    Sum.elim (fixedValue d) (fun i => flat (W i.1) i.2)
  let L := IntermediateField.adjoin ℚ (Set.range z)
  have c : FlowPole.constants d ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ ⟨.inl i,rfl⟩
  have m (i : ι) (p : Entry 4) : flat (W i) p ∈ L :=
    IntermediateField.subset_adjoin ℚ (Set.range z) ⟨.inr (i,p),rfl⟩
  have hc : #L ≤ ℵ₀ := by
    apply (IntermediateField.cardinalMk_adjoin_le ℚ (Set.range z)).trans
    exact sup_le (sup_le mk_le_aleph0 (mk_range_le.trans mk_le_aleph0)) le_rfl
  obtain ⟨s,a⟩ := exists_isTranscendenceBasis L ℂ
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have b := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ a hc hC
  obtain ⟨e⟩ : Nonempty (Entry 4 ↪ s) := show #(Entry 4) ≤ #s from
    mk_le_aleph0.trans (hC.le.trans_eq b)
  let V := matrixOf (fun p => (e p).val)
  have h : AlgebraicIndependent L (flat V) := a.1.comp e e.injective
  refine ⟨V,?_,?_⟩
  · let : Algebra (FlowPole.constants d) L := (IntermediateField.inclusion c).toRingHom.toAlgebra
    let : IsScalarTower (FlowPole.constants d) L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact AlgebraicIndependent.restrictScalars (algebraMap (FlowPole.constants d) L).injective h
  intro i v
  let w (p : Entry 4) : L := ⟨_,m i p⟩
  have u : ∑ p, w p • flat V p = 0 := by
    change ∑ p : Entry 4, flat (W i) p * flat V p = 0
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simpa only [flat,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply] using v
  have q : w = 0 := funext (Fintype.linearIndependent_iff.mp h.linearIndependent w u)
  apply n i
  ext l r
  exact congrArg (fun f : Entry 4 → L => (f (l,r)).val) q

theorem half_free {d : Idx 4 → ℂ} (a : AlgebraicIndependent ℚ d) (u : Fin 8 → ℂ) :
    ∃ V, FreeRay d V ∧ ∀ o e t j, pairing
      (AlgBridge.projective d o (AlgBridge.phaseBit e) (AlgBridge.signBit t) (u j)) V ≠ 0 := by
  let W : Bool × Bool × Bool × Fin 8 → ComplexMat 4 := fun p =>
    AlgBridge.projective d p.1 (AlgBridge.phaseBit p.2.1) (AlgBridge.signBit p.2.2.1) (u p.2.2.2)
  have n (p) : W p ≠ 0 := (AlgBridge.projective_direction a (AlgBridge.sq_phase p.2.1)
    (AlgBridge.sq_sign p.2.2.1) p.1 (u p.2.2.2)).1.nz
  obtain ⟨V,h,b⟩ := free_avoid d W n
  exact ⟨V,h,fun o e t j => b (o,e,t,j)⟩

#print axioms half_free
end SP03.Series.Jet
end
