module
public import SP03.FlowPoleSeven

/-! A finite coefficient field for the normal forms of the pole problem. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

abbrev CoefficientIndex := I ⊕ (Kind ⊕ Fin 3) × Entry 4

def fixedValue (d : I → ℂ) : CoefficientIndex → ℂ
  | .inl i => d i
  | .inr (.inl i,p) => flat (standard d i) p
  | .inr (.inr i,p) => flat (![AlgBridge.family d Complex.I 1 (-1) Complex.I 0,
      AlgBridge.family d Complex.I 1 0 0 1,AlgBridge.family d Complex.I 1 1 Complex.I 0] i) p

def constants (d : I → ℂ) := IntermediateField.adjoin ℚ (Set.range (fixedValue d))

def FreeRay (d : I → ℂ) (V : M) := AlgebraicIndependent (constants d) (flat V)

theorem on_constants (f : ℂ ≃ₐ[constants d] ℂ) (i : CoefficientIndex) :
    f (fixedValue d i) = fixedValue d i :=
  f.commutes ⟨fixedValue d i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)⟩

theorem fix_standard (f : ℂ ≃ₐ[constants d] ℂ) (i : Kind) :
    f.toRingEquiv.mapMatrix (standard d i) = standard d i :=
  Matrix.ext fun x y => on_constants f (.inr (.inl i,(x,y)))

open Cardinal in
theorem free_exists (d : I → ℂ) : ∃ V, FreeRay d V := by
  have hc : #(constants d) ≤ ℵ₀ := by
    apply (IntermediateField.cardinalMk_adjoin_le ℚ (Set.range (fixedValue d))).trans
    exact sup_le (sup_le mk_le_aleph0 (mk_range_le.trans mk_le_aleph0)) le_rfl
  obtain ⟨s,a⟩ := exists_isTranscendenceBasis (constants d) ℂ
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have b := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ a hc hC
  obtain ⟨e⟩ : Nonempty (Entry 4 ↪ s) := show #(Entry 4) ≤ #s from
    mk_le_aleph0.trans (hC.le.trans_eq b)
  exact ⟨matrixOf (fun i => (e i).val),a.1.comp e e.injective⟩

theorem FreeRay.joint (h : FreeRay d V) (a : AlgebraicIndependent ℚ d) :
    AlgebraicIndependent ℚ (Sum.elim d (flat V)) := by
  have c : Set.range d ⊆ Set.range (algebraMap (constants d) ℂ) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (.inl i))⟩,rfl⟩
  have e := a.sumElim_of_tower c (show AlgebraicIndependent (constants d) (flat V) from h)
  have eq : Sum.elim d (flat V) = Sum.elim (flat V) d ∘ (Equiv.sumComm I (Entry 4)) :=
    funext fun i => by cases i <;> rfl
  rw [eq]
  exact e.comp _ (Equiv.sumComm I (Entry 4)).injective

theorem FreeRay.clear (h : FreeRay d V) (a : AlgebraicIndependent ℚ d) : Clear d V :=
  fun p => ⟨top_ne (h.joint a) (AlgBridge.sq_phase p.2.1) (AlgBridge.sq_sign p.2.2) p.1,
    discr_ne (h.joint a) (AlgBridge.sq_phase p.2.1) (AlgBridge.sq_sign p.2.2) p.1⟩

end SP03.Series.DiagPhase.FlowPole
end
