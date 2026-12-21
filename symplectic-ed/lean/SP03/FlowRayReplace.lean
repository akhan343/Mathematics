module
public import SP03.FlowRayField

/-! A transcendental extra coordinate can replace any entry of a free direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2400000

def enlarge (d : I → ℂ) (V : M) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (Sum.elim (fixedValue d) (flat V)))

theorem constants_le_enlarge (d : I → ℂ) (V : M) : constants d ≤ enlarge d V := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact IntermediateField.subset_adjoin ℚ (Set.range (Sum.elim (fixedValue d) (flat V)))
    ⟨Sum.inl i,rfl⟩

theorem entry_mem_enlarge (d : I → ℂ) (V : M) (p : Entry 4) : flat V p ∈ enlarge d V :=
  IntermediateField.subset_adjoin ℚ (Set.range (Sum.elim (fixedValue d) (flat V)))
    ⟨Sum.inr p,rfl⟩

open Cardinal in
theorem enlarge_countable (d : I → ℂ) (V : M) : Countable (enlarge d V) := by
  apply mk_le_aleph0_iff.mp
  apply (IntermediateField.cardinalMk_adjoin_le ℚ (Set.range (Sum.elim (fixedValue d) (flat V)))).trans
  exact sup_le (sup_le mk_le_aleph0 (mk_range_le.trans mk_le_aleph0)) le_rfl

variable {d : I → ℂ} {V : M} {z : ℂ}

theorem extend_free (h : FreeRay d V) (tz : Transcendental (enlarge d V) z) :
    AlgebraicIndependent (constants d) (Sum.elim (fun _ : Unit => z) (flat V)) := by
  let e := IntermediateField.inclusion (constants_le_enlarge d V)
  let : Algebra (constants d) (enlarge d V) := e.toRingHom.toAlgebra
  let : IsScalarTower (constants d) (enlarge d V) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : Set.range (flat V) ⊆ Set.range (algebraMap (enlarge d V) ℂ) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,entry_mem_enlarge d V i⟩,rfl⟩
  have b : AlgebraicIndependent (enlarge d V) (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr tz
  exact (show AlgebraicIndependent (constants d) (flat V) from h).sumElim_of_tower a b

theorem replace_free (h : FreeRay d V) (p : Entry 4) (tz : Transcendental (enlarge d V) z) :
    FreeRay d (matrixOf (Function.update (flat V) p z)) := by
  let g : Entry 4 → Unit ⊕ Entry 4 := fun i => if i=p then .inl () else .inr i
  have a : Function.Injective g := by
    intro i j k
    by_cases u : i=p <;> by_cases v : j=p <;> simp [g,u,v] at k ⊢
    exact k
  change AlgebraicIndependent (constants d) (Function.update (flat V) p z)
  have e : Function.update (flat V) p z = Sum.elim (fun _ : Unit => z) (flat V) ∘ g := by
    funext i
    by_cases u : i=p <;> simp [Function.update,g,u]
  rw [e]
  exact (extend_free h tz).comp g a

#print axioms enlarge_countable
#print axioms replace_free

end SP03.Series.DiagPhase.FlowPole
end
