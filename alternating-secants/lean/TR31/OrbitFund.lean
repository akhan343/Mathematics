module
public import TR31.OrbitGroups

/-! # Adding independently movable lines to a recursively constructed space -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Stationary.Exterior
variable {p n x y z w t h u : ℕ}

lemma escape_line (U L : Space p n) (hl : finrank ℂ L = 1) (hu : finrank ℂ U < n.choose p) :
    ∃ g : Auto n, ¬ move g L ≤ U := by
  have hn : Nontrivial ↥L := Module.finrank_pos_iff.mp (show 0 < finrank ℂ L by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : ↥L)
  let c := coord ℂ p n
  have hx : c v ≠ 0 := fun hz => hv (Subtype.ext (c.map_eq_zero_iff.mp hz))
  obtain ⟨A,hA,h⟩ := escape (U.map c.toLinearMap)
    (by rw [c.finrank_map_eq,rows_card]; exact hu) (c v) hx
  have hi : Function.Injective A.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hA)
  let g := LinearEquiv.ofBijective A.mulVecLin ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨g,?_⟩
  intro hm
  apply h
  refine ⟨_,hm (Submodule.mem_map_of_mem v.property),?_⟩
  simp [action,c,g]; rfl

lemma free_lines (U L : Space p n) (hl : finrank ℂ L = 1) (hu : u ≤ finrank ℂ U)
    (ht : u+t ≤ n.choose p) :
    ∃ g : Fin t → Auto n, u+t ≤ finrank ℂ ↥(U ⊔ ⨆ i, move (g i) L) := by
  induction t with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    exact hu.trans (Submodule.finrank_mono le_sup_left)
  | succ t ih =>
    obtain ⟨g,hg⟩ := ih (by omega)
    let R := U ⊔ ⨆ i, move (g i) L
    suffices ∃ k, u+(t+1) ≤ finrank ℂ ↥(R ⊔ move k L) by
      obtain ⟨k,hk⟩ := this
      refine ⟨Fin.cons k g,hk.trans (Submodule.finrank_mono ?_)⟩
      refine sup_le (sup_le le_sup_left (le_trans ?_ le_sup_right)) (le_trans ?_ le_sup_right)
      · exact iSup_le fun i => le_iSup_of_le i.succ le_rfl
      · exact le_iSup_of_le 0 le_rfl
    change u+t ≤ finrank ℂ R at hg
    by_cases hr : u+(t+1) ≤ finrank ℂ R
    · exact ⟨LinearEquiv.refl _ _,hr.trans (Submodule.finrank_mono le_sup_left)⟩
    obtain ⟨k,hk⟩ := escape_line R L hl (by omega)
    have hkr : R < R ⊔ move k L := lt_of_le_not_ge le_sup_left (fun e => hk (le_sup_right.trans e))
    have ht := Submodule.finrank_lt_finrank_of_lt hkr
    exact ⟨k,by omega⟩

/-- Split the labels of identical stars, include blank labels, and add lines. -/
theorem fund {U S H L : Space p n} {w : ℕ}
    (hg : Good (three x (z+y) h U S H) u)
    (hl : finrank ℂ L = 1) (ht : u+t ≤ n.choose p) :
    Good (six x y z w t h U S S ⊥ L H) (u+t) := by
  obtain ⟨g,hg⟩ := hg
  obtain ⟨k,hk⟩ := free_lines _ L hl hg ht
  let j : Fin (z+y) ≃ Fin z ⊕ Fin y := Fintype.equivOfCardEq (by simp)
  let G := Sum.elim (fun i => g (.inl i))
    (Sum.elim (fun i => g (.inr (.inl (j.symm (.inr i)))))
    (Sum.elim (fun i => g (.inr (.inl (j.symm (.inl i)))))
    (Sum.elim (fun _ : Fin w => LinearEquiv.refl ℂ (Transfer.V n))
    (Sum.elim k (fun i => g (.inr (.inr i)))))))
  refine ⟨G,hk.trans (Submodule.finrank_mono (sup_le (iSup_le ?_) (iSup_le ?_)))⟩
  · rintro (i|i|i)
    · exact le_iSup_of_le (.inl i) le_rfl
    · obtain ⟨i,rfl⟩ := j.symm.surjective i
      cases i with
      | inl i => exact le_iSup_of_le (.inr (.inr (.inl i))) le_rfl
      | inr i => exact le_iSup_of_le (.inr (.inl i)) le_rfl
    · exact le_iSup_of_le (.inr (.inr (.inr (.inr (.inr i))))) le_rfl
  · intro i
    exact le_iSup_of_le (.inr (.inr (.inr (.inr (.inl i))))) le_rfl

#print axioms fund
end TR31.Orbit
