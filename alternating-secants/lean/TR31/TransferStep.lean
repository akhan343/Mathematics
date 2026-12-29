module
public import TR31.TransferLinear

/-! Adjoining an external coordinate or a common coordinate to the three frames. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ}

def extra (x : Three p n) : Three p (n+1) := fun i => inc n ∘ x i

def common (x : Three p n) : Three (p+1) (n+1) := fun i => Fin.cons (e n) (inc n ∘ x i)

theorem map_tangent (u : Fin p → V n) :
    (wedgeTangent ℂ u).map (inside p n) ≤ wedgeTangent ℂ (inc n ∘ u) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,y⟩,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [inside_apply]
  apply Submodule.subset_span
  refine ⟨(l,inc n y),?_⟩
  apply congrArg (ιMulti ℂ p)
  funext j
  by_cases h : j = l <;> simp [h]

theorem prepend_tangent (u : Fin p → V n) (a : V n) :
    (wedgeTangent ℂ u).map (prepend p n a) ≤ wedgeTangent ℂ (Fin.cons a u) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,y⟩,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [prepend_apply, Fin.cons_update]
  exact Submodule.subset_span ⟨(l.succ,y),rfl⟩

theorem front_tangent (u : Fin p → V n) :
    (wedgeTangent ℂ u).map (front p n) ≤ wedgeTangent ℂ (Fin.cons (e n) (inc n ∘ u)) := by
  rintro _ ⟨a,ha,rfl⟩
  exact prepend_tangent _ _ (Submodule.mem_map_of_mem (map_tangent u (Submodule.mem_map_of_mem ha)))

theorem extra_radial (x : Three p n) :
    radial (extra x) = (radial x).map (inside p n) := by
  unfold radial
  rw [Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,inside_apply,extra]

theorem common_radial (x : Three p n) :
    radial (common x) = (radial x).map (front p n) := by
  unfold radial
  rw [Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,front_apply,common]

theorem Shared.to_extra {x : Three p n} {v} (h : Shared x v) :
    Shared (extra x) (inside p n v) := by
  refine ⟨map_tangent _ (Submodule.mem_map_of_mem h.1),?_,?_⟩
  · have hm : (⨆ i : Fin 2, wedgeTangent ℂ (x i.castSucc)).map (inside p n) ≤
        ⨆ i : Fin 2, wedgeTangent ℂ (extra x i.castSucc) := by
      rw [Submodule.map_iSup]
      exact iSup_mono fun i => map_tangent _
    exact hm (Submodule.mem_map_of_mem h.2.1)
  · rw [extra_radial]
    rintro ⟨a,ha,he⟩
    exact h.2.2 (inside_inj he ▸ ha)

theorem Shared.to_common {x : Three p n} {v} (h : Shared x v) :
    Shared (common x) (front p n v) := by
  refine ⟨front_tangent _ (Submodule.mem_map_of_mem h.1),?_,?_⟩
  · have hm : (⨆ i : Fin 2, wedgeTangent ℂ (x i.castSucc)).map (front p n) ≤
        ⨆ i : Fin 2, wedgeTangent ℂ (common x i.castSucc) := by
      rw [Submodule.map_iSup]
      exact iSup_mono fun i => front_tangent _
    exact hm (Submodule.mem_map_of_mem h.2.1)
  · rw [common_radial]
    rintro ⟨a,ha,he⟩
    exact h.2.2 (front_inj he ▸ ha)

theorem inside_cofactors (x : Three (p+1) n) :
    (cofactors x).map (inside p n) ≤ cofactors (extra x) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [inside_apply]
  exact Submodule.subset_span ⟨z,rfl⟩

theorem common_cofactors (x : Three (p+1) n) :
    (radial x).map (inside (p+1) n) ⊔ (cofactors x).map (front p n) ≤
      cofactors (common x) := by
  apply sup_le
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [inside_apply]
    apply Submodule.subset_span
    refine ⟨(i,0),?_⟩
    change ιMulti ℂ _ (Fin.cons (e n) (inc n ∘ x i) ∘ (0 : Fin (p+2)).succAbove) = _
    rw [Fin.succAbove_zero,Fin.cons_comp_succ]
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [front_apply]
    apply Submodule.subset_span
    refine ⟨(i,l.succ),?_⟩
    change ιMulti ℂ _ (Fin.cons (e n) (inc n ∘ x i) ∘ l.succ.succAbove) = _
    rw [Fin.cons_comp_succ_succAbove]
    rfl

theorem extra_tangent (x : Three (p+1) n) :
    (tangent x).map (inside (p+1) n) ⊔ (cofactors x).map (front p n) ≤
      tangent (extra x) := by
  apply sup_le
  · rw [tangent,Submodule.map_iSup]
    exact iSup_mono fun i => map_tangent _
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [front_apply]
    apply Submodule.mem_iSup_of_mem i
    apply mem_wedgeTangent_of_almost _ _ 0
    intro j hj
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact Submodule.subset_span ⟨l.succAbove a,rfl⟩

theorem common_tangent (x : Three p n) :
    (added x).map (inside (p+1) n) ⊔ (tangent x).map (front p n) ≤
      tangent (common x) := by
  apply sup_le
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,u⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [inside_apply]
    apply Submodule.mem_iSup_of_mem i
    apply Submodule.subset_span
    refine ⟨(0,inc n u),?_⟩
    apply congrArg (ιMulti ℂ (p+1))
    funext j
    cases j using Fin.cases <;> simp [common]
  · rw [tangent,Submodule.map_iSup]
    exact iSup_mono fun i => front_tangent _

theorem extra_added (x : Three p n) :
    (added x).map (inside (p+1) n) ⊔ (radial x).map (front p n) ≤ added (extra x) := by
  apply sup_le
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,u⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [inside_apply]
    apply Submodule.subset_span
    refine ⟨(i,inc n u),?_⟩
    apply congrArg (ιMulti ℂ (p+1))
    funext j
    cases j using Fin.cases <;> rfl
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [front_apply]
    exact Submodule.subset_span ⟨(i,e n),rfl⟩

theorem common_added (x : Three p n) :
    (added x).map (front (p+1) n) ≤ added (common x) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,u⟩,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [front_apply]
  let z : Fin (p+2) → V (n+1) := Fin.cons (inc n u) (common x i)
  have hv : ιMulti ℂ _ z ∈ added (common x) := Submodule.subset_span ⟨(i,inc n u),rfl⟩
  have he : Fin.cons (e n) (inc n ∘ Fin.cons u (x i)) = z ∘ Equiv.swap 0 (Fin.succ 0) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [z,common]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [z,common]
      | succ a =>
        rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun he => Fin.succ_ne_zero a (Fin.succ_injective _ he))]
        rfl
  rw [he,AlternatingMap.map_swap _ _ (Fin.succ_ne_zero _).symm]
  exact Submodule.neg_mem _ hv

end TR31.Transfer
