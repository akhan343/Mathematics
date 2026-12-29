module
public import TR31.TransferRank

/-!
# The rank-one transfer

The common coordinate in the third frame alone moves towards the new
external coordinate. The difference of two tangent vectors is exactly
the displacement parameter times the additional normal direction.
-/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ}

def marker (n : ℕ) (t : ℂ) : V (n+2) := inc (n+1) (e n) + t • e (n+1)

/-- Only the first vector of the last frame varies with t. -/
def shift (x : Three p n) (t : ℂ) : Three (p+1) (n+2) := fun i =>
  Fin.cons (marker n (if i = 2 then t else 0)) (inc (n+1) ∘ inc n ∘ x i)

theorem shift_zero (x : Three p n) : shift x 0 = extra (common x) := by
  funext i a
  cases a using Fin.cases <;> simp [shift,extra,common,marker]

theorem shift_tail (x : Three p n) (t : ℂ) (i : Fin 3) :
    tail (n+1) ∘ shift x t i = common x i := by
  funext a
  by_cases hi : i = 2 <;> cases a using Fin.cases <;> simp [shift,common,marker,hi]

def motion (v : ⋀[ℂ]^p (V n)) (t : ℂ) : ⋀[ℂ]^(p+1) (V (n+2)) :=
  prepend p (n+2) (marker n t) (inside p (n+1) (inside p n v))

theorem difference (v : ⋀[ℂ]^p (V n)) (t : ℂ) :
    motion v t - motion v 0 = t • front p (n+1) (inside p n v) := by
  simp [motion,marker,front,map_add,map_smul]

theorem Shared.section_third {x : Three p n} {v} (h : Shared x v) (t : ℂ) :
    motion v t ∈ wedgeTangent ℂ (shift x t 2) := by
  have h₁ := map_tangent _ (Submodule.mem_map_of_mem h.1)
  have h₂ := map_tangent _ (Submodule.mem_map_of_mem h₁)
  exact prepend_tangent _ _ (Submodule.mem_map_of_mem h₂)

theorem Shared.section_pair {x : Three p n} {v} (h : Shared x v) (t : ℂ) :
    motion v 0 ∈ ⨆ i : Fin 2, wedgeTangent ℂ (shift x t i.castSucc) := by
  let g := (prepend p (n+2) (marker n 0)).comp
    ((inside p (n+1)).comp (inside p n))
  have hm : (⨆ i : Fin 2, wedgeTangent ℂ (x i.castSucc)).map g ≤
      ⨆ i : Fin 2, wedgeTangent ℂ (shift x t i.castSucc) := by
    rw [Submodule.map_iSup]
    apply iSup_mono
    intro i
    rintro _ ⟨a,ha,rfl⟩
    have h₁ := map_tangent _ (Submodule.mem_map_of_mem ha)
    have h₂ := map_tangent _ (Submodule.mem_map_of_mem h₁)
    have he : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
    rw [shift,ite_eq_right he]
    exact prepend_tangent _ _ (Submodule.mem_map_of_mem h₂)
  exact hm (Submodule.mem_map_of_mem h.2.1)

theorem Shared.transfer {x : Three p n} {v} (h : Shared x v) {t : ℂ} (ht : t ≠ 0) :
    front p (n+1) (inside p n v) ∈ tangent (shift x t) := by
  rw [← Submodule.smul_mem_iff _ ht, ← difference]
  apply Submodule.sub_mem
  · exact Submodule.mem_iSup_of_mem 2 (h.section_third t)
  · have hl : (⨆ i : Fin 2, wedgeTangent ℂ (shift x t i.castSucc)) ≤ tangent (shift x t) :=
      iSup_le fun i => le_iSup (fun j => wedgeTangent ℂ (shift x t j)) i.castSucc
    exact hl (h.section_pair t)

theorem projected (x : Three p n) (t : ℂ) :
    tangent (common x) ≤ (tangent (shift x t)).map (forget (p+1) (n+1)) := by
  apply iSup_le
  intro i
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,u⟩,rfl⟩
  let y := Function.update (shift x t i) l (inc (n+1) u)
  refine ⟨ιMulti ℂ _ y,Submodule.mem_iSup_of_mem i (Submodule.subset_span
    ⟨(l,inc (n+1) u),rfl⟩),?_⟩
  rw [forget,map_apply_ιMulti]
  apply congrArg (ιMulti ℂ (p+1))
  funext j
  by_cases hj : j = l
  · simp [hj,y]
  · simp only [y, Function.comp_apply, Function.update_of_ne hj]
    exact congrFun (shift_tail x t i) j

private theorem change_second (u : Fin p → V (n+2)) (t : ℂ) :
    ιMulti ℂ (p+2) (Fin.cons (e (n+1)) (Fin.cons (marker n t) u)) =
    ιMulti ℂ (p+2) (Fin.cons (e (n+1)) (Fin.cons (inc (n+1) (e n)) u)) := by
  have h : ιMulti ℂ (p+2) (Fin.cons (e (n+1)) (Fin.cons (e (n+1)) u)) = 0 :=
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := Fin.succ 0)
      rfl (Fin.succ_ne_zero _).symm
  simp only [← prepend_apply] at h ⊢
  rw [marker,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,h,
    smul_zero,add_zero]

theorem normal (x : Three p n) (t : ℂ) :
    (cofactors (common x)).map (front p (n+1)) ≤ tangent (shift x t) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,l⟩,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [front_apply]
  apply Submodule.mem_iSup_of_mem i
  have h : ιMulti ℂ (p+1) (Fin.cons (e (n+1)) (shift x t i ∘ l.succAbove)) ∈
      wedgeTangent ℂ (shift x t i) := by
    apply mem_wedgeTangent_of_almost _ _ 0
    intro j hj
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact Submodule.subset_span ⟨l.succAbove a,rfl⟩
  cases p with
  | zero =>
    have hl : l = 0 := by omega
    subst l
    rw [shift,Fin.succAbove_zero,Fin.cons_comp_succ] at h
    exact h
  | succ p =>
    cases l using Fin.cases with
    | zero =>
      rw [shift,Fin.succAbove_zero,Fin.cons_comp_succ] at h
      exact h
    | succ l =>
      rw [shift,Fin.cons_comp_succ_succAbove,change_second] at h
      convert h using 1 <;> try rfl
      apply congrArg (ιMulti ℂ (p+2))
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases <;> simp [common,Fin.removeNth]

theorem Shared.normal_augmented {x : Three p n} {v} (h : Shared x v) {t : ℂ} (ht : t ≠ 0) :
    (augmented (common x) (inside p n v)).map (front p (n+1)) ≤ tangent (shift x t) := by
  rw [augmented,Submodule.map_sup]
  refine sup_le (normal x t) ?_
  rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
  exact h.transfer ht

#print axioms difference
#print axioms Shared.transfer
end TR31.Transfer
