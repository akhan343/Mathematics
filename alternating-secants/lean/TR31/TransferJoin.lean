module
public import TR31.Transfer

/-! Combining a first projected family and a second family in the projection kernel. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ}

theorem projection_lower
    (S : Submodule ℂ (⋀[ℂ]^(p+1) (V (n+1))))
    (A : Submodule ℂ (⋀[ℂ]^(p+1) (V n))) (B : Submodule ℂ (⋀[ℂ]^p (V n)))
    (ha : A ≤ S.map (forget (p+1) n)) (hb : B.map (front p n) ≤ S) :
    finrank ℂ A + finrank ℂ B ≤ finrank ℂ S := by
  have hbk : B.map (front p n) ≤ S ⊓ LinearMap.ker (forget (p+1) n) := by
    refine le_inf hb ?_
    rintro _ ⟨y,_,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun forget_front y)
  rw [← projection_rank S (forget (p+1) n),
    (Submodule.equivMapOfInjective _ front_inj B).finrank_eq]
  exact Nat.add_le_add (Submodule.finrank_mono ha) (Submodule.finrank_mono hbk)

theorem projected_of_inside
    {S : Submodule ℂ (⋀[ℂ]^p (V (n+1)))} {A : Submodule ℂ (⋀[ℂ]^p (V n))}
    (ha : A.map (inside p n) ≤ S) : A ≤ S.map (forget p n) := by
  intro a ha'
  exact ⟨_,ha (Submodule.mem_map_of_mem ha'),LinearMap.congr_fun forget_inside a⟩

theorem combine {ι : Type}
    (S : ι → Submodule ℂ (⋀[ℂ]^(p+1) (V (n+1))))
    (A : ι → Submodule ℂ (⋀[ℂ]^(p+1) (V n))) (B : ι → Submodule ℂ (⋀[ℂ]^p (V n)))
    (ha : ∀ i, A i ≤ (S i).map (forget (p+1) n)) (hb : ∀ i, (B i).map (front p n) ≤ S i) :
    finrank ℂ ↥(⨆ i, A i) + finrank ℂ ↥(⨆ i, B i) ≤ finrank ℂ ↥(⨆ i, S i) := by
  apply projection_lower
  · rw [Submodule.map_iSup]
    exact iSup_mono ha
  · rw [Submodule.map_iSup]
    exact iSup_mono hb

theorem cut_extra (x : Three (p+1) n) :
    tangent x ≤ (tangent (extra x)).map (forget (p+1) n) ∧
    (cofactors x).map (front p n) ≤ tangent (extra x) :=
  ⟨projected_of_inside (le_sup_left.trans (extra_tangent x)),le_sup_right.trans (extra_tangent x)⟩

theorem cut_common (x : Three p n) :
    added x ≤ (tangent (common x)).map (forget (p+1) n) ∧
    (tangent x).map (front p n) ≤ tangent (common x) :=
  ⟨projected_of_inside (le_sup_left.trans (common_tangent x)),le_sup_right.trans (common_tangent x)⟩

theorem cut_shift {x : Three p n} {v} (h : Shared x v) {t : ℂ} (ht : t ≠ 0) :
    tangent (common x) ≤ (tangent (shift x t)).map (forget (p+1) (n+1)) ∧
    (augmented (common x) (inside p n v)).map (front p (n+1)) ≤ tangent (shift x t) :=
  ⟨projected _ _, h.normal_augmented ht⟩

#print axioms projection_lower
#print axioms combine
end TR31.Transfer
