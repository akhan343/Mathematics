module
public import TR31.TransferStep

/-! Rank counts for the triple and the additional cofactor direction. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ} {x : Three (p+1) n} {v : ⋀[ℂ]^(p+1) (V n)}

theorem Good.extra_step (h : Good x v) : Good (extra x) (inside (p+1) n v) := by
  have hi : ∀ i, LinearIndependent ℂ (extra x i) :=
    fun i => (h.indep i).map' (inc n) (LinearMap.ker_eq_bot.mpr inc_inj)
  have hd : n+1-(p+1) = n-(p+1)+1 := by have := h.le; omega
  refine ⟨h.le.trans (by omega),hi,h.shared.to_extra,?_,?_,?_,?_⟩
  · rw [extra_radial,← (Submodule.equivMapOfInjective _ inside_inj _).finrank_eq,h.rad]
  · refine le_antisymm (cof_le _) ?_
    have hb := Submodule.finrank_mono (inside_cofactors x)
    rwa [← (Submodule.equivMapOfInjective _ inside_inj _).finrank_eq,h.cof] at hb
  · have hb := Submodule.finrank_mono (extra_added x)
    rw [sum_rank,h.rad] at hb
    rw [hd,mul_add,mul_one]
    exact (Nat.add_le_add h.add le_rfl).trans hb
  · refine le_antisymm (h.shared.to_extra.tan_le hi) ?_
    have hb := Submodule.finrank_mono (extra_tangent x)
    rw [sum_rank,h.cof] at hb
    rw [hd,mul_add (p+1),mul_one]
    have := h.tan
    omega

theorem Good.common_step (h : Good x v) : Good (common x) (front (p+1) n v) := by
  have hi : ∀ i, LinearIndependent ℂ (common x i) := by
    intro i
    apply ((h.indep i).map' (inc n) (LinearMap.ker_eq_bot.mpr inc_inj)).finCons
    have hz : Submodule.span ℂ (Set.range (inc n ∘ x i)) ≤
        LinearMap.ker (LinearMap.proj (0 : Fin (n+1)) : V (n+1) →ₗ[ℂ] ℂ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr rfl
    intro he
    exact one_ne_zero (LinearMap.mem_ker.mp (hz he))
  have hd : n+1-(p+2) = n-(p+1) := by omega
  refine ⟨Nat.succ_le_succ h.le,hi,h.shared.to_common,?_,?_,?_,?_⟩
  · rw [common_radial,← (Submodule.equivMapOfInjective _ front_inj _).finrank_eq,h.rad]
  · refine le_antisymm (cof_le _) ?_
    have hb := Submodule.finrank_mono (common_cofactors x)
    rw [sum_rank,h.rad,h.cof] at hb
    omega
  · have hb := Submodule.finrank_mono (common_added x)
    rw [← (Submodule.equivMapOfInjective _ front_inj _).finrank_eq] at hb
    rw [hd]
    exact h.add.trans hb
  · refine le_antisymm (h.shared.to_common.tan_le hi) ?_
    have hb := Submodule.finrank_mono (common_tangent x)
    rw [sum_rank] at hb
    rw [hd,add_mul (p+1),one_mul]
    have ht := h.tan
    have ha := h.add
    omega

theorem Good.cofactors_eq (h : Good x v) :
    cofactors (common x) =
    (radial x).map (inside (p+1) n) ⊔ (cofactors x).map (front p n) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (common_cofactors x)
  rw [sum_rank,h.rad,h.cof,h.common_step.cof]
  omega

theorem Good.outside (h : Good x v) :
    inside (p+1) n v ∉ cofactors (common x) := by
  rw [h.cofactors_eq]
  intro hx
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,_,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  have hp := congrArg (forget (p+1) n) he
  rw [map_add,← LinearMap.comp_apply,forget_inside,← LinearMap.comp_apply,forget_front,
    ← LinearMap.comp_apply,forget_inside,LinearMap.id_apply,LinearMap.id_apply,
    LinearMap.zero_apply,add_zero] at hp
  exact h.shared.2.2 (hp ▸ ha)

theorem plus_one {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {P : Submodule ℂ W} {u : W} (h : u ∉ P) :
    finrank ℂ ↥(P ⊔ Submodule.span ℂ {u}) = finrank ℂ P + 1 := by
  have hu : u ≠ 0 := fun e => h (e.symm ▸ P.zero_mem)
  have he := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span ℂ {u})
  rw [(Submodule.disjoint_span_singleton_of_notMem h).eq_bot,finrank_span_singleton hu] at he
  simpa using he

def augmented (x : Three (p+1) n) (w : ⋀[ℂ]^p (V n)) :=
  cofactors x ⊔ Submodule.span ℂ {w}

theorem Good.augmentation (h : Good x v) :
    finrank ℂ (augmented (common x) (inside (p+1) n v)) = 3*(p+2)+1 := by
  unfold augmented
  rw [plus_one h.outside,h.common_step.cof]

/-- Start from the complementary four-planes and their diagonal, then enlarge
the ambient space with unused coordinates and the frames with common ones. -/
theorem exists_good (k q : ℕ) (hk : 3 ≤ k) (hq : 4 ≤ q) :
    ∃ (x : Three (k+1) (k+1+q)) (v : ⋀[ℂ]^(k+1) (V (k+1+q))), Good x v := by
  induction k, hk using Nat.le_induction with
  | base =>
    induction q, hq using Nat.le_induction with
    | base => exact ⟨base,relation,base_good⟩
    | succ q _ ih =>
      obtain ⟨x,v,h⟩ := ih
      exact ⟨_,_,h.extra_step⟩
  | succ k _ ih =>
    rw [show k+1+1+q=k+1+q+1 by omega]
    obtain ⟨x,v,h⟩ := ih
    exact ⟨_,_,h.common_step⟩

#print axioms Good.augmentation
#print axioms exists_good
end TR31.Transfer
