module
public import TR31.Transfer

/-!
# Transfer by a pair of tangent spaces

Reuse the three-frame notation with the first two entries equal.
In the two-plane seed the four mixed wedges lie in the intersection.
The same coordinate extensions transport this four-dimensional space.
-/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
variable {p n : ℕ}

structure Pair (x : Three (p+1) n) (U : Submodule ℂ (⋀[ℂ]^(p+1) (V n))) : Prop where
  le : p+1 ≤ n
  same : x 1 = x 0
  indep : ∀ i, LinearIndependent ℂ (x i)
  dim : finrank ℂ U = 4
  shared : ∀ v ∈ U, v ≠ 0 → Shared x v
  rad : finrank ℂ (radial x) = 2
  cof : finrank ℂ (cofactors x) = 2*(p+1)
  add : 2*(n-(p+1)) ≤ finrank ℂ (added x)
  tan : finrank ℂ (tangent x) + 4 = 2*((p+1)*(n-(p+1))+1)

namespace Pair
def tag (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

theorem radial_bound {x : Three p n} (hs : x 1 = x 0) :
    finrank ℂ (radial x) ≤ 2 := by
  let u (i : Fin 2) := ιMulti ℂ p (x (tag i))
  have he : radial x ≤ Submodule.span ℂ (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨0,congrArg (ιMulti ℂ p) hs.symm⟩
    · exact ⟨1,rfl⟩
  exact (Submodule.finrank_mono he).trans ((finrank_range_le_card u).trans_eq (Fintype.card_fin _))

theorem cofactor_bound {x : Three (p+1) n} (hs : x 1 = x 0) :
    finrank ℂ (cofactors x) ≤ 2*(p+1) := by
  let u (z : Fin 2 × Fin (p+1)) := ιMulti ℂ p (x (tag z.1) ∘ z.2.succAbove)
  have he : cofactors x ≤ Submodule.span ℂ (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.subset_span
    fin_cases i
    · exact ⟨(0,l),rfl⟩
    · exact ⟨(0,l),congrArg (fun a => ιMulti ℂ p (a ∘ l.succAbove)) hs.symm⟩
    · exact ⟨(1,l),rfl⟩
  exact (Submodule.finrank_mono he).trans ((finrank_range_le_card u).trans_eq (by simp))

theorem tan_bound {x : Three (p+1) n} (hs : x 1 = x 0)
    (hi : ∀ i, LinearIndependent ℂ (x i))
    {U : Submodule ℂ (⋀[ℂ]^(p+1) (V n))} (hr : ∀ v ∈ U, v ≠ 0 → Shared x v) :
    finrank ℂ (tangent x) + finrank ℂ U ≤ 2*((p+1)*(n-(p+1))+1) := by
  let T := fun i => wedgeTangent ℂ (x i)
  have ht (i) : finrank ℂ (T i) = (p+1)*(n-(p+1))+1 := by
    simp [T,wedgeTangent_finrank (by omega : 0 < p+1) (hi i)]
  have he : T 1 = T 0 := congrArg (wedgeTangent ℂ) hs
  have hb : (⨆ i : Fin 2, T i.castSucc) ≤ T 0 := by
    apply iSup_le; intro i
    fin_cases i
    · exact le_rfl
    · exact he.le
  have hm : U ≤ T 0 ⊓ T 2 := by
    intro v hv
    by_cases hz : v = 0
    · rw [hz]; exact Submodule.zero_mem _
    exact ⟨hb (hr v hv hz).2.1,(hr v hv hz).1⟩
  have hh : tangent x ≤ T 0 ⊔ T 2 := by
    apply iSup_le; intro i
    fin_cases i
    · exact le_sup_left
    · exact he.le.trans le_sup_left
    · exact le_sup_right
  refine (Nat.add_le_add (Submodule.finrank_mono hh) (Submodule.finrank_mono hm)).trans_eq ?_
  rw [Submodule.finrank_sup_add_finrank_inf_eq,ht,ht,two_mul]

variable {x : Three (p+1) n} {U : Submodule ℂ (⋀[ℂ]^(p+1) (V n))}

theorem extra_step (h : Pair x U) : Pair (extra x) (U.map (inside (p+1) n)) := by
  have hi : ∀ i, LinearIndependent ℂ (extra x i) :=
    fun i => (h.indep i).map' (inc n) (LinearMap.ker_eq_bot.mpr inc_inj)
  have hd : n+1-(p+1) = n-(p+1)+1 := by have := h.le; omega
  have hs : extra x 1 = extra x 0 := by simp [extra,h.same]
  have hm : finrank ℂ (U.map (inside (p+1) n)) = 4 :=
    (Submodule.equivMapOfInjective _ inside_inj U).finrank_eq.symm.trans h.dim
  have hr : ∀ v ∈ U.map (inside (p+1) n), v ≠ 0 → Shared (extra x) v := by
    rintro _ ⟨v,hv,rfl⟩ hz
    exact (h.shared v hv (fun he => hz (by rw [he,map_zero]))).to_extra
  refine ⟨h.le.trans (by omega),hs,hi,hm,hr,?_,?_,?_,?_⟩
  · rw [extra_radial,← (Submodule.equivMapOfInjective _ inside_inj _).finrank_eq,h.rad]
  · refine le_antisymm (cofactor_bound hs) ?_
    have hb := Submodule.finrank_mono (inside_cofactors x)
    rwa [← (Submodule.equivMapOfInjective _ inside_inj _).finrank_eq,h.cof] at hb
  · have hb := Submodule.finrank_mono (extra_added x)
    rw [sum_rank,h.rad] at hb
    rw [hd,mul_add,mul_one]
    exact (Nat.add_le_add h.add le_rfl).trans hb
  · have hu := tan_bound hs hi hr
    rw [hm] at hu
    refine le_antisymm hu ?_
    have hb := Submodule.finrank_mono (extra_tangent x)
    rw [sum_rank,h.cof] at hb
    rw [hd,mul_add (p+1),mul_one]
    have := h.tan
    omega

theorem common_step (h : Pair x U) : Pair (common x) (U.map (front (p+1) n)) := by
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
  have hs : common x 1 = common x 0 := by simp [common,h.same]
  have hm : finrank ℂ (U.map (front (p+1) n)) = 4 :=
    (Submodule.equivMapOfInjective _ front_inj U).finrank_eq.symm.trans h.dim
  have hr : ∀ v ∈ U.map (front (p+1) n), v ≠ 0 → Shared (common x) v := by
    rintro _ ⟨v,hv,rfl⟩ hz
    exact (h.shared v hv (fun he => hz (by rw [he,map_zero]))).to_common
  refine ⟨Nat.succ_le_succ h.le,hs,hi,hm,hr,?_,?_,?_,?_⟩
  · rw [common_radial,← (Submodule.equivMapOfInjective _ front_inj _).finrank_eq,h.rad]
  · refine le_antisymm (cofactor_bound hs) ?_
    have hb := Submodule.finrank_mono (common_cofactors x)
    rw [sum_rank,h.rad,h.cof] at hb
    omega
  · have hb := Submodule.finrank_mono (common_added x)
    rw [← (Submodule.equivMapOfInjective _ front_inj _).finrank_eq] at hb
    rw [hd]
    exact h.add.trans hb
  · have hu := tan_bound hs hi hr
    rw [hm] at hu
    refine le_antisymm hu ?_
    have hb := Submodule.finrank_mono (common_tangent x)
    rw [sum_rank] at hb
    rw [hd,add_mul (p+1),one_mul]
    have ht := h.tan
    have ha := h.add
    omega

end Pair
end TR31.Transfer
