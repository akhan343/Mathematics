module
public import SP03.DiagSectorTrace

/-! Only the singular-supported algebra enters the residual character dimension. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

namespace Part
variable (T : Part d)

theorem project_square : project T * project T=(8:ℂ) • project T := by
  ext x : 1
  apply Subtype.ext
  change (project T (project T x)).val=(8:ℂ) • (project T x).val
  rw [project_val,project_val]
  exact DFunLike.congr_fun (square d) x.val

theorem project_range :
    (project T).range.map (T.space).subtype=sector d ⊓ T.space := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨⟨x.val,(project_val T x).symm⟩,(project T x).property⟩
  intro x h
  obtain ⟨y,z⟩ := (show x ∈ (fourier d).range from h.1)
  have e : fourier d x=(8:ℂ) • x := by
    rw [← z]
    exact DFunLike.congr_fun (square d) y
  refine ⟨⟨x,h.2⟩,⟨(8:ℂ)⁻¹ • (⟨x,h.2⟩ : T.space),?_⟩,rfl⟩
  apply Subtype.ext
  rw [map_smul]
  change (8:ℂ)⁻¹ • ((project T ⟨x,h.2⟩).val) = x
  rw [project_val,e,inv_smul_smul₀ (by norm_num : (8:ℂ)≠0)]

theorem eight (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (T.space) = 8 * finrank ℂ (sector d ⊓ T.space : Submodule ℂ (A d)) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  have t := trace_project T v f
  rw [TauCeti.LinearMap.trace_eq_mul_finrank_range (project_square T)] at t
  rw [← project_range T,Submodule.finrank_map_subtype_eq]
  exact_mod_cast t.symm

theorem parity (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (sector d ⊓ T.space : Submodule ℂ (A d)) =
      2 * finrank ℂ (minus d ⊓ T.space : Submodule ℂ (A d)) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  let P := plus d ⊓ T.space
  let Q := minus d ⊓ T.space
  obtain ⟨t⟩ := twist_exists v
  have k : finrank ℂ P=finrank ℂ Q := by
    apply le_antisymm
    · apply t.rank_le
      intro x r
      obtain ⟨h,y⟩ := mem_plus.mp r.1
      exact ⟨mem_minus.mpr ⟨t.keeps h,by rw [t.reverses h,y]⟩,T.swap t r.2⟩
    apply t.rank_le
    intro x r
    obtain ⟨h,y⟩ := mem_minus.mp r.1
    exact ⟨mem_plus.mpr ⟨t.keeps h,by rw [t.reverses h,y,map_neg,neg_neg]⟩,T.swap t r.2⟩
  have a : P ⊓ Q=⊥ := eq_bot_iff.mpr
    ((inf_le_inf inf_le_left inf_le_left).trans (parity_inf d).le)
  have b : P ⊔ Q=sector d ⊓ T.space := by
    apply le_antisymm (sup_le (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_left le_rfl))
    intro x h
    have y := tau_sector h.1
    have p : x + tau d x ∈ P :=
      ⟨mem_plus.mpr ⟨(sector d).add_mem h.1 y,by rw [map_add,tau2,add_comm]⟩,
       (T.space).add_mem h.2 (T.tr h.2)⟩
    have q : x - tau d x ∈ Q :=
      ⟨mem_minus.mpr ⟨(sector d).sub_mem h.1 y,by rw [map_sub,tau2,neg_sub]⟩,
       (T.space).sub_mem h.2 (T.tr h.2)⟩
    have u : (2:ℂ) • x ∈ P ⊔ Q := by
      rw [two_smul]
      exact Submodule.mem_sup.mpr ⟨_,p,_,q,by abel⟩
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
      (P ⊔ Q).smul_mem (2:ℂ)⁻¹ u
  have e := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rwa [b,a,finrank_bot,add_zero,k,← two_mul] at e

end Part

end SP03.Triple.FourSplit.Diagonal
end
