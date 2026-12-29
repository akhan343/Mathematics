module
public import FR11.Nilpotent

/-! # Nilpotent symmetries cannot occur with eleven rows -/
@[expose] public section
noncomputable section
namespace FR11.Rotation
open Module Fan
variable {m : ℕ} {A : Family ℝ 7 m} {T : Module.End ℝ (Vec 7)} {S : Module.End ℝ (Vec m)}

theorem scalar_pair (L : Vec m →ₗ[ℝ] ℝ) (S : Module.End ℝ (Vec m)) (v : Vec m)
    (hp : L (S v) ≠ 0) (hz : L (S (S v)) = 0) :
    Function.Surjective (L.prod (L.comp S)) := by
  rintro ⟨x,y⟩
  let a := y / L (S v)
  let b := (x - a * L v) / L (S v)
  refine ⟨a • v + b • S v,?_⟩
  apply Prod.ext
  · change L _ = x
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold b
    rw [div_mul_cancel₀ _ hp]
    ring
  · change L (S _) = y
    simp only [map_add,map_smul,smul_eq_mul,hz,mul_zero,add_zero,a,div_mul_cancel₀ _ hp]

theorem kernel_pair (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (P : Module.End ℝ (Vec 7)) (hP : finrank ℝ P.range = 1)
    (L : Vec m →ₗ[ℝ] ℝ) (S : Module.End ℝ (Vec m)) (z : Vec 7) (hz : P z ≠ 0)
    (hsu : Function.Surjective (L.prod (L.comp S)))
    (h₁ : ∀ x ∈ P.ker, ∀ y ∈ P.ker, L (B A x y) = 0)
    (h₂ : ∀ x, ∀ y ∈ P.ker, L (S (B A x y)) = 0) : 12 ≤ m := by
  let F := P.prod (L.comp (B A z))
  have dim : 5 ≤ finrank ℝ F.ker := by
    have he : F.ker = P.ker ⊓ (L.comp (B A z)).ker := by ext x; simp [F]
    rw [he]
    have H := Submodule.finrank_sup_add_finrank_inf_eq P.ker (L.comp (B A z)).ker
    have hsup := Submodule.finrank_le (P.ker ⊔ (L.comp (B A z)).ker)
    have hker := P.finrank_range_add_finrank_ker
    have hker' := (L.comp (B A z)).finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (L.comp (B A z)).range
    rw [Module.finrank_self] at hl
    rw [show finrank ℝ (Vec 7) = 7 by simp [Vec]] at hker hker' hsup
    omega
  let W := L.prod (L.comp S)
  have hc : ∀ x, ∀ y ∈ F.ker, B A x y ∈ W.ker := by
    intro x y hy
    have hy₁ : y ∈ P.ker := congrArg Prod.fst (LinearMap.mem_ker.mp hy)
    have hy₂ : L (B A z y) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hy)
    let u : P.range := ⟨P z,z,rfl⟩
    have hu : u ≠ 0 := fun h => hz (congrArg Subtype.val h)
    obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp hP ⟨P x,x,rfl⟩
    have hx : x - c • z ∈ P.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
      exact congrArg Subtype.val he.symm
    have hr' := h₁ _ hx _ hy₁
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hy₂,smul_zero,
      sub_zero] at hr'
    exact Prod.ext hr' (h₂ x y hy₁)
  have hb := subspace_bound hs hr (U := F.ker) (V := ⊤) le_top dim (by simp [Vec])
    (S := W.ker) (fun x _ y hy => hc x y hy) 1 rfl
  have he := W.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsu,finrank_top,finrank_prod,Module.finrank_self,
    show finrank ℝ (Vec m) = m by simp [Vec]] at he
  omega

end FR11.Rotation
