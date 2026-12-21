module
public import SP03.FourSplitAction

/-! The common character subspace, with multiplicities at nonfixed points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module
def sector (d : I₄ → ℂ) := LinearMap.range (fourier d)

theorem sector_iff (x : A d) :
    x ∈ sector d ↔ ∀ g, (op d g).flip x = chi g • x := by
  have E (g : Masks) : (op d g).flip x = chi g • x ↔ rep d g x = x := by
    have z : chi g * chi g = 1 := sign_square _
    change _ ↔ chi g • (op d g).flip x=x
    constructor
    · intro h; rw [h,smul_smul,z,one_smul]
    intro h
    calc
      _ = (chi g * chi g) • (op d g).flip x := by rw [z,one_smul]
      _ = _ := by rw [mul_smul,h]
  simp only [E]
  constructor
  · rintro ⟨y,rfl⟩ g
    rw [← mul_apply_eq_comp,rep_mul]
  intro h
  have t : fourier d x = (8:ℂ) • x := by
    simp only [fourier,LinearMap.sum_apply,h,Finset.sum_const,Finset.card_univ,
      show Fintype.card Masks = 8 by decide,← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  exact ⟨(8:ℂ)⁻¹ • x,by rw [map_smul,t,inv_smul_smul₀ (by norm_num : (8:ℂ) ≠ 0)]⟩

theorem sum_masks (t : Masks → ℂ) :
    ∑ g, t g = t 0 + t (1,1,1) + t (1,0,0) + t (0,1,0) + t (0,0,1) +
      t (0,1,1) + t (1,0,1) + t (1,1,0) := by
  have s (f : ZMod 2 → ℂ) : ∑ i, f i = f 0 + f 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0,1} by decide +kernel]
    simp
  simp only [Fintype.sum_prod_type,s,show (0:Masks)=(0,0,0) by rfl]
  abel

end SP03.Triple.FourSplit
end
