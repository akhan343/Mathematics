module
public import RA18.Price
public import RA18.ThreeBridge
@[expose] public section

/-! Unconditional quantitative theorems for rank and corank three. -/
open Matrix Finset
noncomputable section
namespace RA18

theorem weighted_three {ι : Type} [Fintype ι] (A : Frame ι 3)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 39/50) : Weighted A w :=
  Three.weighted Three.six_selection A w hw (by norm_num at *; exact hs)

theorem weighted_cothree {ι : Type} [Fintype ι] {r : ℕ} (A : Frame ι r)
    (hsize : Fintype.card ι = r + 3)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 39/50) : Weighted A w :=
  Three.corank Three.six_selection A hsize w hw (by norm_num at *; exact hs)

theorem rank_three_bound {n r : ℕ} (hr : r ≤ n) (hb : r = 3 ∨ n = r + 3)
    (U : Frame (Fin n) r) (ho : ortho U) :
    ∃ e : Fin r ↪ Fin n, ∀ x, x ⬝ᵥ x ≤ (50/39)*(n:ℝ) *
      ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) :=
  Three.bound Three.six_selection hr hb U ho

theorem rank_three_inverse {n r : ℕ} (hr : r ≤ n) (hb : r = 3 ∨ n = r + 3)
    (U : Frame (Fin n) r) (ho : ortho U) :
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤ (50/39)*(n:ℝ) * (y ⬝ᵥ y) := by
  obtain ⟨e,he⟩ := rank_three_bound hr hb U ho
  let B := rows U e
  have hd : B.det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hh⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize he x
    change B *ᵥ x = 0 at hh
    change x ⬝ᵥ x ≤ _ * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) at he
    rw [hh,zero_dotProduct,mul_zero] at he
    exact (self_pos hx).not_ge he
  refine ⟨e,hd,fun y => ?_⟩
  simpa only [B,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using he (B⁻¹ *ᵥ y)

#print axioms weighted_three
#print axioms weighted_cothree
#print axioms rank_three_bound
#print axioms rank_three_inverse
end RA18
