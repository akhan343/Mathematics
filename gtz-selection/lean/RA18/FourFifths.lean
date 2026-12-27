module
public import RA18.ApplyTrace
public import RA18.Bernstein
public import RA18.Higher
@[expose] public section

/-! The four-fifths bound, with the polynomial and trace certificates discharged. -/
open Matrix Finset
noncomputable section
namespace RA18

theorem four_fifths : Three.SixAt 0.8 := Adapt.reduction Adapt.poly_pos

theorem weighted_four_fifths {ι : Type} [Fintype ι] (A : Frame ι 3)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 4/5) : Weighted A w :=
  Three.weightedAt four_fifths (by norm_num) A w hw (by norm_num at *; exact hs)

theorem rank_three {n r : ℕ} (hr : r ≤ n) (hb : r = 3 ∨ n = r + 3)
    (U : Frame (Fin n) r) (ho : ortho U) :
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤ (5/4)*(n:ℝ) * (y ⬝ᵥ y) := by
  rw [show (5/4)*(n:ℝ) = (n:ℝ)/0.8 by ring]
  exact (Higher.start four_fifths (by norm_num)).inverse (by norm_num) (by omega) hr hb U ho

#print axioms four_fifths
#print axioms weighted_four_fifths
#print axioms rank_three
end RA18
