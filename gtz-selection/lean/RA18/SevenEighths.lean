module
public import RA18.SampleSelection
public import RA18.Fourth
@[expose] public section
/-! Selection at mass 7/8 in rank or corank three. -/

open Matrix Finset
noncomputable section
namespace RA18

theorem seven_eighths : Higher.Both 3 (7/8) :=
  Fourth.from_moments (by norm_num) (fun A d hd hs hb => Fourth.positive A d hd hs hb)

theorem weighted_seven_eighths {ι : Type} [Fintype ι] (A : Frame ι 3)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 7/8) : Weighted A w :=
  seven_eighths.1 A w hw hs

theorem rank_three_seven_eighths {n r : ℕ} (hr : r ≤ n) (hb : r = 3 ∨ n = r + 3)
    (U : Frame (Fin n) r) (ho : ortho U) :
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤ (8/7)*(n:ℝ) * (y ⬝ᵥ y) := by
  rw [show (8/7)*(n:ℝ) = (n:ℝ)/(7/8) by ring]
  exact seven_eighths.inverse (by norm_num) (by omega) hr hb U ho

#print axioms seven_eighths
#print axioms weighted_seven_eighths
#print axioms rank_three_seven_eighths
end RA18
