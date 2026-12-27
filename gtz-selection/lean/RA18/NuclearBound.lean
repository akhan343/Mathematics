module
public import RA18.Nuclear
public import RA18.Radial
@[expose] public section
/-! Every interpolation chart must carry nuclear mass at all scales
when no row basis has a small inverse. -/
open Real Matrix Finset
noncomputable section
namespace RA18.Radial

theorem nuclear_bound {n r : ℕ} (U : Frame (Fin n) r) (ho : ortho U)
    (e : Fin r ↪ Fin n) (he : (rows U e).det ≠ 0) (D : ℝ) (hD : 0 < D)
    (hbad : ∀ f : Fin r ↪ Fin n, (rows U f).det ≠ 0 →
      ∃ y, y ≠ 0 ∧ (D+1) * (y ⬝ᵥ y) ≤ ((rows U f)⁻¹ *ᵥ y) ⬝ᵥ ((rows U f)⁻¹ *ᵥ y))
    (L : ℕ) (hL : 3 * (n:ℝ) * ((L-1:ℕ):ℝ) ≤ D) (hpos : 1 ≤ L) :
    Real.sqrt (D/2) * log 2 * log L ≤
      2 * π * spectralSum (outsideGram U e) (outsideGram_psd U e) :=
  nuclear _ (outsideGram_psd U e) D hD L hpos (radial U ho e he D hD hbad L hL)

#print axioms nuclear_bound
end RA18.Radial
