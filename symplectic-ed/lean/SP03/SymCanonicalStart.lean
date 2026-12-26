module
public import SP03.SymCanonicalEdge

/-! The verified list of 400 quadratic words avoids the pivot.
The first pass in degree three needs data at nonzero letters only. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary.Tail
open Matrix MvPolynomial SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Macaulay.Steps.Canonical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem links_nz (j : Fin 400) : (links j).1 ≠ 0 := by
  have h : all 400 (fun l => decide ((row Tables.cols (128+l) / 32) % 32 ≠ 0)) = true := by
    decide +kernel
  have e := of_decide_eq_true (each h _ j.isLt)
  exact fun v => e (congrArg Fin.val v)

theorem cubic_table (p : Bool) {z : ℕ} {slots : Fin z → Slot 400} {R : Coeff 400 z F}
    (sw : ∀ i j, i ≠ 0 → (links j).1 < i →
      R i j = ∑ k, firstTable p i (links j).2 k • R (links j).1 k)
    (fix : ∀ i j, i ≠ 0 → i ≤ (links j).1 →
      ∃ l, slots l = (i,j) ∧ R i j = Pi.single l 1) :
    Table Marked.chart p 2 survivors (selected survivors slots)
      (restore links (firstTable p) R) := by
  have t : Table Marked.chart p 1 letters (selected letters links) (firstTable p) :=
    SymBoundary.first p
  exact Canonical.table t (restore_swaps links_nz sw) (restore_fixed links_nz fix)

#print axioms links_nz
#print axioms cubic_table
end SP03.SymBoundary.Tail
end
