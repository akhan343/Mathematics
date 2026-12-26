module
public import SP03.SymSpectrumResult
public import SP03.SymCubicResult
public import SP03.SymAffineBorder
public import SP03.SymPowerResult
public import SP03.SymRankFiltration

/-! Transfer from the projected rank at the marked prime. The direct
exclusion by powers is unconditional. The longer route through
degree-twelve row spans is included for comparison. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.FiniteRows
open Module Compressed PrimeFiber PrimeLift Series
set_option maxHeartbeats 1500000

theorem joint_of_rank {n : ℕ} (r : RankAtMost (data SymRank.sample) n)
    {x : Params} (a : AlgebraicIndependent ℚ x) : finrank ℂ (joint x) ≤ n :=
  TracePole.lift SymRank.eight Spectrum.marked_law SymPower.exclusion r a

theorem from_marked_rank (r : RankAtMost (data SymRank.sample) 3652) :
    GenericCount 4 31392 := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  exact (exact_iff_joint a).mpr (joint_of_rank r a)

theorem no_smaller_list {n : ℕ} (r : RankAtMost (data SymRank.sample) n) : 3652 ≤ n :=
  SymRank.necessary SymPower.exclusion r

theorem four_inputs (nil : Macaulay.Spans Marked.chart false)
    (polar : Macaulay.Spans Marked.chart true)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (rows : SymRank.Inputs Marked.chart) : GenericCount 4 31392 :=
  Macaulay.finish Spectrum.marked_law nil polar base rows

open SymBoundary.Tail

abbrev Ordinary := SymBoundary.ordinary.Later false
abbrev Mixed := SymBoundary.mixed.Later true

theorem exact_joint (nil : Ordinary)
    (polar : Mixed) (affine : SymAffine.Border)
    {x : Params} (a : AlgebraicIndependent ℚ x) : finrank ℂ (joint x) = 3652 :=
  (Macaulay.bound Spectrum.marked_law (SymBoundary.ordinary_spans ⟨nil,SymCubic.ordinary_edge⟩)
    (SymBoundary.mixed_spans ⟨polar,SymCubic.mixed_edge⟩) affine.base affine.inputs a).antisymm (SymmetricCut.lower a)

theorem exact_count (nil : Ordinary)
    (polar : Mixed) (affine : SymAffine.Border) :
    GenericCount 4 31392 ∧
    (∀ {w : Odd.Recursion.Weights 3}, AlgebraicIndependent ℚ w →
      Odd.Recursion.remainder w = 14608) ∧
    (∀ {U : ComplexMat 4}, AlgebraicIndependent ℚ (flat U) →
      ∀ v : Flags.Choices U, Merge.Integral v) ∧
    ¬(∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have g := four_inputs (SymBoundary.ordinary_spans ⟨nil,SymCubic.ordinary_edge⟩)
    (SymBoundary.mixed_spans ⟨polar,SymCubic.mixed_edge⟩)
    affine.base affine.inputs
  obtain ⟨_,_,r,e,c⟩ := Jet.from_ceiling (Jet.exact_iff_ceiling.mp g)
  exact ⟨g,r,e,c⟩

#print axioms joint_of_rank
#print axioms from_marked_rank
#print axioms no_smaller_list
#print axioms four_inputs
#print axioms exact_joint
#print axioms exact_count
end SP03.SymmetricCut.Place.TracePole.FiniteRows
end
