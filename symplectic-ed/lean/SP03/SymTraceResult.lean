module
public import SP03.SymTracePlaceRows
public import SP03.SymTraceUnitLaw

/-! The five remaining inputs to the trace route. The two degree-twelve
spans use the same 32-coordinate chart as the affine inputs. The
decomposition is required only for normalized poles, not all solutions
of the leading quadratic equations. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole
open Matrix Module PrimeFiber PrimeLift Compressed Series
set_option maxHeartbeats 1500000

def Adapted : Prop :=
  ∀ (U Z : Mat 4 (O 1009)) (t : O 1009) (X : Mat 4 ℂ_[1009]),
    (red 1009).mapMatrix U = marked → Normalized U Z t X →
    TraceUnit.Decomposition (red 1009) marked ((red 1009).mapMatrix Z)

theorem law_of_adapted (adapted : Adapted) : Law marked := by
  apply TraceUnit.law _ adapted
  rw [← map_ofNat (residueHom 1009) 2]
  exact ((Compressed.Residue.two_unit SymRank.eight).map _).ne_zero

theorem exact_joint (adapted : Adapted)
    (nil : Macaulay.Spans Marked.chart false) (polar : Macaulay.Spans Marked.chart true)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (rows : SymRank.Inputs Marked.chart) {x : Params} (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (joint x) = 3652 :=
  (Macaulay.bound (law_of_adapted adapted) nil polar base rows a).antisymm
    (SymmetricCut.lower a)

theorem exact_count (adapted : Adapted)
    (nil : Macaulay.Spans Marked.chart false) (polar : Macaulay.Spans Marked.chart true)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (rows : SymRank.Inputs Marked.chart) :
    GenericCount 4 31392 ∧
    (∀ {w : Odd.Recursion.Weights 3}, AlgebraicIndependent ℚ w →
      Odd.Recursion.remainder w = 14608) ∧
    (∀ {U : ComplexMat 4}, AlgebraicIndependent ℚ (flat U) →
      ∀ v : Flags.Choices U, Merge.Integral v) ∧
    ¬(∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have g := Macaulay.finish (law_of_adapted adapted) nil polar base rows
  obtain ⟨_,_,r,e,c⟩ := Jet.from_ceiling (Jet.exact_iff_ceiling.mp g)
  exact ⟨g,r,e,c⟩

#print axioms law_of_adapted
#print axioms exact_joint
#print axioms exact_count
end SP03.SymmetricCut.Place.TracePole
end
