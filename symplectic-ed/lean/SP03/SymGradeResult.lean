module
public import SP03.SymGradeBlock
public import SP03.SymGradeCoords
public import SP03.SymGradeTable

/-! The only cubic entry equalities still needed are within the eight
diagonal blocks. Earlier stages check their inverse products, the column
coverage and the zero entries outside the blocks. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail.Cubic

def Inside (L : Lists) (p : Bool) (b : Block) : Prop :=
  ∀ (i : Fin b.n) (k : Missing L), jobGrade (row b.sources i.val) = slotGrade k.val →
    commutation L p (row b.sources i.val) k =
    ∑ j : Fin b.n, mat b.n b.coeff i j * delta L (row b.columns j.val) k

structure Remaining (L : Lists) (p : Bool) (blocks : ℕ → Block) : Prop where
  inside : ∀ i : Fin 8, Inside L p (blocks i.val)
  later : L.Later p

theorem complete {L : Lists} {p : Bool} {blocks : ℕ → Block}
    (test : all 8 (monoTest blocks) = true) (h : Remaining L p blocks) :
    BlockChecks L p blocks := by
  refine ⟨?_,h.later⟩
  intro r i k
  by_cases e : jobGrade (row (blocks r.val).sources i.val) = slotGrade k.val
  · exact h.inside r i k e
  rw [commutation_support (p:=p) (first_grade p) _ _ e,zero_rhs test r i k e]

theorem ordinary_checked (h : Remaining ordinary false Part0.blocks) : ordinary.Checks false :=
  nil_checks (complete monochrome0 h)

theorem mixed_checked (h : Remaining mixed true Part1.blocks) : mixed.Checks true :=
  polar_checks (complete monochrome1 h)

#print axioms complete
#print axioms ordinary_checked
#print axioms mixed_checked
end Tail.Cubic
end SP03.SymBoundary
end
