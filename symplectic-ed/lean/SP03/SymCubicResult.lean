module
public import SP03.SymCubicTransfer
public import SP03.SymCubicOrdinary
public import SP03.SymCubicMixed

/-! Unconditional degree-three steps for both marked projective tests.
The 643 missing products in each test reduce to the 2641 retained words
modulo the prescribed degree-twelve row relations. -/
@[expose] public section
namespace SP03.SymCubic
open SymHidden SymWord
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open SymBoundary SymBoundary.Tail SymBoundary.Tail.Cubic SymPosition
open SymmetricCut.Place.TracePole.Macaulay.Steps

theorem ordinary_inside : ∀ g : Fin 8, Inside ordinary false (Part0.blocks g.val) :=
  inside lookup0 coords0_ block0_

theorem mixed_inside : ∀ g : Fin 8, Inside mixed true (Part1.blocks g.val) :=
  inside lookup1 coords1_ block1_

theorem coefficients {L : Lists} {p : Bool} {blocks : ℕ → Block}
    (test : all 8 (monoTest blocks) = true)
    (h : ∀ g : Fin 8, Inside L p (blocks g.val)) (g : Fin 8) :
    Agrees L p (blocks g.val) := by
  intro i k
  by_cases e : jobGrade (row (blocks g.val).sources i.val) = slotGrade k.val
  · exact h g i k e
  rw [commutation_support (p:=p) (first_grade p) _ _ e,zero_rhs test g i k e]

theorem ordinary_edge : Edge false 2 letters links ordinary.a3 :=
  by_blocks _ _ Part0.tests cover0 route0 (coefficients monochrome0 ordinary_inside)

theorem mixed_edge : Edge true 2 letters links mixed.a3 :=
  by_blocks _ _ Part1.tests cover1 route1 (coefficients monochrome1 mixed_inside)

theorem ordinary_step : AllSteps false 2 Lists.v2 ordinary.v3 :=
  grow (second false) ordinary_edge

theorem mixed_step : AllSteps true 2 Lists.v2 mixed.v3 :=
  grow (second true) mixed_edge

#print axioms ordinary_inside
#print axioms mixed_inside
#print axioms ordinary_edge
#print axioms mixed_edge
#print axioms ordinary_step
#print axioms mixed_step
end SP03.SymCubic
end
