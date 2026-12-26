module
public import SP03.SymFourthSolve
public import SP03.SymFourthProof4

/-! The seven fourth powers after eliminating coordinates 1 through 4.
Only the verified quadratic rows are needed here. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open MvPolynomial SymBoundary SymFlag
open SymmetricCut.Place.TracePole.Macaulay.Steps

theorem pow0 (i : Letter) (lo : 5 ≤ i.val) (hi : i.val ≤ 11) :
    (X i : R)^4 ∈ cut false 4 4 :=
  solved40.pure_mem routed4 sound40 ⟨i.val-5,show i.val-5 < 7 by omega⟩ i
    (Nat.add_sub_of_le lo).symm

theorem pow1 (i : Letter) (lo : 5 ≤ i.val) (hi : i.val ≤ 11) :
    (X i : R)^4 ∈ cut true 4 4 :=
  solved41.pure_mem routed4 sound41 ⟨i.val-5,show i.val-5 < 7 by omega⟩ i
    (Nat.add_sub_of_le lo).symm

#print axioms pow0
#print axioms pow1
end SP03.SymFourth
end
