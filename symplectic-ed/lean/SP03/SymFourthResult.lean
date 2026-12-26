module
public import SP03.SymFourthPowers
public import SP03.SymFourthProof5

/-! The fifth powers after eliminating coordinates 1 and 2. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open MvPolynomial SymBoundary SymFlag
open SymmetricCut.Place.TracePole.Macaulay.Steps

theorem quintic0 (i : Letter) (lo : 3 ≤ i.val) (hi : i.val ≤ 4) :
    (X i : R)^5 ∈ cut false 5 2 :=
  solved50.pure_mem routed5 sound20 ⟨i.val-3,show i.val-3 < 2 by omega⟩ i
    (Nat.add_sub_of_le lo).symm

theorem quintic1 (i : Letter) (lo : 3 ≤ i.val) (hi : i.val ≤ 4) :
    (X i : R)^5 ∈ cut true 5 2 :=
  solved51.pure_mem routed5 sound21 ⟨i.val-3,show i.val-3 < 2 by omega⟩ i
    (Nat.add_sub_of_le lo).symm

#print axioms quintic0
#print axioms quintic1
end SP03.SymFourth
end
