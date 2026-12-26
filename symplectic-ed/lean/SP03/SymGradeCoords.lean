module
public import SP03.SymGrade
public import SP03.SymBlockTransfer

/-! Cubic reduction preserves the sum of the three character labels.
The proof uses induction in the outside letter order. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail.Cubic
open scoped Classical

def Compatible (p : Bool) : Prop :=
  ∀ (i j : Letter) (k : Fin 400), firstTable p i j k ≠ 0 → tag i ^^^ tag j = grade k

variable {L : Lists} {p : Bool} (ht : Compatible p)
include ht

theorem coords_support (i : Letter) (j : Fin 400) (k : Missing L)
    (ne : tag i ^^^ grade j ≠ slotGrade k.val) : coords L p i j k = 0 := by
  induction i using WellFounded.induction (measure order).wf generalizing j with
  | h i ih =>
    rw [coords]
    split
    · rename_i h
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [Pi.smul_apply]
      by_cases a : firstTable p i (links j).2 l = 0
      · rw [a,zero_smul]
      have b : tag (links j).1 ^^^ grade l ≠ slotGrade k.val := by
        rw [← ht _ _ _ a,← Nat.xor_assoc,Nat.xor_comm (tag (links j).1),Nat.xor_assoc]
        exact ne
      rw [ih (links j).1 h l b,smul_zero]
    · have nk : k.val ≠ (i,j) := by
        intro t
        apply ne
        rw [t]
        rfl
      exact ite_eq_right nk

theorem expansion_support (i j l : Letter) (k : Missing L)
    (ne : tag i ^^^ tag j ^^^ tag l ≠ slotGrade k.val) : expansion L p i j l k = 0 := by
  rw [expansion,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [Pi.smul_apply]
  by_cases a : firstTable p j l r = 0
  · rw [a,zero_smul]
  have b : tag i ^^^ grade r ≠ slotGrade k.val := by
    rw [← ht _ _ _ a,← Nat.xor_assoc]
    exact ne
  rw [coords_support ht i r k b,smul_zero]

theorem commutation_support (t : ℕ) (k : Missing L)
    (ne : jobGrade t ≠ slotGrade k.val) : commutation L p t k = 0 := by
  let i : Letter := ⟨t%32,Nat.mod_lt _ (by decide)⟩
  let j : Letter := ⟨t/32%32,Nat.mod_lt _ (by decide)⟩
  let l : Letter := ⟨t/1024%32,Nat.mod_lt _ (by decide)⟩
  have e : tag i ^^^ tag j ^^^ tag l ≠ slotGrade k.val := ne
  have f : tag j ^^^ tag i ^^^ tag l ≠ slotGrade k.val := by rw [Nat.xor_comm (tag j)]; exact e
  change expansion L p i j l k - expansion L p j i l k = 0
  rw [expansion_support ht _ _ _ k e,expansion_support ht _ _ _ k f,sub_zero]

#print axioms commutation_support
end Tail.Cubic
end SP03.SymBoundary
end
