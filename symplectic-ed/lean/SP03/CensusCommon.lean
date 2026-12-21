module
public import SP03.CensusFixed

/-! Counting the fully split locus without a regularity assumption. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

def common (X : ComplexMat 3) := ∀ g : G, turn g X=X

theorem first {X} (h : common X) : Cuts 1 2 X :=
  (across_cut (m:=1) (n:=2) (b:=bitAt (1,1)) (u:=0) (v:=1) (by decide) (by decide +kernel)
    (by decide +kernel) X).mp ((across_turn _ _).mp (h _))

theorem second (A : ComplexMat 1) (B : ComplexMat 2) :
    common (block A B) ↔ Cuts 1 1 B := by
  let r := Matching.right 1 2
  constructor
  · intro h
    apply (across_cut (m:=1) (n:=1) (b:=bitAt (0,1) ∘ r) (u:=0) (v:=1)
      (by decide) (by decide +kernel) (by decide +kernel) B).mp
    intro i j e
    have t := (across_turn _ _).mp (h (0,1)) (r i) (r j) e
    simpa only [r,Matching.right,block_apply,fromBlocks_apply₂₂] using t
  · intro k g
    apply (across_turn _ _).mpr
    intro i j h
    obtain ⟨i,rfl⟩ := (mergeIdx 1 2).surjective i
    obtain ⟨j,rfl⟩ := (mergeIdx 1 2).surjective j
    rw [block_apply]
    rcases i with i|i <;> rcases j with j|j
    · have w : ∀ g : G, ∀ i j, bitAt g (left 1 2 i)=bitAt g (left 1 2 j) :=
        by decide +kernel
      exact (h (w g i j)).elim
    · rfl
    · rfl
    · have l : ∀ g : G, ∀ i j, bitAt g (r (left 1 1 i))=bitAt g (r (left 1 1 j)) :=
        by decide +kernel
      have u : ∀ g : G, ∀ i j, bitAt g (r (Matching.right 1 1 i))=
          bitAt g (r (Matching.right 1 1 j)) := by decide +kernel
      obtain ⟨i,rfl⟩ := (mergeIdx 1 1).surjective i
      obtain ⟨j,rfl⟩ := (mergeIdx 1 1).surjective j
      rcases i with i|i <;> rcases j with j|j
      · exact (h (l g i j)).elim
      · exact (k i j).1
      · exact (k j i).2
      · exact (h (u g i j)).elim

theorem fixed_common {a : D} (h : AlgebraicIndependent ℚ a) :
    count a common=64 := by
  rw [product (m:=1) (n:=2) (fun _ => first) second,card_small (by decide) (leftAI (m:=1) (n:=2) h),
    count_cut (m:=1) (n:=1) (by decide) (by decide) (rightAI (m:=1) (n:=2) h),rank_one_degree]

end SP03.Triple.Census
