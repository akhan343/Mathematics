module
public import SP03.PacketBridge

/-! A two-pair complement is mobile, so all 384 triple choices are available in rank five. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Packets
open Matrix PrimeLift PrimeFiber Matching

open Fan (glue diag_glue)
variable {m n l : ℕ}

def exchange (m n : ℕ) : Fin (m+n) ≃ Fin (n+m) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin n))).trans finSumFinEquiv

theorem exchange_left (i : Idx m) :
    both (exchange m n) (left m n i)=Matching.right n m i := by cases i <;>
  simp [exchange,both,left,Matching.right,mergeIdx,Equiv.sumSumSumComm]

theorem exchange_right (i : Idx n) :
    both (exchange m n) (Matching.right m n i)=left n m i := by cases i <;>
  simp [exchange,both,left,Matching.right,mergeIdx,Equiv.sumSumSumComm]

theorem exchange_block (X : ComplexMat m) (Y : ComplexMat n) :
    place (exchange m n) (block X Y)=block Y X := by
  ext i j
  obtain ⟨i,rfl⟩ := (both (exchange m n)).surjective i
  obtain ⟨j,rfl⟩ := (both (exchange m n)).surjective j
  rw [place_apply]
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  have u (i : Idx m) : both (exchange m n) (mergeIdx m n (.inl i)) =
      mergeIdx n m (.inr i) := exchange_left i
  have v (i : Idx n) : both (exchange m n) (mergeIdx m n (.inr i)) =
      mergeIdx n m (.inl i) := exchange_right i
  cases i <;> cases j <;> rw [block_apply] <;> simp only [u,v,block_apply] <;> rfl

theorem last {d : Idx (m+n) → ℂ} (a : AlgebraicIndependent ℚ d)
    {X : ComplexMat m} {Y : ComplexMat n}
    (c : Good (d ∘ left m n) X) (h : Good (d ∘ Matching.right m n) Y) (y : Mobile Y) :
    Good d (block X Y) := by
  let e := exchange n m
  have t := a.comp _ (both e).injective
  have p : d ∘ both e ∘ left n m = d ∘ Matching.right m n := by
    funext i; simp only [Function.comp_apply,e,exchange_left]
  have q : d ∘ both e ∘ Matching.right n m = d ∘ left m n := by
    funext i; simp only [Function.comp_apply,e,exchange_right]
  rw [← exchange_block]
  apply place_good
  exact join t (p.symm ▸ h) (q.symm ▸ c) y

theorem mobile_add {X : ComplexMat m} {Y : ComplexMat n}
    (g : Mobile X) (h : Mobile Y) : Mobile (block X Y) := by
  obtain ⟨w,k,p,f⟩ := g
  obtain ⟨v,l,b,u⟩ := h
  refine ⟨glue w v,?_,?_,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
    cases i <;> simp [glue,k,l]
  · unfold skew at *
    rw [diag_glue,block_tr,← block_std m n,block_mul,block_mul,block_tr,p,b,block_neg]
  · intro δ e i
    have z : block (0:ComplexMat m) (0:ComplexMat n)=0 :=
      by rw [block,fromBlocks_zero,map_zero]
    rw [block_md,← z,block_inj] at e
    obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
    cases i <;> simp [glue,f δ e.1,u δ e.2]

theorem two : Tiles 2 24 (fun _ => True) := by
  intro d a
  obtain ⟨X,x,g⟩ := tiles_one _ (a.comp _ (show Function.Injective (left 1 1) from (mergeIdx 1 1).injective.comp Sum.inl_injective))
  obtain ⟨Y,y,h⟩ := tiles_one _ (a.comp _ (show Function.Injective (Matching.right 1 1) from (mergeIdx 1 1).injective.comp Sum.inr_injective))
  obtain ⟨Z,z,k⟩ := tiles_two _ a
  let A (i : Fin 4 × Fin 4) := block (X i.1) (Y i.2)
  have j : Function.Injective A := by
    intro i l v
    obtain ⟨w,t⟩ := block_inj.mp v
    exact Prod.ext (x w) (y t)
  have dis (i l) : A i ≠ Z l := by
    intro v
    have e := (k l).2.2
    rw [← v] at e
    obtain ⟨b,w⟩ := only_inside (X i.1) (Y i.2) 0 1 e
    exact (show ∀ b, slot 1 1 b≠1 by decide) b w
  let E : (Fin 4 × Fin 4) ⊕ Fin 8 ≃ Fin 24 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨Sum.elim A Z ∘ E.symm,(disjoint_sum j z dis).comp E.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases E.symm i with i|i
  · exact ⟨join a (g i.1).1 (h i.2).1 (g i.1).2.1,mobile_add (g i.1).2.1 (h i.2).2.1,trivial⟩
  · exact ⟨(k i).1,(k i).2.1,trivial⟩

end SP03.Triple.Packets
