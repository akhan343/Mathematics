module
public import SP03.FourSplitLoci

/-! Intersections of the four singleton cuts. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

def perm (i j : Fin 4) : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 1 (firstPerm i j)).trans (firstPerm i)

theorem across_block (b : I₄ → ZMod 2) (u : ZMod 2)
    (l : ∀ i, b (left 1 3 i)=u) (A : ComplexMat 1) (B : ComplexMat 3) :
    across b (block A B) ↔ across (b ∘ Matching.right 1 3) B := by
  constructor
  · intro k i j p
    have t := k (Matching.right 1 3 i) (Matching.right 1 3 j) p
    unfold Matching.right at t
    rw [block_apply] at t
    exact t
  intro k i j p
  obtain ⟨i,rfl⟩ := (mergeIdx 1 3).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx 1 3).surjective j
  rw [block_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact (p ((l i).trans (l j).symm)).elim
  · rfl
  · rfl
  · exact k _ _ p

theorem first_rule (i j : Fin 4) (p : i≠j) (X : M) :
    single i (place (perm i j) X) ↔ Cuts 1 3 X := by
  rw [single,reindex]
  have l : ∀ i j : Fin 4, i≠j → ∀ k,
      (solo i ∘ Pencil.halfIdx ∘ both (perm i j)) (left 1 3 k)=1 := by decide +kernel
  have r : ∀ i j : Fin 4, i≠j → ∀ k,
      (solo i ∘ Pencil.halfIdx ∘ both (perm i j)) (Matching.right 1 3 k)=0 := by decide +kernel
  exact across_cut (m:=1) (n:=3) one_ne_zero (l i j p) (r i j p) _

theorem second_rule (i j : Fin 4) (p : i≠j) (A : ComplexMat 1) (B : ComplexMat 3) :
    single j (place (perm i j) (block A B)) ↔ Cuts 1 2 B := by
  let b (i j) := solo j ∘ Pencil.halfIdx ∘ both (perm i j)
  let c (i j) := b i j ∘ Matching.right 1 3
  have k : ∀ i j : Fin 4, i≠j → ∀ t, b i j (left 1 3 t)=0 := by decide +kernel
  have l : ∀ i j : Fin 4, i≠j → ∀ t, c i j (left 1 2 t)=1 := by decide +kernel
  have r : ∀ i j : Fin 4, i≠j → ∀ t, c i j (Matching.right 1 2 t)=0 := by decide +kernel
  rw [single,reindex,across_block _ _ (k i j p)]
  exact across_cut (m:=1) (n:=2) one_ne_zero (l i j p) (r i j p) _

theorem intersections (v : AlgebraicIndependent ℚ d) (i j : Fin 4) (p : i≠j) :
    count d (fun X => single i X ∧ single j X)=384 := by
  let e := perm i j
  have t := v.comp _ (both e).injective
  rw [count_place e,product (m:=1) (n:=3) (Q:=Cuts 1 2)
    (fun X h => (first_rule i j p X).mp h.1)
    (fun A B => by rw [first_rule i j p,second_rule i j p, and_iff_right
      ((cut_iff (m:=1) (n:=3) _).mpr ⟨A,B,rfl⟩)]),
    card_small (by decide) (leftAI (m:=1) (n:=3) t),
    count_cut (m:=1) (n:=2) (by decide) (by decide) (rightAI (m:=1) (n:=3) t),
    rank_one_degree,rank_two_degree]

theorem lower_cut (X : M) : single 0 X ↔ Cuts 1 3 X := by
  rw [single,locus]
  exact across_cut (m:=1) (n:=3) (b:=solo 0 ∘ Pencil.halfIdx) (u:=1) (v:=0)
    one_ne_zero (by decide +kernel) (by decide +kernel) X

theorem full_rule (A : ComplexMat 1) (B : ComplexMat 3) :
    full (block A B) ↔ common B := by
  let b (i) := solo i ∘ Pencil.halfIdx
  let c (i) := b i ∘ Matching.right 1 3
  have z : ∀ i : Fin 4, ∀ j, b i (left 1 3 j)=solo i 0 := by decide +kernel
  have e : ∀ i j : Idx 3, (∃ g : G, bitAt g i ≠ bitAt g j) ↔
      (∃ t, c t i ≠ c t j) := by decide +kernel
  constructor
  · intro k g
    apply (across_turn _ _).mpr
    intro i j t
    obtain ⟨h,q⟩ := (e i j).mp ⟨g,t⟩
    exact ((across_block _ _ (z h) A B).mp (k h)) i j q
  intro k h
  apply (across_block _ _ (z h) A B).mpr
  intro i j t
  obtain ⟨g,q⟩ := (e i j).mpr ⟨h,t⟩
  exact (across_turn _ _).mp (k g) _ _ q

theorem fully_split (v : AlgebraicIndependent ℚ d) : count d full=256 := by
  rw [product (m:=1) (n:=3) (fun X t => (lower_cut X).mp (t 0)) full_rule,
    card_small (by decide) (leftAI (m:=1) (n:=3) v),
    fixed_common (rightAI (m:=1) (n:=3) v),rank_one_degree]

end SP03.Triple.FourSplit
end
