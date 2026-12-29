import TR05.Families
import TR05.Triple

noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ}

/-- In order three take two modes of size at least three. In order four
one such mode suffices. The all-binary case in order at least five is
already included in rankThree_lowerBounds. -/
theorem rankThree_sparse_lowerBounds (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hg : GenericComplexIdentifiable n 3) (a b : Fin d) (hab : a ≠ b)
    (ha : 3 ≤ n a) (hb : 4 ≤ d ∨ 3 ≤ n b) : LowerBounds n 3 := by
  obtain ⟨e,he⟩ := Packing.distinctFrom {a,b} (by
    have := Finset.card_insert_le a ({b} : Finset (Fin d))
    rw [Finset.card_singleton] at this
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
  let q : Entry n := fun i => ⟨0,by have := hn i; omega⟩
  let u : ∀ i, {j : Fin (n i) // j ≠ q i} :=
    fun i => ⟨⟨1,by have := hn i; omega⟩,by simp [q]⟩
  let c : Fin 1 → Entry n := fun _ i =>
    if h : 3 ≤ n i then ⟨2,by omega⟩ else ⟨1,by have := hn i; omega⟩
  have hall (z : Fin 1) (i : Fin d) : c z i ≠ q i := by
    unfold c
    split <;> simp [q]
  have hlarge (z : Fin 1) (i : Fin d) (hi : 3 ≤ n i) : c z i ≠ (u i).1 := by
    simp [c,u,hi]
  have hi := Ordinary.separated c (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim)
  have hdet : Packing.Detects q c a := by
    apply Packing.sparse q c a hd a b e hab (Ne.symm he.1) (Ne.symm he.2) u hall
    · exact hb.imp_right (fun h z => ⟨hlarge z a ha,hlarge z b h⟩)
    · intro z l
      by_cases h : l = a
      · subst l
        rcases hb with hd' | hb'
        · obtain ⟨j,hj⟩ := Packing.distinctFrom {a,b,e} (by
            have ht := Finset.card_insert_le a ({b,e} : Finset (Fin d))
            have hu := Finset.card_insert_le b ({e} : Finset (Fin d))
            rw [Finset.card_singleton] at hu
            omega)
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
          exact ⟨j,hj.1,by simpa [RankTwo.idx,hj.1,hj.2.1,hj.2.2] using (hall z j).symm⟩
        · exact ⟨b,hab.symm,by simpa [RankTwo.idx] using (hlarge z b hb').symm⟩
      · exact ⟨a,Ne.symm h,by simpa [RankTwo.idx] using (hlarge z a ha).symm⟩
  exact (Packing.poleChart_of_detects q c a hd hn hi hdet).lowerBounds
    (by omega) (fun i => by have := hn i; omega) (by decide) hg

end TR05
