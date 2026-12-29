import TR05.Packing

/-! A sparse set of coordinates detects the collision even in orders three
and four when at least two, respectively one, alphabets have size ≥ 3. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06
namespace TR05.Packing
variable {d k : ℕ} {n : Fin d → ℕ}
variable (q : Entry n) (c : Fin k → Entry n) (j₀ : Fin d)

theorem misses (w : Entry n)
    (h : ∀ z : Fin k, ∀ l : Fin d, ∃ m, m ≠ l ∧ w m ≠ c z m) (hd : 0 < d) :
    w ∉ Set.range (Ordinary.index c) := by
  rintro ⟨⟨i,_ | t⟩,he⟩
  · obtain ⟨m,_,hm⟩ := h i ⟨0,hd⟩
    exact hm (congrFun he.symm m)
  · obtain ⟨m,hmt,hm⟩ := h i t.1
    exact hm ((congrFun he.symm m).trans (Function.update_of_ne hmt _ _))

theorem distinctFrom (s : Finset (Fin d)) (hs : s.card < d) :
    ∃ m, m ∉ s := by
  by_contra! h
  have he : s = Finset.univ := Finset.eq_univ_of_forall h
  simp [he] at hs

theorem sparse (hd : 3 ≤ d)
    (a b e : Fin d) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (u : ∀ i, {j : Fin (n i) // j ≠ q i})
    (hall : ∀ z i, c z i ≠ q i)
    (hpair : 4 ≤ d ∨ (∀ z, c z a ≠ (u a).1 ∧ c z b ≠ (u b).1))
    (htriple : ∀ z, ∀ l : Fin d, ∃ m, m ≠ l ∧ RankTwo.idx q u [a,b,e] m ≠ c z m) :
    Detects q c j₀ := by
  intro w hw
  apply RankTwo.detector q j₀ u a b e hab hae hbe w
  refine ⟨hw _ (misses c _ ?_ (by omega)),hw _ (misses c _ htriple (by omega)),?_,?_⟩
  · intro z l
    obtain ⟨m,hm⟩ := distinctFrom {l} (by simp; omega)
    exact ⟨m,by simpa using hm,(hall z m).symm⟩
  · intro i t
    apply hw
    apply misses c _ _ (by omega)
    intro z l
    obtain ⟨m,hm⟩ := distinctFrom {l,i} (by
      have := Finset.card_insert_le l ({i} : Finset (Fin d))
      rw [Finset.card_singleton] at this
      omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
    exact ⟨m,hm.1,by simpa [RankTwo.idx,hm.2] using (hall z m).symm⟩
  · intro i t j hij hj
    apply hw
    apply misses c _ _ (by omega)
    intro z l
    rcases hpair with h | h
    · obtain ⟨m,hm⟩ := distinctFrom {l,i,j} (by
        have ht := Finset.card_insert_le l ({i,j} : Finset (Fin d))
        have hu := Finset.card_insert_le i ({j} : Finset (Fin d))
        rw [Finset.card_singleton] at hu
        omega)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
      exact ⟨m,hm.1,by simpa [RankTwo.idx,hm.2.1,hm.2.2] using (hall z m).symm⟩
    · obtain ⟨m,hm⟩ := distinctFrom {l,i} (by
        have := Finset.card_insert_le l ({i} : Finset (Fin d))
        rw [Finset.card_singleton] at this
        omega)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
      refine ⟨m,hm.1,?_⟩
      by_cases hh : m = j
      · subst m
        have H : (u j).1 ≠ c z j := by
          rcases hj with rfl | rfl
          · exact (h z).1.symm
          · exact (h z).2.symm
        simpa [RankTwo.idx,Function.update_of_ne hij.symm] using H
      · simpa [RankTwo.idx,hm.2,hh] using (hall z m).symm

end TR05.Packing
