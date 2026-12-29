import TR05.BinaryThree
import TR05.BinaryFour
import TR05.SmallOrders

/-! Exhaust the cases under just the original rank-three hypotheses. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ}

theorem allRankThree_lowerBounds (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hg : GenericComplexIdentifiable n 3) : LowerBounds n 3 := by
  by_cases h5 : 5 ≤ d
  · exact rankThree_lowerBounds h5 hn hg
  by_cases h4 : d = 4
  · subst d
    by_cases ha : ∃ a, 3 ≤ n a
    · obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := exists_ne a
      exact rankThree_sparse_lowerBounds hd hn hg a b hb.symm ha (.inl le_rfl)
    · push Not at ha
      exact (binaryFour n (fun j => by have := hn j; have := ha j; omega) hg).elim
  have h3 : d = 3 := by omega
  subst d
  by_cases ha : ∃ a, n a = 2
  · obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨c,hc⟩ := Packing.distinctFrom {a,b} (by
      have := Finset.card_insert_le a ({b} : Finset (Fin 3))
      rw [Finset.card_singleton] at this
      omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
    have hbig (i : Fin 3) (h : i ≠ a) : 3 ≤ n i := by
      by_contra! hlt
      exact binaryThree n hn a i (Ne.symm h) ha (by have := hn i; omega) hg
    exact rankThree_sparse_lowerBounds hd hn hg c b hc.2 (hbig c hc.1) (.inr (hbig b hb))
  · push Not at ha
    have hbig (i : Fin 3) : 3 ≤ n i := by have := hn i; have := ha i; omega
    exact rankThree_sparse_lowerBounds hd hn hg 0 1 (by decide) (hbig 0) (.inr (hbig 1))

theorem rankThree_infiniteMean (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hg : GenericComplexIdentifiable n 3) : InfiniteMean n 3 :=
  (allRankThree_lowerBounds hd hn hg).1

end TR05
