module
public import TR31.ChainQuick

/-! Aggregate verified ranges without recomputing any cut. -/
@[expose] public section
namespace TR31.Large.Quick

def Range (p lo hi : ℕ) := ∀ N, lo ≤ N → N < hi → both p N = true

theorem chunk (p lo hi : ℕ)
    (h : (List.range (hi-lo)).all (fun i => both p (lo+i)) = true) : Range p lo hi := by
  intro n hl hn
  have hx := List.all_eq_true.mp h (n-lo) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hl] using hx

theorem glue {p lo mid hi : ℕ} (h : Range p lo mid) (h' : Range p mid hi) : Range p lo hi := by
  intro n hl hn
  by_cases hm : n < mid
  · exact h n hl hm
  · exact h' n (by omega) hn

end TR31.Large.Quick
