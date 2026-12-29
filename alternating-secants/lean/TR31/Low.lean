module

public import TR31.Reduction
public import TR31.GeometrySeven
public import TR31.Test3_6_2
public import TR31.Test3_7_2
public import TR31.Test3_7_3
public import TR31.Test3_7_4
public import TR31.Test3_8_3
public import TR31.Test3_8_4
public import TR31.Test3_9_3
public import TR31.Test3_9_4
public import TR31.Test3_9_5
public import TR31.Test4_8_2
public import TR31.Test4_8_3
public import TR31.Test4_8_4
public import TR31.Test4_8_5

@[expose] public section
namespace TR31
open TR31.Small

theorem rank_373 : secRank 3 7 3 = 34 :=
  le_antisymm secRank_373_le lower3_7_3

theorem dim_373 : secantDim 3 7 3 = 34 := by
  rw [secantDim_eq_secRank,rank_373]
  rfl

/-- Nonexceptional ranks on either side of a short exceptional interval. -/
theorem outside (p n l u s : ℕ) (hp : 0 < p) (hn : p ≤ n)
    (hl : l * (p*(n-p)+1) ≤ secRank p n l)
    (hu : n.choose p ≤ secRank p n u)
    (hs : s ≤ l ∨ u ≤ s) : secRank p n s = expectedDim p n s := by
  apply le_antisymm (secRank_le_expected _ _ _ hp hn)
  rcases hs with h|h
  · rw [secRank_of_independent p n _ _ (secRank_one p n hp hn).le hl h]
    exact min_le_right _ _
  · rw [secRank_of_filling p n _ hu h]
    exact min_le_left _ _

theorem rank_36 (s : ℕ) : secRank 3 6 s = expectedDim 3 6 s :=
  outside 3 6 2 2 s (by decide) (by decide) lower3_6_2 lower3_6_2 (by omega)

theorem rank_37 (s : ℕ) (hs : s ≠ 3) : secRank 3 7 s = expectedDim 3 7 s :=
  outside 3 7 2 4 s (by decide) (by decide) lower3_7_2 lower3_7_4 (by omega)

theorem rank_38 (s : ℕ) : secRank 3 8 s = expectedDim 3 8 s :=
  outside 3 8 3 4 s (by decide) (by decide) lower3_8_3 lower3_8_4 (by omega)

theorem rank_39 (s : ℕ) (hs : s ≠ 4) : secRank 3 9 s = expectedDim 3 9 s :=
  outside 3 9 3 5 s (by decide) (by decide) lower3_9_3 lower3_9_5 (by omega)

theorem rank_48 (s : ℕ) (hs : s ≠ 3) (ht : s ≠ 4) : secRank 4 8 s = expectedDim 4 8 s :=
  outside 4 8 2 5 s (by decide) (by decide) lower4_8_2 lower4_8_5 (by omega)

end TR31
