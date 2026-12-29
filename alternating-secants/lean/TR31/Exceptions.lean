module

public import TR31.Low
public import TR31.GeometryFour
public import TR31.GeometryChart

@[expose] public section
namespace TR31

theorem rank_394 : secRank 3 9 4 = 74 := le_antisymm secRank_394_le Small.lower3_9_4
theorem rank_483 : secRank 4 8 3 = 50 := le_antisymm secRank_483_le Small.lower4_8_3
theorem rank_484 : secRank 4 8 4 = 64 := le_antisymm secRank_484_le Small.lower4_8_4

theorem dim_394 : secantDim 3 9 4 = 74 := by
  rw [secantDim_eq_secRank,rank_394]
  rfl
theorem dim_483 : secantDim 4 8 3 = 50 := by
  rw [secantDim_eq_secRank,rank_483]
  rfl
theorem dim_484 : secantDim 4 8 4 = 64 := by
  rw [secantDim_eq_secRank,rank_484]
  rfl

theorem four_dimensions : secantDim 3 7 3 = 34 ∧ secantDim 4 8 3 = 50 ∧
    secantDim 4 8 4 = 64 ∧ secantDim 3 9 4 = 74 := ⟨dim_373,dim_483,dim_484,dim_394⟩

theorem small_cubic (n s : ℕ) (hn : 6 ≤ n) (hm : n ≤ 9) :
    secantDim 3 n s = predictedDim 3 n s := by
  rw [secantDim_eq_secRank]
  suffices secRank 3 n s = predictedDim 3 n s by exact_mod_cast this
  interval_cases n
  · simpa [predictedDim] using rank_36 s
  · by_cases h : s = 3
    · subst s; exact rank_373
    · rw [rank_37 s h]
      unfold predictedDim
      split <;> simp_all
  · simpa [predictedDim] using rank_38 s
  · by_cases h : s = 4
    · subst s; exact rank_394
    · rw [rank_39 s h]
      unfold predictedDim
      split <;> simp_all

theorem small_quartic (s : ℕ) : secantDim 4 8 s = predictedDim 4 8 s := by
  rw [secantDim_eq_secRank]
  suffices secRank 4 8 s = predictedDim 4 8 s by exact_mod_cast this
  by_cases h : s = 3
  · subst s; exact rank_483
  by_cases h' : s = 4
  · subst s; exact rank_484
  rw [rank_48 s h h']
  unfold predictedDim
  split <;> simp_all

theorem Cubic.full (base : Cubic.Bases) (n s : ℕ) (hn : 6 ≤ n) :
    secantDim 3 n s = predictedDim 3 n s := by
  by_cases h : n ≤ 9
  · exact small_cubic n s hn h
  rw [Cubic.classification base n s (by omega)]
  unfold predictedDim
  split <;> first | rfl | omega

end TR31
