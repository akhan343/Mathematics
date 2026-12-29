module

public import TR31.Bridge
public import TR31.Propagation
public import TR31.Quartic

/-! The conclusions below are geometric. The hypotheses explicitly retain the
finite determinant tests, independently replayed by the accompanying programs. -/

@[expose] public section
namespace TR31

theorem Cubic.classification (base : Cubic.Bases) (n s : ℕ) (hn : 10 ≤ n) :
    secantDim 3 n s = expectedDim 3 n s := by
  rw [secantDim_eq_secRank]
  have h₀ := Split.W.lower (Cubic.all_ordinary base n hn false)
  have h₁ := Split.W.lower (Cubic.all_ordinary base n hn true)
  have hd : 3*n-8 = 3*(n-3)+1 := by omega
  have hl : Cubic.low n * (3*(n-3)+1) ≤ secRank 3 n (Cubic.low n) := by
    simpa [secRank, Cubic.count, Cubic.goal, hd] using! h₀
  have hu : n.choose 3 ≤ secRank 3 n (Cubic.low n+1) := by
    simpa [secRank, Cubic.count, Cubic.goal] using! h₁
  exact_mod_cast of_endpoints 3 n _ (secRank_one 3 n (by decide) (by omega)).le hl hu s

theorem Quartic.range (base : Quartic.Bases) (n s : ℕ) (hn : 9 ≤ n)
    (hs : s ≤ Quartic.total n false ∨ Quartic.total n true ≤ s) :
    secantDim 4 n s = expectedDim 4 n s := by
  rw [secantDim_eq_secRank]
  suffices secRank 4 n s = expectedDim 4 n s by exact_mod_cast this
  refine le_antisymm (secRank_le_expected _ _ _ (by decide) (by omega)) ?_
  rcases hs with h | h
  · have hd : 4*n-15 = 4*(n-4)+1 := by omega
    have hl : Quartic.total n false * (4*(n-4)+1) ≤ secRank 4 n (Quartic.total n false) := by
      simpa [secRank,Cubic.count,Quartic.target,hd] using!
        Split.W.lower (Quartic.all_ordinary base n hn false)
    rw [secRank_of_independent 4 n _ _ (secRank_one 4 n (by decide) (by omega)).le hl h]
    exact min_le_right _ _
  · have hu : n.choose 4 ≤ secRank 4 n (Quartic.total n true) := by
      simpa [secRank,Cubic.count,Quartic.target] using!
        Split.W.lower (Quartic.all_ordinary base n hn true)
    rw [secRank_of_filling 4 n _ hu h]
    exact min_le_left _ _

theorem Quartic.gap (n : ℕ) (hn : 9 ≤ n) :
    Quartic.total n true ≤ Quartic.total n false + (n-1)/8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 17
    · interval_cases n <;> norm_num [Quartic.total,Quartic.inc]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8,by omega⟩
    have := ih k (by omega) (by omega)
    have := Quartic.gap_step k (by omega)
    omega

end TR31
