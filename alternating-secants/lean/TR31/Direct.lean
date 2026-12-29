module
public import TR31.DirectSmall
import TR31.ForestRules
import TR31.Compact
import TR31.CompactExtra

/-! The finite ordinary supplement in degrees four through eight.
For orders at least 6,000 each tree may use the result for a strictly
smaller ambient dimension. Its degree can only decrease. -/

@[expose] public section
namespace TR31.Direct

theorem limit_anti {a p : ℕ} (ha : 4 ≤ a) (hap : a ≤ p) : limit p ≤ limit a := by
  unfold limit
  split_ifs <;> omega

theorem standard (cubes : ∀ n s, 10 ≤ n → secantDim 3 n s = expectedDim 3 n s)
    (p N s : ℕ) (hp : 4 ≤ p) (hp' : p ≤ 8)
    (hn : 2*p ≤ N) (hn' : 9 ≤ N) (h : N ≤ limit p) :
    secantDim p N s = expectedDim p N s := by
  induction N using Nat.strong_induction_on generalizing p s with
  | ind N ih =>
    by_cases hm : N.choose p < 6000
    · exact DirectSmall.standard p N s hp hp' hn hn' h hm
    have pr : Forest.Prior p N := by
      intro a n ha hap han hn₀ hn₁ t
      rcases ha.eq_or_lt with h₀|h₀
      · subst a
        exact cubes n t hn₀
      · exact ih n hn₁ a t h₀ (hap.trans hp') han (by omega)
          (hn₁.le.trans (h.trans (limit_anti h₀ hap)))
    by_cases hk : N.choose p < 10000
    · exact CompactExtra.standard Forest.rules Forest.extra p N s pr hp hp' hn hn' h
        (le_of_not_gt hm) hk
    exact Compact.standard Forest.rules Forest.extra p N s pr hp hp' hn hn' h (le_of_not_gt hk)

#print axioms limit_anti
#print axioms standard
end TR31.Direct
