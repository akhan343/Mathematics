module
public import TR31.FirstMinor
public import TR31.Resolution

/-! A nonzero minor with completely specified integer frames, for each triple. -/
@[expose] public section
namespace TR31

theorem rank_formula (p N s : ℕ) (hp : 3 ≤ p) (hn : 2*p ≤ N) (hs : 1 ≤ s) :
    secRank p N s = predictedDim p N s := by
  have h := four_exception p N s hp hn hs
  rw [secantDim_eq_secRank] at h
  exact_mod_cast h

theorem integral_certificate (p N s : ℕ) (hp : 3 ≤ p) (hn : 2*p ≤ N) (hs : 1 ≤ s) :
    ∃! v : Integral.Indices p N s (predictedDim p N s), Integral.First v :=
  Integral.existsUnique_first _ _ _ _ (rank_formula p N s hp hn hs)

#print axioms rank_formula
#print axioms integral_certificate
end TR31
