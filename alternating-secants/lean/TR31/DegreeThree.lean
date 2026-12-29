module
public import TR31.Statements
public import TR31.Residue4Result
public import TR31.Residue5Result
public import TR31.Residue6Result
public import TR31.Residue7Result
public import TR31.Residue8Result
public import TR31.Residue9Result
public import TR31.Residue10Result
public import TR31.Residue11Result
public import TR31.Residue12Result

/-! The nine cubic progressions, including their kernel-checked witnesses. -/
@[expose] public section
namespace TR31
open CubeAnchor.Curve

theorem Cubic.all_residues (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 12)
    (j : ℕ) (hj : j0 k ≤ j) (s : ℕ) :
    secantDim 3 (9*j+5+k) s = expectedDim 3 (9*j+5+k) s := by
  interval_cases k
  · exact Residue4.classification j hj s
  · exact Residue5.classification j hj s
  · exact Residue6.classification j hj s
  · exact Residue7.classification j hj s
  · exact Residue8.classification j hj s
  · simpa only [show 9*(j+1)+1+4 = 9*j+5+9 by omega] using
      Residue9.classification (j+1) (by omega) s
  · simpa only [show 9*(j+1)+1+5 = 9*j+5+10 by omega] using
      Residue10.classification (j+1) (by omega) s
  · simpa only [show 9*(j+1)+1+6 = 9*j+5+11 by omega] using
      Residue11.classification (j+1) (by omega) s
  · simpa only [show 9*(j+1)+1+7 = 9*j+5+12 by omega] using
      Residue12.classification (j+1) (by omega) s

/-- All exterior cubes over the complex numbers, including the two defects. -/
theorem Cubic.all (n s : ℕ) (hn : 6 ≤ n) :
    secantDim 3 n s = predictedDim 3 n s :=
  Cubic.by_residue Cubic.all_residues n s hn

theorem Cubic.ordinary (n s : ℕ) (hn : 10 ≤ n) :
    secantDim 3 n s = expectedDim 3 n s := by
  rw [Cubic.all _ _ (by omega)]
  unfold predictedDim
  split <;> first | rfl | omega

/-- It remains to treat the ordinary formats of exterior degree at least four. -/
theorem fourException_iff_remaining : FourExceptionConjecture ↔
    ∀ p n s : ℕ, 4 ≤ p → 2*p ≤ n → 9 ≤ n → 1 ≤ s →
      secantDim p n s = expectedDim p n s := by
  constructor
  · intro h p n s hp hn hn' hs
    rw [h p n s (by omega) hn hs]
    unfold predictedDim
    split <;> first | rfl | omega
  · intro h p n s hp hn hs
    by_cases small : p = 3
    · subst p
      exact Cubic.all n s (by omega)
    by_cases low : n ≤ 8
    · obtain rfl : p = 4 := by omega
      obtain rfl : n = 8 := by omega
      exact small_quartic s
    rw [h p n s (by omega) hn (by omega) hs]
    unfold predictedDim
    split <;> first | rfl | omega

#print axioms Cubic.all_residues
#print axioms Cubic.all
#print axioms Cubic.ordinary
#print axioms fourException_iff_remaining
end TR31
