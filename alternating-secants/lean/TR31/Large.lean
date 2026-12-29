module
public import TR31.LargeGeometry
public import TR31.LargeCutoff

/-! Unconditional geometric secant dimensions above the uniform cutoff. -/
@[expose] public section
namespace TR31.Large

theorem of_ratio (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N)
    (h : 41*N*(p*(N-p)+1)^3 ≤ p*N.choose p) :
    secantDim p N s = expectedDim p N s := by
  have e : Ratio p (N-p) := by
    unfold Ratio
    rwa [Nat.add_sub_of_le (show p ≤ N by omega)]
  simpa only [Nat.add_sub_of_le (show p ≤ N by omega)] using
    high_format (@secRank_of_first) hp (by omega) e s

theorem of_cutoff (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N)
    (h : cutoff p ≤ N) :
    secantDim p N s = expectedDim p N s := by
  have e := Ratio.of_cutoff (q:=N-p) hp (by omega) (by omega)
  simpa only [Nat.add_sub_of_le (show p ≤ N by omega)] using
    high_format (@secRank_of_first) hp (by omega) e s

/-- Every exterior degree from seventeen onwards, every admissible
ambient dimension and every rank. -/
theorem from_seventeen (p N s : ℕ) (hp : 17 ≤ p) (hn : 2*p ≤ N) :
    secantDim p N s = expectedDim p N s := by
  have e := Ratio.from_seventeen (q:=N-p) hp (by omega)
  simpa only [Nat.add_sub_of_le (show p ≤ N by omega)] using
    high_format (@secRank_of_first) (by omega) (by omega) e s

#print axioms of_ratio
#print axioms of_cutoff
#print axioms from_seventeen
end TR31.Large
