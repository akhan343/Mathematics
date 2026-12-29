module
public import TR31.ChainLarge
public import TR31.Chains.Range4
public import TR31.Chains.Range5

/-! The finite strips meet the two infinite ranges with no gap. -/
@[expose] public section
namespace TR31.Large
open Layered

theorem Quick.all {p N : ℕ} (hp : 4 ≤ p) (hn : p+6 ≤ N) (h : Quick.both p N) (s : ℕ) :
    secantDim p N s = expectedDim p N s := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ N by omega)
  simp only [Quick.both,Bool.and_eq_true,fast_eq,Nat.add_sub_cancel_left] at h
  obtain ⟨l⟩ := Quick.test_ok hp h.1
  obtain ⟨r⟩ := Quick.test_ok hp h.2
  have hq : 6 ≤ q := by omega
  have a := plan_ok hp hq l
  have b := plan_ok hp hq r
  have le := Nat.div_mul_le_self ((p+q).choose p) (p*q+1)
  have ge : (p+q).choose p ≤ ((p+q).choose p+p*q)/(p*q+1)*(p*q+1) := by
    have := Nat.mod_lt ((p+q).choose p+p*q) (show 0 < p*q+1 by omega)
    have e := Nat.div_add_mod ((p+q).choose p+p*q) (p*q+1)
    rw [mul_comm] at e
    omega
  rw [min_eq_right le] at a
  rw [min_eq_left ge] at b
  rw [secantDim_eq_secRank]
  apply congrArg (fun n : ℕ => (n : WithBot ℕ∞))
  apply of_critical p (p+q) (by omega) (by omega)
  · simpa only [criticalLow,Nat.add_sub_cancel_left] using a
  · simpa only [criticalHigh,Nat.add_sub_cancel_left] using b

theorem four_all (N s : ℕ) (hn : 495 ≤ N) : secantDim 4 N s = expectedDim 4 N s := by
  by_cases h : 4096 ≤ N
  · exact four N s h
  exact Quick.all (by decide) (by omega) (Quick.interval_4 N hn (by omega)) s

theorem five_all (N s : ℕ) (hn : 82 ≤ N) : secantDim 5 N s = expectedDim 5 N s := by
  by_cases h : 256 ≤ N
  · exact five N s h
  exact Quick.all (by decide) (by omega) (Quick.interval_5 N hn (by omega)) s

#print axioms four_all
#print axioms five_all
end TR31.Large
