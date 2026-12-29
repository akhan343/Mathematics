module
public import FR09.Bits

/-! Decompose a long kernel computation into independently checked ranges. -/
@[expose] public section
namespace FR09.Bits

def slice (f : ℕ → Bool) (n k : ℕ) := check k (fun i => f (n+i))

theorem extendCheck {f : ℕ → Bool} {n k : ℕ} (h : check n f) (s : slice f n k) :
    check (n+k) f := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold slice at s
    rw [check, Bool.and_eq_true] at s
    rw [Nat.add_succ, check, Bool.and_eq_true]
    exact ⟨s.1, ih s.2⟩

def signRow (n : ℕ) (skew : Bool) (w : ℕ → ℕ) (i : ℕ) :=
  decide (w i < 2^(9*n)) && bit (w i) i == 0 && n == 2*(w i%511)+1 &&
    check n fun j => decide (bit (w i) j ≤ 1) && ((i == j) ||
      ((bit (w i) j != bit (w j) i) == skew &&
       n + 2*(bit (w i) j + bit (w j) i) == 2*((w i ^^^ w j)%511)+1))

theorem checkedRows {n : ℕ} {skew : Bool} {w : ℕ → ℕ} (hn : n < 511)
    (h : check n (signRow n skew w)) : test n skew w :=
  by
    rw [test,Bool.and_eq_true]
    exact ⟨decide_eq_true hn,h⟩

end FR09.Bits
