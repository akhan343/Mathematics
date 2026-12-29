module

public import TR31.General

/-!
# Orders for the two families of minor tests

The lower orders count the free tangent directions and the tagged variations.
The upper orders are forward differences of the binomial coefficient. The
successive difference identity follows by taking differences in Pascal's rule.
-/

@[expose] public section
namespace TR31.Split

/-- Natural finite differences of the ambient dimensions, of step k. -/
def rowOrder (p k : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m.choose p
  | i+1, m => rowOrder p k i (m+k) - rowOrder p k i m

private theorem rowOrder_degree_zero (k i m : ℕ) :
    rowOrder 0 k i m = if i = 0 then 1 else 0 := by
  induction i generalizing m with
  | zero => simp [rowOrder]
  | succ i ih => simp [rowOrder, ih]

private theorem mono_of_pascal (k i : ℕ)
    (pascal : ∀ p m, rowOrder (p+1) k i (m+1) = rowOrder (p+1) k i m + rowOrder p k i m)
    (p : ℕ) : Monotone (rowOrder p k i) := by
  apply monotone_nat_of_le_succ
  intro m
  cases p with
  | zero => simp only [rowOrder_degree_zero, le_refl]
  | succ p => rw [pascal]; exact Nat.le_add_right _ _

theorem rowOrder_pascal (k i p m : ℕ) :
    rowOrder (p+1) k i (m+1) = rowOrder (p+1) k i m + rowOrder p k i m := by
  induction i generalizing p m with
  | zero => rw [rowOrder, rowOrder, rowOrder, Nat.choose_succ_succ, Nat.add_comm]
  | succ i ih =>
    have h₁ := mono_of_pascal k i ih (p+1) (Nat.le_add_right m k)
    have h₂ := mono_of_pascal k i ih p (Nat.le_add_right m k)
    rw [rowOrder, rowOrder, rowOrder, show m+1+k = m+k+1 by omega,
      ih p (m+k), ih p m]
    omega

theorem rowOrder_step (p k i m : ℕ) :
    rowOrder p k i (m+k) = rowOrder p k i m + rowOrder p k (i+1) m := by
  rw [rowOrder, Nat.add_sub_of_le (mono_of_pascal k i (rowOrder_pascal k i) p
    (Nat.le_add_right m k))]

/-- At p cuts, one coordinate is selected from each block. -/
theorem rowOrder_top (p k m : ℕ) : rowOrder p k p m = k ^ p := by
  induction p generalizing m with
  | zero => simp [rowOrder]
  | succ p ih =>
    have h (j : ℕ) : rowOrder (p+1) k p (m+j) = rowOrder (p+1) k p m + j * k^p := by
      induction j with
      | zero => simp
      | succ j h =>
        rw [← Nat.add_assoc, rowOrder_pascal, ih, h, Nat.succ_mul, Nat.add_assoc]
    rw [rowOrder, h, Nat.add_sub_cancel_left, pow_succ']

/-- At level i a free tangent has dimension p(m + i k - p) + 1, and each
tagged group contributes p k variations per point. Here m is at least p. -/
def lowerOrder (p k : ℕ) (S : ℕ → ℕ → ℕ) (i m : ℕ) :=
  S i m * (p * (m - p) + 1 + i * (p*k)) + i * (p*k) * S (i-1) m

/-- Passing to the upper endpoint adds a single free point at level zero. -/
def higher (S : ℕ → ℕ → ℕ) (i m : ℕ) := if i = 0 then S i m + 1 else S i m

/-- S encodes a nonnegative forward difference table of degree at most p-1
with constant (p-1)-st differences. -/
structure CountRule (p k m₀ : ℕ) (S : ℕ → ℕ → ℕ) : Prop where
  step : ∀ i, i < p → ∀ m, m₀ ≤ m → S i (m+k) = S i m + S (i+1) m
  zero : ∀ m, m₀ ≤ m → S p m = 0
  tagged : ∀ m, m₀ ≤ m → S (p-1) m = S (p-1) m₀

variable {p k m₀ : ℕ} {S : ℕ → ℕ → ℕ}

theorem CountRule.higher_rule (sys : CountRule p k m₀ S) (hp : 0 < p) :
    CountRule p k m₀ (higher S) where
  step i hi m hm := by
    unfold higher
    rw [sys.step i hi m hm, ite_eq_right (Nat.succ_ne_zero i)]
    split <;> omega
  zero m hm := by simp [TR31.Split.higher, hp.ne', sys.zero m hm]
  tagged m hm := by simp only [TR31.Split.higher, sys.tagged m hm]

theorem CountRule.low_scheme (sys : CountRule p k m₀ S) (hp₀ : p ≤ m₀) :
    Scheme p k m₀ S (lowerOrder p k S) := by
  refine Scheme.of_constant sys.step ?_ sys.zero sys.tagged ?_
  · intro i hi m hm
    have hsub : m+k-p = m-p+k := by omega
    cases i with
    | zero =>
      simp only [lowerOrder, hsub, sys.step 0 hi m hm]
      ring
    | succ i =>
      simp only [lowerOrder, hsub, Nat.add_sub_cancel, sys.step (i+1) hi m hm,
        sys.step i (by omega) m hm]
      ring
  · intro m hm
    simp only [lowerOrder, sys.zero m hm, sys.zero m₀ le_rfl, sys.tagged m hm, zero_mul]

theorem CountRule.high_scheme (sys : CountRule p k m₀ S) (hp : 0 < p) :
    Scheme p k m₀ (higher S) (rowOrder p k) :=
  Scheme.of_constant (sys.higher_rule hp).step (fun i _ m _ ↦ rowOrder_step p k i m)
    (sys.higher_rule hp).zero (sys.higher_rule hp).tagged (fun m _ ↦ by rw [rowOrder_top, rowOrder_top])

theorem of_count_rule (hp : 0 < p) (hp₀ : p ≤ m₀) (hk : 0 < k)
    (sys : CountRule p k m₀ S)
    (lo : Seeds p k m₀ S (lowerOrder p k S))
    (hi : Seeds p k m₀ (higher S) (rowOrder p k))
    {m : ℕ} (hm : m₀ ≤ m) (s : ℕ) : secantDim p m s = expectedDim p m s :=
  of_two_schemes hp hp₀ hk (sys.low_scheme hp₀) (sys.high_scheme hp) lo hi
    (fun _ _ ↦ by simp [lowerOrder]) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hm s

end TR31.Split
