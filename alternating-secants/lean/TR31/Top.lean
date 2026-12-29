module

public import TR31.GeneralCanonical
public import TR31.TopMatrix

/-!
# The shared top test in exterior degree at least four

The balanced line construction and the transverse tiles give the order k^p
minor unconditionally. Only the strip tests below level p remain as hypotheses.
-/

public section
namespace TR31.Split.Canonical

variable {p m m₀ : ℕ}

/-- At the canonical width the common top-level test holds in every dimension. -/
theorem top_test (hp : 4 ≤ p) (m : ℕ) :
    Level p (width p) (counts p) (lowerOrder p (width p) (counts p)) p m := by
  have hp' : 2 ≤ p := by omega
  let L := p ^ (p-2) * p.factorial
  have hL : 0 < L := Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)
  have hd : p.factorial ∣ L := dvd_mul_left _ _
  have hk : width p = L*p := by
    unfold width L
    rw [show p - 1 = p-2+1 by omega, pow_succ]
    ring
  have he := lower_top hp' m
  rw [lowerOrder, counts_zero, zero_mul, zero_add] at he
  rw [Level, lower_top hp']
  apply HasTiles.witness (hasTiles_of_dvd hp hL hd hk he.ge)
  intro t
  simp [groupCounts]

/-- A finite sufficient condition using just two tests per position in the
p by k strip. The conclusion holds for every ambient size from m₀ onwards. -/
theorem reduction_of_strip (hp : 4 ≤ p) (hp₀ : p ≤ m₀)
    (lo : ∀ i, i < p → ∀ n, m₀ ≤ n → n < m₀ + width p →
      Level p (width p) (counts p) (lowerOrder p (width p) (counts p)) i n)
    (hi : ∀ i, i < p → ∀ n, m₀ ≤ n → n < m₀ + width p →
      Level p (width p) (higher (counts p)) (rowOrder p (width p)) i n)
    (hm : m₀ ≤ m) (s : ℕ) : secantDim p m s = expectedDim p m s :=
  finite_reduction (by omega) hp₀ ⟨lo, hi, top_test hp m₀⟩ hm s

end TR31.Split.Canonical
