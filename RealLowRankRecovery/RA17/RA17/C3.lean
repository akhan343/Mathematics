import RA17.C3.Table
import RA17.C3.Avoidance
import RA17.Spaces

/-!
# A measurement saved at every corank-three order congruent to ±1 mod 8

The auxiliary projection can depend on the occupied bands. Its
permutations are built out of fixed words of lengths 7, 8 and 9.
The measurement system is the same for all supports at a given size.
-/
namespace RA17.C3

theorem corank_three_gain (d r : ℕ) (hr : 2*r+3=d) (hd : 7 ≤ d)
    (h : d%8=1 ∨ d%8=7) : mu d r ≤ d^2-10 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact gain_of_criterion r (by omega) hd (table hd h)

theorem ten_dimensions (d : ℕ) (hd : 7 ≤ d) (h : d%8=1 ∨ d%8=7) :
    Attained d 3 10 := by
  let r := (d-3)/2
  have hr : 2*r+3=d := by unfold r; omega
  have hk : 10 ≤ d^2 := by nlinarith
  have hg := space_of_bound (by omega : 2*r < d) hk (corank_three_gain d r hr hd h)
  rwa [show d-2*r=3 by omega] at hg

theorem nine : mu 9 3 ≤ 71 :=
  corank_three_gain 9 3 (by decide) (by decide) (by decide)

#print axioms corank_three_gain
#print axioms ten_dimensions
#print axioms nine
end RA17.C3
