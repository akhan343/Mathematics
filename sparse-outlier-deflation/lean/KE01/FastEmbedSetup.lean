import KE01.FastEmbedDefs

/-! # Computing the common sampling exponent with integers

The test for another pair of random bits is `4*a ≤ d`. It needs neither
square roots nor logarithms of data values. Each recursive step is charged
one multiplication, even if its test fails. This also gives an upper bound
if the scalar operations on integers are charged as field operations.
-/
noncomputable section
namespace KE01.FastEmbed
open TracePower

def exponent (d : ℕ) : ℕ → ℕ → Work ℕ
  | 0, _ => ⟨0,0⟩
  | n+1, a =>
    let b := 4*a
    if b ≤ d then
      let e := exponent d n b
      ⟨e.val + 1,e.ops + 2⟩
    else ⟨0,1⟩

theorem exponent_cost (d n a : ℕ) : (exponent d n a).ops ≤ 2*n := by
  induction n generalizing a with
  | zero => simp [exponent]
  | succ n ih =>
    dsimp only [exponent]
    split
    · dsimp only
      have h := ih (4*a)
      omega
    · dsimp only
      omega

theorem exponent_eq {d : ℕ} (hd : 0 < d) (n a : ℕ) :
    (exponent d n a).val = depth n ((a:ℝ)/d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  induction n generalizing a with
  | zero => simp [exponent, depth]
  | succ n ih =>
    have iff : (a:ℝ)/d ≤ 1/4 ↔ 4*a ≤ d := by
      rw [div_le_div_iff₀ hd' (by norm_num), one_mul, mul_comm]
      exact_mod_cast Iff.rfl
    simp only [exponent, depth, iff]
    split
    · dsimp only
      rw [ih]
      push_cast
      rw [mul_div_assoc]
    · rfl

/-- One addition, three multiplications and the bounded-depth loop. -/
def setup (m k L : ℕ) : Work ℕ :=
  let a := 1000000 * (L*L) * (k+1)
  let e := exponent (order m) L a
  ⟨e.val, e.ops + 4⟩

theorem setup_eq (m k L : ℕ) :
    (setup m k L).val = depth L (target k L / order m) := by
  simp only [setup, exponent_eq (order_pos m), target, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sq]
  norm_num

theorem setup_spec (m k L : ℕ) :
    (setup m k L).ops ≤ 2*L+4 ∧ (setup m k L).val ≤ L ∧
    rate (order m) k L = (1/4:ℝ)^(setup m k L).val := by
  constructor
  · exact Nat.add_le_add_right (exponent_cost _ _ _) _
  · rw [setup_eq]
    exact depth_spec _ _

end KE01.FastEmbed
