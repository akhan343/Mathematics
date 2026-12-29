module

public import Mathlib

/-! Distances specifying allowed matrix positions for the corank-three constructions. -/
@[expose] public section

namespace RA17.C3

def close (S : Finset ℕ) (i j : ℕ) : Prop := Nat.dist i j ∈ S

instance (S : Finset ℕ) (i j : ℕ) : Decidable (close S i j) :=
  inferInstanceAs (Decidable (Nat.dist i j ∈ S))

end RA17.C3
