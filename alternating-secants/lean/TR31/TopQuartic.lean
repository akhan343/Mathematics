module

public import TR31.TopMatrix
public import TR31.Quartic

/-!
# The width-eight top minor in degree four

The two-point macro-alphabet uses the binary matching itself, so this
instance needs no factorial divisibility hypothesis.
-/

public section
namespace TR31.Quartic
open Split

theorem four : E := by
  have h : HasTiles 4 8 32 :=
    Tiles.balanced_tiles Lines.binary_balanced (by decide) rfl (by decide)
  have he : Quartic.cuts = Split.cuts 8 := funext fun i ↦ Nat.mul_comm 8 i
  rw [E, he]
  apply h.witness 0
  intro t
  fin_cases t <;> decide

end TR31.Quartic
