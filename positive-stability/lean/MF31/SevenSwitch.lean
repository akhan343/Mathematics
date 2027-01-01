module
public import MF31.SevenGraph
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

def bad (A : M) (i j : V) : Prop := A i j * A j i ≤ 0

theorem bad_comm (A : M) (i j : V) : bad A i j ↔ bad A j i := by
  unfold bad; rw [mul_comm]

