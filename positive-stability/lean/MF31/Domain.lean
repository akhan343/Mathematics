module

public import Mathlib.Tactic

@[expose] public section

namespace MF31.Box
noncomputable section

abbrev Point := Fin 5 → ℝ
def box : Set Point := Set.Icc (fun _ => -1) (fun _ => 1)
def rev (p : Point) (i : Fin 5) := if i.val < 3 then -p i else p i
def height (p : Point) := 1 - max |p 0| (max |p 1| |p 2|)

structure Witness (F : Point → Point) : Prop where
  cont : ContinuousOn F box
  nz : ∀ p ∈ box, F p ≠ 0
  odd : ∀ p ∈ box, (∃ i : Fin 5, i.val < 3 ∧ |p i| = 1) → F (rev p) = - F p
  side : ∀ p ∈ box, (∃ i : Fin 5, 3 ≤ i.val ∧ |p i| = 1) →
    ∀ i, F p i = if i.val < 3 then p i else height p * p i

end
end MF31.Box
