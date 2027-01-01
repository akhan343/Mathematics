module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # A real bilinear form of signature (2,2) -/
@[expose] public section
namespace MF31.Arc
noncomputable section
def dot (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im
def gram {ι : Type} (u w : ι → ℂ) (i j : ι) : ℝ := dot (u i) (u j) - dot (w i) (w j)
end
end MF31.Arc

namespace MF31.Arc

def CutBound : Prop := ∀ {ι : Type} [Fintype ι] (u w : ι → ℂ) (l : ι → ℝ) (a D : ℝ)
  (_ha : 0 < a) (_ha' : a ≤ 1/2) (_hd : a^2 ≤ D) (_he : 3*(a-D)^2 ≥ D-a^2) (_hl : D ≤ a)
  (_hz : ∀ i, gram u w i i = 0) (_ht : ∑ i, ∑ j, gram u w i j = 1)
  (_hs : ∑ i, l i = 2*a)
  (_hf : ∀ S : Finset ι, 0 < D - (∑ i ∈ S, l i) + ∑ i ∈ S, ∑ j ∈ S, gram u w i j), False

end MF31.Arc
