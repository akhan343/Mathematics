module
public import FR09.Data

/-! Fourier data for an odd fourth-root signal and its pointwise square. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09.QS

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fourth (z : ℂ) : Prop :=
  z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I

def ft (D : G → G → ℂ) (f : G → ℂ) (k : G) := ∑ j, f j * D k j

def impulse (G : Type) [Zero G] [DecidableEq G] (j : G) : ℂ :=
  if j = 0 then 1 else 0

structure Model (D : G → G → ℂ) (f h : G → ℂ) (g : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  size : r^2 = Fintype.card G
  unit : ‖g‖ = 1
  zero : ∀ k, D k 0 = 1
  add : ∀ k x y, D k (x+y) = D k x * D k y
  row : ∀ k, ∑ j, D k j = (r : ℂ)^2 * impulse G k
  col : ∀ j, ∑ k, D k j = (r : ℂ)^2 * impulse G j
  fz : f 0 = 0
  hz : h 0 = 0
  ff : ∀ j, j ≠ 0 → fourth (f j)
  hf : ∀ j, j ≠ 0 → fourth (h j)
  odd : ∀ j, f (-j) = -f j
  spec : ∀ k, ft D f k = (r : ℂ) * g * h k
  specStar : ∀ k, ft D (fun j => star (f j)) k = -(r : ℂ) * star g * star (h k)
  specSq : ∀ k, ft D (fun j => f j ^ 2) k = (r : ℂ) * h k ^ 2

def Available (n : ℕ) (g : ℂ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
    (D : G → G → ℂ) (f h : G → ℂ) (r : ℝ), Fintype.card G = n ∧ Model D f h g r

end FR09.QS
