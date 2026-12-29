module
public import FR09.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-! Input hypotheses for the tensor construction. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allOne (ι : Type*) : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

/-- An imaginary skew Paley core, already multiplied by i. -/
structure SkewCore (W : Matrix ι ι ℂ) : Prop where
  herm : Wᴴ = W
  diag : ∀ i, W i i = 0
  signs : ∀ i j, i ≠ j → W i j = Complex.I ∨ W i j = -Complex.I
  rows : W * allOne ι = 0
  square : W * W = (Fintype.card ι : ℂ) • (1 : Matrix ι ι ℂ) - allOne ι

/-- Glazyrin's sufficient symmetry condition from Remark 2. -/
structure Reverses (X M : Matrix ι ι ℂ) : Prop where
  herm : Mᴴ = M
  sq : M * M = 1
  anti : M * X = -(X * M)
  mono : ∀ j, ∃ i, ‖M i j‖ = 1 ∧ ∀ k, k ≠ i → M k j = 0

end FR09
