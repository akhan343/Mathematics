module

public import TauCeti.LinearAlgebra.Matrix.Minor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The strict real two-power problem of Hershkowitz and Keller. -/
@[expose] public section

namespace MF31

variable {n : ℕ}

def IsP (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → 0 < A.principalMinor s

def IsP2 (A : Matrix (Fin n) (Fin n) ℝ) : Prop := IsP A ∧ IsP (A * A)

def Stable (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < z.re

def Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, IsP2 A → Stable A

end MF31
