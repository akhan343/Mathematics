module
public import Mathlib

@[expose] public section

/-! # Common interfaces for the four-dimensional obstruction -/

noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace FR11.Cart

abbrev Z := Fin 3 → ℂ
abbrev Col := Fin 4 × Fin 2
abbrev Ix := Col ⊕ Fin 2
abbrev P := Fin 4 → ℝ
abbrev Mat := Matrix Ix Ix ℝ

def e (i : Fin 4) : P := Pi.single i 1

def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 4)
    (f : P → E) (p : P) : E := fderiv ℝ f p (e i)

def shell : Set Z := {z | (z 2).im = 0 ∧ 0 ≤ (z 2).re ∧
    (1 / 2 : ℝ) ≤ ∑ i, ‖z i‖ ^ 2 ∧ ∑ i, ‖z i‖ ^ 2 ≤ (1 : ℝ)}

structure Frame where
  U : P → Mat
  D : Mat
  N : Mat
  smooth : ContDiff ℝ ∞ U
  unit : ∀ p, IsUnit (U p)
  commute : D * N = N * D
  dd : trace (D * D) < 0
  nn : trace (N * N) = -2
  dn : trace (D * N) = 0
  periodic : ∀ i : Fin 4, (i = 2 ∨ i = 3) → ∀ p, U (p + e i) = U p
  top : ∀ p : P, p 0 = 1 → pd 2 U p = 0
  left : ∀ p : P, p 1 = 0 → pd 3 U p = 0
  right : ∀ p : P, p 1 = 1 → pd 3 U p = pd 2 U p
  vertical : ∀ p : P, p 0 = 0 → ∃ a : ℝ, pd 2 U p = U p * (D + a • N)

end FR11.Cart

