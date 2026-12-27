module
public import Mathlib
@[expose] public section
open MvPolynomial Filter Topology
noncomputable section
namespace RA18.Penalty
variable {ι : Type}

def val (p : MvPolynomial ι ℤ) (x : ι → ℝ) : ℝ := eval₂ (Int.castRingHom ℝ) x p

def Attains (g p : MvPolynomial ι ℤ) (v : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ (∀ x : ι → ℝ, 0 ≤ val p x) ∧
    (∀ x : ι → ℝ, val p x = 0 → (∀ i, |x i| < R) ∧ val g x ≤ v) ∧
      ∃ x, val p x = 0 ∧ val g x = v

def Station [DecidableEq ι] (g p : MvPolynomial ι ℤ) (v : ℝ) (d : ℕ) : Prop :=
  ∃ (t : ℕ → ℝ) (z : ℕ → ι → ℝ), (∀ n, t n ≠ 0) ∧
    Tendsto t atTop (𝓝 0) ∧ Tendsto (fun n => val g (z n)) atTop (𝓝 v) ∧
    ∀ n i, t n ^ 2 * z n i ^ d = t n * val (pderiv i g) (z n) - val (pderiv i p) (z n)

end RA18.Penalty
