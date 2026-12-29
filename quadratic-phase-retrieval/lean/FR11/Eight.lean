module

public import FR11.Data

/-!
# Twelve real quadratic measurements in dimension eight

The only finite calculations here are evaluations of integer expressions in the
Lean kernel. No floating-point data or externally asserted facts enter the proof.
-/

@[expose] public section
noncomputable section
namespace FR11.Eight
open Certificate Matrix

set_option maxRecDepth 8000
set_option maxHeartbeats 50000000

def family : Family ℝ 8 12 := prefixFamily (r := 12) data

theorem hermitian : ∀ a, (family a).IsHermitian := by
  apply prefix_hermitian
  decide +kernel

theorem checked : Valid data weights 12 := by
  unfold Valid moment
  simp only [Fin.sum_univ_def]
  decide +kernel

theorem identity (x y : Vec 8) :
    sqSum (toFamily data) weights x y = 12 * energy x * energy y := by
  simpa using checked.identity x y

theorem separation (x y : Vec 8) :
    (2 : ℝ) / 5 * energy x * energy y ≤ energy (fun a => x ⬝ᵥ (family a *ᵥ y)) := by
  have hp : ∀ a : Fin 12, weights (Fin.castAdd 12 a) ≤ 30 := by decide +kernel
  have hn : ∀ a : Fin 12, weights (Fin.natAdd 12 a) ≤ 0 := by decide +kernel
  have h := Valid.bound (m := 12) (r := 12) checked hp hn x y
  norm_num only [Int.cast_ofNat] at h
  unfold family
  linarith

theorem nonsingular : Nonsingular family := by
  apply nonsingular_of_bound (c := 2 / 5) (b := 1) (by norm_num)
  simpa only [one_mul] using separation

theorem retrieves : Retrieves family := (retrieves_iff_nonsingular hermitian).mpr nonsingular

theorem feasible : Feasible ℝ 8 12 := ⟨family, hermitian, retrieves⟩

theorem upper : minimum ℝ 8 ≤ 12 := minimum_le feasible

end FR11.Eight
