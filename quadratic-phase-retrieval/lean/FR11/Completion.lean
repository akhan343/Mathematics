module

public import FR11.CompletionPath
public import FR11.CompletionGram

/-!
# Smooth orthonormal completion on the compact half-shell

A polynomial transport first supplies a smooth injective normal pair. One
Gram–Schmidt step gives a smooth orthonormal pair at every point of the shell.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace FR11.Cart

theorem complete (F : Z → Matrix Ix Col ℝ) (hs : ContDiff ℝ ∞ F)
    (hi : ∀ z, z ≠ 0 → Function.Injective (F z).mulVec) :
    ∃ N : Z → Matrix Ix (Fin 2) ℝ, (∀ z ∈ shell, ContDiffAt ℝ ∞ N z) ∧
      (∀ z ∈ shell, (F z)ᵀ * N z = 0) ∧ (∀ z ∈ shell, (N z)ᵀ * N z = 1) := by
  obtain ⟨A,ha,he⟩ := Transport.raw_completion F hs hi
  exact ⟨fun z => Transport.orth (A z),
    fun z hz => Transport.smoothOrth ha.contDiffAt (he z hz).2,
    fun z hz => Transport.orth_perp _ _ (he z hz).1,
    fun z hz => Transport.orth_unit _ (he z hz).2⟩

#print axioms complete

end FR11.Cart
