module
public import RA18.SplitCount
@[expose] public section
/-! Return from the normalized identity to the original coordinates. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}

theorem equality (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (hs : S.card = r+1) (hc : GoodDeletions A w S) :
    mass w = 1 ∧ (∃ R : Matrix (Fin r) (Fin r) ℝ, IsUnit R.det ∧
      IdentityGap (A * R⁻¹) w S ∧ ∃ B C b,
      Base (A * R⁻¹) S B C b ∧ Compatible (A * R⁻¹) B) ∧
    ∀ L : Finset ι, Lines A L → L.card + 1 ≤ 2*r := by
  obtain ⟨R,hR,he,hh,hp',hf'⟩ := change_basis hf hs hp hc
  obtain ⟨hm,B,C,b,D,H⟩ := compatible hf' hw hp' hs he hh
  refine ⟨hm,⟨R,hR,he,B,C,b,D,H⟩,fun L h => D.card H L ?_⟩
  intro i hi j hj t heq
  apply h i hi j hj t
  have hr : A * R⁻¹ * R = A := by rw [Matrix.mul_assoc,nonsing_inv_mul _ hR,Matrix.mul_one]
  have h2 := congrArg (fun a => a ᵥ* R) heq
  rw [smul_vecMul] at h2
  calc
    A i = (A * R⁻¹ * R) i := by rw [hr]
    _ = t • (A * R⁻¹ * R) j := h2
    _ = t • A j := by rw [hr]

#print axioms equality
end RA18.Cuts
