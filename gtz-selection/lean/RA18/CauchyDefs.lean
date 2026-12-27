module
public import RA18.Delete
@[expose] public section

/-! Gram determinants and unnormalized masses for volume sampling. -/
open Matrix Finset
noncomputable section
namespace RA18.Volume
variable {ι : Type} {r : ℕ}

def rowGram {R : Type} [CommRing R] (A : Matrix ι (Fin r) R) (S : Finset ι) : Matrix S S R :=
  (A * Aᵀ).submatrix (fun i : S => i.val) (fun j : S => j.val)

def pmass (A : Frame ι r) (d : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, d i) * (realGram A S).det

lemma pmass_nn (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (S : Finset ι) :
    0 ≤ pmass A d S :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hd _) (gram_psd A S).det_nonneg

end RA18.Volume
