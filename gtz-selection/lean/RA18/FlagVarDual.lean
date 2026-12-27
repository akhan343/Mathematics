module
public import RA18.FlagVarJacobi
@[expose] public section

/-! A padded and scaled dual basis for each nonsingular row basis. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
open RA18.Volume.Flags (vol)
variable {ι : Type} [DecidableEq ι] {r : ℕ}

def inverseRows (A : Frame ι r) (B : Finset ι) : Matrix B (Fin r) ℝ :=
  (rowGram A B)⁻¹ * A.submatrix (Subtype.val : B → ι) id

private theorem inverseGram (A : Frame ι r) (B : Finset ι) (hb : 0 < vol A B) :
    inverseRows A B * (inverseRows A B)ᵀ = (rowGram A B)⁻¹ := by
  let V := A.submatrix (Subtype.val : B → ι) id
  have hV : V*Vᵀ = rowGram A B := rfl
  have hs : (rowGram A B)ᵀ = rowGram A B := by rw [← hV,transpose_mul,transpose_transpose]
  have hi : IsUnit (rowGram A B).det := isUnit_iff_ne_zero.mpr hb.ne'
  change ((rowGram A B)⁻¹ * V) * ((rowGram A B)⁻¹ * V)ᵀ = _
  rw [transpose_mul,transpose_nonsing_inv,hs,← Matrix.mul_assoc,Matrix.mul_assoc _ V,hV,
    nonsing_inv_mul _ hi,one_mul]

def dualRows (A : Frame ι r) (B : Finset ι) (x : ℝ) : Frame ι r :=
  Matrix.of fun i j => if hi : i ∈ B then x * inverseRows A B ⟨i,hi⟩ j else 0

theorem dual_det (A : Frame ι r) (B : Finset ι) (hb : 0 < vol A B)
    (x : ℝ) (T : Finset ι) (ht : T ⊆ B) :
    (rowGram (dualRows A B x) T).det * vol A B =
      (x^2)^T.card * vol A (B \ T) := by
  have h : rowGram (dualRows A B x) T =
      x^2 • ((rowGram A B)⁻¹.submatrix (incl ht) (incl ht)) := by
    rw [← inverseGram A B hb]
    ext i j : 1
    simp only [rowGram,submatrix_apply,Matrix.mul_apply,transpose_apply,dualRows,of_apply,
      dite_eq_left (ht i.property),dite_eq_left (ht j.property),incl,Matrix.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [h,det_smul,Fintype.card_coe,mul_assoc,vol,
    jacobi ht _ hb.ne']
  rfl

theorem dual_zero (A : Frame ι r) (B : Finset ι) (x : ℝ) (T : Finset ι)
    (ht : ¬ T ⊆ B) : (rowGram (dualRows A B x) T).det = 0 := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp ht
  apply Flags.vol_at_zero _ _ hi
  ext j
  simp [dualRows,hn]

theorem dual_full [Fintype ι] (A : Frame ι r) (B : Finset ι) (hb : 0 < vol A B)
    (hr : B.card = r) (x : ℝ) (hx : 0 < x) :
    ∃ S ∈ powersetCard r univ, 0 < (rowGram (dualRows A B x) S).det := by
  refine ⟨B,mem_powersetCard.mpr ⟨subset_univ _,hr⟩,?_⟩
  apply pos_of_mul_pos_left _ hb.le
  rw [dual_det A B hb x B (Subset.refl _),show B \ B = ∅ by simp,vol,det_isEmpty]
  positivity

#print axioms dual_det
#print axioms dual_zero
#print axioms dual_full
end RA18.Volume.FlagVar
