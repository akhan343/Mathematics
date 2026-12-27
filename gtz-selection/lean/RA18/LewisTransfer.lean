module
public import RA18.FourthDefs
public import RA18.Lewis
public import RA18.Delete
public import RA18.Dual
@[expose] public section

/-! Transport between fourth-moment coordinates, the identity covariance
coordinates used for sampling, and the original weighted inequality. -/
open Matrix Finset RA18.Volume
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RA18.Fourth
variable {ι : Type} {r : ℕ}

lemma full_mul (A : Frame ι r) (hf : full A) (B : Frame (Fin r) r)
    (hB : B.det ≠ 0) : full (A * B) := by
  intro x y h
  apply mulVec_injective_of_det_ne_zero hB
  apply hf
  rwa [mulVec_mulVec,mulVec_mulVec]

lemma realGram_mul (A : Frame ι r) (B : Frame (Fin r) r) (S : Finset ι) :
    realGram (A * B) S = Bᵀ * realGram A S * B := by
  unfold realGram
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_vecMulVec,vecMulVec_mul,mulVec_transpose]
  rfl

private lemma gram_form (A : Frame ι r) (S : Finset ι) (x : Fin r → ℝ) :
    x ⬝ᵥ (realGram A S *ᵥ x) = ∑ i ∈ S, ((A *ᵥ x) i)^2 := by
  rw [realGram,sum_mulVec,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x (A i),sq]
  rfl

variable [Fintype ι]

private lemma R_eq [DecidableEq ι] (A : Frame ι 3) (d : ι → ℝ) :
    R A d = Aᵀ * diagonal d * A := by
  ext j k
  rw [R,Matrix.of_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,transpose_apply]
  apply sum_congr rfl
  intro i _
  ring

lemma R_posDef (A : Frame ι 3) (hf : full A) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) : (R A d).PosDef := by
  classical
  rw [R_eq]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosDef.diagonal hd).conjTranspose_mul_mul_same (B := A) hf

lemma whiten_R (A : Frame ι 3) (hf : full A) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ C : Mat, C.det ≠ 0 ∧ Cᵀ * R A d * C = 1 := by
  have hp := R_posDef A hf d hd
  let H := CFC.sqrt (R A d)
  have hH : H * H = R A d := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have hdet := hp.det_pos.ne'
  rw [← hH,det_mul] at hdet
  have hu := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet)
  have hsymm : H.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  refine ⟨H⁻¹,det_ne_zero_of_left_inverse (mul_nonsing_inv H hu),?_⟩
  rw [show H⁻¹ᵀ = H⁻¹ from isHermitian_iff_isSymm.mp hsymm.1.inv,
    ← hH,← Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul,mul_nonsing_inv _ hu]

lemma unwhiten (A : Frame ι 3) (d : ι → ℝ) (t : ℝ) (C : Mat) (hC : C.det ≠ 0)
    (hw : Cᵀ * R A d * C = 1) (S : Finset ι)
    (hp : (realGram (A * C) S - t • (1 : Mat)).PosDef) :
    (realGram A S - t • R A d).PosDef := by
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hC)
  apply hu.posDef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    hw,← realGram_mul]
  exact hp

private lemma R_form (A : Frame ι 3) (d : ι → ℝ) (x : J → ℝ) :
    x ⬝ᵥ (R A d *ᵥ x) = ∑ i, d i * ((A *ᵥ x) i)^2 := by
  classical
  rw [R_eq,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem weighted_of_posDef (A : Frame ι 3) (d : ι → ℝ) (t : ℝ)
    (B : Mat) (hB : B.det ≠ 0) (S : Finset ι) (hS : S.card = 3)
    (hp : (realGram (A * B) S - t • R (A * B) d).PosDef) :
    Weighted A (fun i => t * d i) := by
  refine ⟨S,hS.le,fun x => ?_⟩
  have h := hp.posSemidef.dotProduct_mulVec_nonneg (B⁻¹ *ᵥ x)
  rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,gram_form,R_form,sub_nonneg] at h
  simpa only [mulVec_mulVec,Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.mul_one,Finset.mul_sum,mul_assoc] using h

end RA18.Fourth

