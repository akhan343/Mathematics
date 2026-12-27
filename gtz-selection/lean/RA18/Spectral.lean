module
public import RA18.Glue
@[expose] public section

/-! The real RA-18 statement, equivalent row and column inequalities, and polar normalization. -/
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RA18

variable {ι : Type} [Fintype ι] {n r : ℕ}

abbrev Frame (ι : Type) (r : ℕ) := Matrix ι (Fin r) ℝ

def rows {R : Type} (A : Matrix ι (Fin r) R) (e : Fin r ↪ ι) :=
  A.submatrix e id

def full (A : Frame ι r) : Prop := Function.Injective A.mulVec
def ortho (A : Frame ι r) : Prop := Aᵀ * A = 1

def floorAt (b : ℕ) (B : Frame (Fin r) r) : Prop :=
  ∀ x, x ⬝ᵥ x ≤ (b:ℝ) * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x))

def statement (n r : ℕ) : Prop :=
  ∀ U : Frame (Fin n) r, ortho U → ∃ e : Fin r ↪ Fin n, floorAt n (rows U e)

def Conjecture : Prop := ∀ n r : ℕ, 1 ≤ r → r < n → statement n r

def inverseBound (b : ℕ) (B : Frame (Fin r) r) : Prop :=
  B.det ≠ 0 ∧ ∀ y, (B⁻¹ *ᵥ y) ⬝ᵥ (B⁻¹ *ᵥ y) ≤ (b:ℝ) * (y ⬝ᵥ y)

lemma self_nn (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (self_nn x) (fun h => hx (dotProduct_self_eq_zero.mp h.symm))

lemma floor_iff_inverse {B : Frame (Fin r) r} :
    floorAt n B ↔ inverseBound n B := by
  constructor
  · intro h
    have hd : B.det ≠ 0 := by
      intro he
      obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr he
      specialize h x
      rw [hz,zero_dotProduct,mul_zero] at h
      exact (self_pos hx).not_ge h
    refine ⟨hd,fun y => ?_⟩
    simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
      using h (B⁻¹ *ᵥ y)
  · rintro ⟨hd,h⟩ x
    simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
      using h (B *ᵥ x)

lemma floor_transpose {B : Frame (Fin r) r} (h : floorAt n B) : floorAt n Bᵀ := by
  obtain ⟨hd,hi⟩ := floor_iff_inverse.mp h
  intro y
  by_cases hy : y = 0
  · simp [hy]
  let x := B⁻¹ *ᵥ y
  have hxy : (Bᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ y := by
    unfold x
    rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hcs : ((Bᵀ *ᵥ y) ⬝ᵥ x)^2 ≤ ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) * (x ⬝ᵥ x) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (Bᵀ *ᵥ y) x
  rw [hxy] at hcs
  have H := hcs.trans (mul_le_mul_of_nonneg_left (hi y) (self_nn (Bᵀ *ᵥ y)))
  apply le_of_mul_le_mul_right _ (self_pos hy)
  linarith

lemma gram_eval (A : Frame ι r) (x : Fin r → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

lemma gram_psd (A : Frame ι r) : (Aᵀ * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

lemma norm_eq {U : Frame ι r} (ho : ortho U) (x : Fin r → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
  rw [← gram_eval,show Uᵀ * U = 1 from ho,one_mulVec]

lemma ortho_full {U : Frame ι r} (ho : ortho U) : full U := by
  intro x y h
  simpa only [mulVec_mulVec,show Uᵀ * U = 1 from ho,one_mulVec] using
    congrArg Uᵀ.mulVec h

theorem full_iff {A : Frame ι r} : full A ↔ (Aᵀ * A).det ≠ 0 := by
  constructor
  · intro h
    have hp : (Aᵀ * A).PosDef := by
      refine posDef_iff_dotProduct_mulVec.mpr ⟨(gram_psd A).1,fun x hx => ?_⟩
      rw [star_trivial,gram_eval]
      exact self_pos (fun e => hx (h (e.trans (A.mulVec_zero).symm)))
    exact hp.det_pos.ne'
  · intro h x y he
    exact (Aᵀ * A).mulVec_injective_of_det_ne_zero h
      (by rw [← mulVec_mulVec,← mulVec_mulVec,he])

def slack (A : Frame ι r) (e : Fin r ↪ ι) :=
  (Fintype.card ι : ℝ) • ((rows A e)ᵀ * rows A e) - Aᵀ * A

def dominates (A : Frame ι r) (e : Fin r ↪ ι) : Prop :=
  ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤
    (Fintype.card ι:ℝ) * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x))

theorem psd_iff (A : Frame ι r) (e : Fin r ↪ ι) :
    (slack A e).PosSemidef ↔ dominates A e := by
  have hh : (slack A e).IsHermitian :=
    ((gram_psd (rows A e)).1.smul (star_trivial _)).sub (gram_psd A).1
  rw [posSemidef_iff_dotProduct_mulVec,and_iff_right hh]
  simp only [slack,dominates,star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,gram_eval,sub_nonneg]

theorem projection_iff (U : Frame ι r) (e : Fin r ↪ ι) :
    ((Fintype.card ι:ℝ) • ((U * Uᵀ).submatrix e e) - 1).PosSemidef ↔
      floorAt (Fintype.card ι) (rows U e) := by
  let B := rows U e
  have he : (U * Uᵀ).submatrix e e = B * Bᵀ := by
    rw [submatrix_mul U Uᵀ e id e Function.bijective_id]
    rfl
  have eq : floorAt (Fintype.card ι) B ↔ floorAt (Fintype.card ι) Bᵀ :=
    ⟨floor_transpose,fun h => by simpa using floor_transpose h⟩
  have hh : (B * Bᵀ).IsHermitian := by simpa using (gram_psd Bᵀ).1
  change _ ↔ floorAt _ B
  rw [he,eq,posSemidef_iff_dotProduct_mulVec,and_iff_right
    ((hh.smul (star_trivial _)).sub isHermitian_one)]
  simp only [floorAt,star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,one_mulVec,sub_nonneg,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]

def root (A : Frame ι r) := CFC.sqrt (Aᵀ * A)
def normalizeFrame (A : Frame ι r) := A * (root A)⁻¹

lemma root_sq (A : Frame ι r) : root A * root A = Aᵀ * A :=
  CFC.sqrt_mul_sqrt_self _ (gram_psd A).nonneg

lemma root_unit {A : Frame ι r} (ha : full A) : IsUnit (root A).det := by
  have h := full_iff.mp ha
  rw [← root_sq A,det_mul] at h
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)

theorem normalized {A : Frame ι r} (ha : full A) : ortho (normalizeFrame A) := by
  have hi : (root A)⁻¹ᵀ = (root A)⁻¹ := by
    have hp : (root A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact isHermitian_iff_isSymm.mp hp.1.inv
  unfold ortho normalizeFrame
  rw [transpose_mul,hi,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,← root_sq A,
    Matrix.mul_assoc (root A),mul_nonsing_inv _ (root_unit ha),Matrix.mul_one,
    nonsing_inv_mul _ (root_unit ha)]

theorem normalize_iff {A : Frame ι r} (ha : full A) (e : Fin r ↪ ι) :
    floorAt (Fintype.card ι) (rows (normalizeFrame A) e) ↔ (slack A e).PosSemidef := by
  rw [psd_iff]
  have hrow : rows (normalizeFrame A) e = rows A e * (root A)⁻¹ :=
    submatrix_mul _ _ e id id Function.bijective_id
  have hx (x : Fin r → ℝ) : (root A *ᵥ x) ⬝ᵥ (root A *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← norm_eq (normalized ha),mulVec_mulVec,normalizeFrame,Matrix.mul_assoc,
        nonsing_inv_mul _ (root_unit ha),Matrix.mul_one]
  rw [hrow]
  constructor
  · intro h x
    simpa only [hx, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (root_unit ha),
      Matrix.mul_one] using h (root A *ᵥ x)
  · intro h x
    specialize h ((root A)⁻¹ *ᵥ x)
    rw [← hx,mulVec_mulVec,mul_nonsing_inv _ (root_unit ha),one_mulVec,mulVec_mulVec] at h
    exact h
end RA18
