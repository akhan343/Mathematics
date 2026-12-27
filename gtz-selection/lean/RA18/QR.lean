module
public import RA18.Descent
@[expose] public section
/-! A single Householder step for the volume-polynomial recurrence.
The pivot can be any nonzero row. The Schur-complement formula applies
to all subsets of the remaining rows, without any independence condition. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume

variable {ι : Type} {r : ℕ}

private def house (v x : Fin r → ℝ) := x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v

private lemma house_dot (v x y : Fin r → ℝ) :
    house v x ⬝ᵥ house v y = x ⬝ᵥ y := by
  by_cases hv : v = 0
  · simp [house,hv]
  have hp := (self_pos hv).ne'
  simp only [house,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x v]
  field_simp
  ring

private lemma house_adj (v x y : Fin r → ℝ) :
    house v x ⬝ᵥ y = x ⬝ᵥ house v y := by
  simp only [house,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x v]
  ring

private lemma house_sub (x y : Fin r → ℝ) (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    house (x-y) x = y := by
  by_cases hxy : x = y
  · simp [house,hxy]
  have hv := (self_pos (sub_ne_zero.mpr hxy)).ne'
  have he : 2 * ((x-y) ⬝ᵥ x) = (x-y) ⬝ᵥ (x-y) := by
    simp only [sub_dotProduct,dotProduct_sub,h,dotProduct_comm y x]
    ring
  rw [house,he,div_self hv,one_smul,sub_sub_cancel]

private def shorten (v x : Fin (r+1) → ℝ) (j : Fin r) := house v x j.succ

variable [Fintype ι]

private lemma iso_dot (A : Frame ι r) (d : ι → ℝ) (ha : isotropic A d)
    (x y : Fin r → ℝ) : ∑ i, d i * ((A i ⬝ᵥ x) * (A i ⬝ᵥ y)) = x ⬝ᵥ y := by
  have h : x ⬝ᵥ ((∑ i, d i • vecMulVec (A i) (A i)) *ᵥ y) = x ⬝ᵥ y := by
    rw [show (∑ i, d i • vecMulVec (A i) (A i)) = 1 from ha,one_mulVec]
  rw [← h,sum_mulVec,dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_mulVec,vecMulVec_mulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm x (A i)]
  rfl

private lemma iso_shorten (A : Frame ι (r+1)) (d : ι → ℝ) (ha : isotropic A d)
    (v : Fin (r+1) → ℝ) :
    isotropic (Matrix.of fun i j => shorten v (A i) j) d := by
  unfold isotropic
  ext j k
  have h (x : Fin (r+1) → ℝ) (l : Fin r) :
      x ⬝ᵥ house v (Pi.single l.succ 1) = shorten v x l := by
    rw [← house_adj,dotProduct_single_one]
    rfl
  have h' := iso_dot A d ha (house v (Pi.single j.succ 1)) (house v (Pi.single k.succ 1))
  rw [house_dot] at h'
  simp only [h,single_one_dotProduct,Pi.single_apply,Fin.succ_inj] at h'
  simpa only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,Matrix.of_apply,
    smul_eq_mul,Matrix.one_apply] using h'

/-- The Gram matrix after an orthogonal projection onto the pivot complement. -/
theorem pivot (A : Frame ι (r+1)) (d : ι → ℝ) (ha : isotropic A d)
    (i : ι) (hi : A i ≠ 0) :
    ∃ B : Frame ι r, isotropic B d ∧ B i = 0 ∧
      ∀ j k, B j ⬝ᵥ B k = A j ⬝ᵥ A k - (A j ⬝ᵥ A i) * (A i ⬝ᵥ A k) / (A i ⬝ᵥ A i) := by
  let t := Real.sqrt (A i ⬝ᵥ A i)
  let e : Fin (r+1) → ℝ := Pi.single 0 t
  let v := A i - e
  have ht : t^2 = A i ⬝ᵥ A i := Real.sq_sqrt (self_nn _)
  have he : house v (A i) = e := by
    apply house_sub
    simp [e,← sq,ht]
  refine ⟨Matrix.of fun j l => shorten v (A j) l, iso_shorten A d ha v, ?_, ?_⟩
  · funext l
    simp [shorten,he,e]
  intro j k
  have h : A j ⬝ᵥ A k =
      house v (A j) 0 * house v (A k) 0 + (shorten v (A j) ⬝ᵥ shorten v (A k)) := by
    rw [← house_dot v (A j) (A k)]
    exact Fin.sum_univ_succ _
  have hj : A j ⬝ᵥ A i = house v (A j) 0 * t := by
    rw [← house_dot v (A j) (A i),he]
    exact dotProduct_single _ _ _
  have hk : A i ⬝ᵥ A k = t * house v (A k) 0 := by
    rw [← house_dot v (A i) (A k),he]
    exact single_dotProduct _ _ _
  have hp := (self_pos hi).ne'
  change shorten v (A j) ⬝ᵥ shorten v (A k) = _
  rw [hj,hk,h]
  apply eq_sub_of_add_eq
  field_simp
  rw [← ht]
  ring

variable [DecidableEq ι]
omit [Fintype ι] in
section

private def place (i : ι) (J : Finset ι) : Unit ⊕ J → ↥(insert i J) :=
  Sum.elim (fun _ => ⟨i, mem_insert_self _ _⟩)
    (fun j => ⟨j.val, mem_insert_of_mem j.property⟩)

private lemma place_bijective (i : ι) (J : Finset ι) (hi : i ∉ J) :
    Function.Bijective (place i J) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (x|x) (y|y) h
    · rfl
    · have e : i = y.val := congrArg Subtype.val h
      exact (hi (e.symm ▸ y.property)).elim
    · have e : i = x.val := congrArg Subtype.val h.symm
      exact (hi (e.symm ▸ x.property)).elim
    · have e : x.val = y.val := congrArg (fun z : ↥(insert i J) => z.val) h
      exact congrArg Sum.inr (Subtype.ext e)
  · rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_coe,Fintype.card_coe,
      card_insert_of_notMem hi,add_comm]

omit [DecidableEq ι] in
private lemma row_dot {m : ℕ} (A : Frame ι m) (J : Finset ι) (j k : J) :
    rowGram A J j k = A j.val ⬝ᵥ A k.val := rfl

private lemma det_pivot (A : Frame ι (r+1)) (B : Frame ι r) (i : ι)
    (hi : A i ≠ 0)
    (h : ∀ j k, B j ⬝ᵥ B k = A j ⬝ᵥ A k -
        (A j ⬝ᵥ A i) * (A i ⬝ᵥ A k) / (A i ⬝ᵥ A i))
    (J : Finset ι) (hJ : i ∉ J) :
    (rowGram A (insert i J)).det = (A i ⬝ᵥ A i) * (rowGram B J).det := by
  let e := Equiv.ofBijective _ (place_bijective i J hJ)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => A i ⬝ᵥ A i
  let V : Matrix Unit J ℝ := Matrix.of fun _ k => A i ⬝ᵥ A k.val
  let W : Matrix J Unit ℝ := Matrix.of fun j _ => A j.val ⬝ᵥ A i
  have hp := (self_pos hi).ne'
  let : Invertible D :=
    { invOf := Matrix.of fun _ _ => (A i ⬝ᵥ A i)⁻¹
      invOf_mul_self := by
        ext j k
        simp [D,Matrix.mul_apply,hp]
      mul_invOf_self := by
        ext j k
        simp [D,Matrix.mul_apply,hp] }
  have he : (rowGram A (insert i J)).submatrix e e =
      fromBlocks D V W (rowGram A J) := by
    ext (j|j) (k|k) <;> rfl
  have hb : rowGram A J - W * ⅟D * V = rowGram B J := by
    ext j k
    rw [Matrix.sub_apply,row_dot,row_dot,h]
    simp only [Matrix.mul_apply,Fintype.sum_unique]
    change _ - ((A j.val ⬝ᵥ A i) * (A i ⬝ᵥ A i)⁻¹) * (A i ⬝ᵥ A k.val) = _
    ring
  rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks₁₁,hb,Matrix.det_unique]
  rfl

end

theorem contraction (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Contraction ι r := by
  intro A d ha i hi
  obtain ⟨B,hB,hBi,h⟩ := pivot A d ha i hi
  exact ⟨B,hB,hBi,det_pivot A B i hi h⟩

#print axioms contraction

end RA18.Volume
