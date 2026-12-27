module
public import RA18.FlagVarBounds
@[expose] public section

/-! Jacobi's complementary-minor identity via replacing selected
rows by identity rows. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

variable {ι : Type} [DecidableEq ι] {B T : Finset ι}

def incl (h : T ⊆ B) (i : T) : B := ⟨i.val,h i.property⟩

private def splitRows (h : T ⊆ B) : (↥T ⊕ ↥(B \ T)) ≃ ↥B :=
  Equiv.ofBijective (Sum.elim (incl h) (incl sdiff_subset)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : B => a.val) he))
      · have hh : x.val = y.val := congrArg Subtype.val he
        exact ((mem_sdiff.mp y.property).2 (hh ▸ x.property)).elim
      · have hh : x.val = y.val := congrArg Subtype.val he
        exact ((mem_sdiff.mp x.property).2 (hh.symm ▸ y.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : B => a.val) he))
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
      card_sdiff_of_subset h]
    exact Nat.add_sub_of_le (card_le_card h))

private def splice (T : Finset ι) (F G : Matrix B B ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => if i.val ∈ T then F i j else G i j

private theorem splice_mul (T : Finset ι) (F G H : Matrix B B ℝ) :
    splice T F G * H = splice T (F*H) (G*H) := by
  ext i j : 1
  by_cases hi : i.val ∈ T <;> simp [splice,Matrix.mul_apply,hi]

private theorem splice_left (h : T ⊆ B) (F : Matrix B B ℝ) :
    (splice T F 1).det = (F.submatrix (incl h) (incl h)).det := by
  let e := splitRows h
  let g : ↥(B \ T) → ↥B := incl sdiff_subset
  have he : (splice T F 1).submatrix e e =
      fromBlocks (F.submatrix (incl h) (incl h)) (F.submatrix (incl h) g) 0 1 := by
    ext (i|i) (j|j) : 1
    · change (if i.val ∈ T then _ else _) = _
      rw [ite_eq_left i.property]
      rfl
    · change (if i.val ∈ T then _ else _) = _
      rw [ite_eq_left i.property]
      rfl
    · have hn : g i ≠ incl h j := by
        intro he
        have hh : i.val = j.val := congrArg Subtype.val he
        exact (mem_sdiff.mp i.property).2 (hh.symm ▸ j.property)
      change (if i.val ∈ T then F (g i) (incl h j) else (1:Matrix B B ℝ) (g i) (incl h j)) = 0
      simp [hn,(mem_sdiff.mp i.property).2]
    · change (if i.val ∈ T then F (g i) (g j) else (1:Matrix B B ℝ) (g i) (g j)) =
        (1:Matrix ↥(B \ T) ↥(B \ T) ℝ) i j
      have hi : g i = g j ↔ i = j :=
        ⟨fun h => Subtype.ext (congrArg (fun a : B => a.val) h),fun h => congrArg g h⟩
      rw [ite_eq_right (mem_sdiff.mp i.property).2,Matrix.one_apply,Matrix.one_apply]
      simp only [hi]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₂₁,det_one,mul_one]

private theorem splice_right (h : T ⊆ B) (F : Matrix B B ℝ) :
    (splice T 1 F).det =
      (F.submatrix (incl (sdiff_subset : B \ T ⊆ B)) (incl sdiff_subset)).det := by
  let e := splitRows h
  let g : ↥(B \ T) → ↥B := incl sdiff_subset
  have he : (splice T 1 F).submatrix e e =
      fromBlocks 1 0 (F.submatrix g (incl h)) (F.submatrix g g) := by
    ext (i|i) (j|j) : 1
    · change (if i.val ∈ T then (1:Matrix B B ℝ) (incl h i) (incl h j) else _) =
        (1:Matrix T T ℝ) i j
      have hi : incl h i = incl h j ↔ i = j :=
        ⟨fun h => Subtype.ext (congrArg (fun a : B => a.val) h),fun e => congrArg (incl h) e⟩
      rw [ite_eq_left i.property,Matrix.one_apply,Matrix.one_apply]
      simp only [hi]
    · have hn : incl h i ≠ g j := by
        intro he
        have hh : i.val = j.val := congrArg Subtype.val he
        exact (mem_sdiff.mp j.property).2 (hh ▸ i.property)
      change (if i.val ∈ T then (1:Matrix B B ℝ) (incl h i) (g j) else _) = 0
      simp [hn,i.property]
    · change (if i.val ∈ T then _ else _) = _
      rw [ite_eq_right (mem_sdiff.mp i.property).2]
      rfl
    · change (if i.val ∈ T then _ else _) = _
      rw [ite_eq_right (mem_sdiff.mp i.property).2]
      rfl
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₁₂,det_one,one_mul]

theorem jacobi (h : T ⊆ B) (F : Matrix B B ℝ) (hf : F.det ≠ 0) :
    (F⁻¹.submatrix (incl h) (incl h)).det * F.det =
      (F.submatrix (incl (sdiff_subset : B \ T ⊆ B)) (incl sdiff_subset)).det := by
  rw [← splice_left h,← det_mul,splice_mul,nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hf),
    one_mul,splice_right h]

#print axioms jacobi
end RA18.Volume.FlagVar
