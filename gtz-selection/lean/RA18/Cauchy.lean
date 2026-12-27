module
public import RA18.CauchyDefs
@[expose] public section

/-! Principal-minor expansions, stability and inclusion probabilities
for a projection determinantal measure of arbitrary rank. -/
open Matrix Finset Polynomial
noncomputable section
namespace RA18.Volume
variable {ι : Type} {r : ℕ} {R : Type} [CommRing R]
variable [Fintype ι] [DecidableEq ι]

private def minors (M : Matrix ι ι R) (k : ℕ) :=
  ∑ S ∈ powersetCard k univ,
    (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det

private lemma minors_coeff (M : Matrix ι ι R) (k : ℕ) :
    (1 + (X : R[X]) • M.map C).det.coeff k = minors M k :=
  Matrix.coeff_det_one_add_X_smul_eq_sum_minors _ _

private lemma minors_comm (A : Matrix ι (Fin r) R)
    (B : Matrix (Fin r) ι R) (k : ℕ) :
    minors (B * A) k = minors (A * B) k := by
  rw [← minors_coeff,← minors_coeff,Matrix.map_mul,Matrix.map_mul,
    ← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]

private lemma minors_top (M : Matrix ι ι R) :
    minors M (Fintype.card ι) = M.det := by
  unfold minors
  rw [← card_univ,powersetCard_self,sum_singleton]
  let e : (univ : Finset ι) ≃ ι :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩
  exact det_submatrix_equiv_self e M

private lemma minor_diag (A : Matrix ι (Fin r) R) (c : ι → R) (J : Finset ι) :
    ((diagonal c * (A * Aᵀ)).submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).det =
      (∏ i ∈ J, c i) * (rowGram A J).det := by
  have he : (diagonal c * (A * Aᵀ)).submatrix (Subtype.val : J → ι) (Subtype.val : J → ι) =
      diagonal (fun i : J => c i) * rowGram A J := by
    ext i j
    rw [submatrix_apply,diagonal_mul,diagonal_mul]
    rfl
  rw [he,det_mul,det_diagonal,prod_coe_sort]

private lemma minors_padded (A : Matrix ι (Fin r) R) (d : ι → R) (k : ℕ) :
    minors (∑ i, d i • vecMulVec (A i) (A i)) k =
      ∑ J ∈ powersetCard k univ, (∏ i ∈ J, d i) * (rowGram A J).det := by
  have h : ∑ i, d i • vecMulVec (A i) (A i) = Aᵀ * (diagonal d * A) := by
    ext a b
    rw [Matrix.sum_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagonal_mul,transpose_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    ring
  rw [h,minors_comm,Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun J _ => minor_diag A d J

lemma minors_gram_sum (A : Matrix ι (Fin r) R) (d : ι → R) (S : Finset ι) (k : ℕ) :
    (1 + (X : R[X]) • (∑ i ∈ S, d i • vecMulVec (A i) (A i)).map C).det.coeff k =
      ∑ J ∈ powersetCard k S, (∏ i ∈ J, d i) * (rowGram A J).det := by
  let c := fun i => if i ∈ S then d i else 0
  have hf : powersetCard k S =
      (powersetCard k (univ : Finset ι)).filter (fun J => J ⊆ S) := by
    ext J
    simp [mem_powersetCard,and_comm]
  have hg : ∑ i ∈ S, d i • vecMulVec (A i) (A i) =
      ∑ i, c i • vecMulVec (A i) (A i) := by
    simp [c,ite_smul]
  rw [hg,minors_coeff,minors_padded,hf,sum_filter]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hJ : J ⊆ S
  · rw [ite_eq_left hJ]
    exact congrArg (· * (rowGram A J).det) (prod_congr rfl fun i hi => ite_eq_left (hJ hi))
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hJ
  rw [ite_eq_right hJ,prod_eq_zero hi (show c i = 0 from ite_eq_right hi'),zero_mul]

theorem det_gram_sum (A : Matrix ι (Fin r) R) (d : ι → R) (S : Finset ι) :
    (∑ i ∈ S, d i • vecMulVec (A i) (A i)).det =
      ∑ J ∈ powersetCard r S, (∏ i ∈ J, d i) * (rowGram A J).det := by
  rw [← minors_gram_sum,minors_coeff]
  simpa only [Fintype.card_fin] using
    (minors_top (∑ i ∈ S, d i • vecMulVec (A i) (A i))).symm

omit [Fintype ι] in
lemma gram_det_eq (A : Frame ι r) (S : Finset ι) (hS : S.card = r) :
    (realGram A S).det = (rowGram A S).det := by
  let B := A.submatrix (Subtype.val : S → ι) id
  have h : realGram A S = ∑ i, (1 : ℝ) • vecMulVec (B i) (B i) := by
    rw [realGram,← sum_coe_sort]
    simp only [one_smul]
    rfl
  have hp : powersetCard r (univ : Finset S) = {univ} := by
    simpa only [card_univ,Fintype.card_coe,hS] using powersetCard_self (univ : Finset S)
  rw [h,det_gram_sum,hp,sum_singleton,prod_const_one,one_mul]
  let e : (univ : Finset S) ≃ S :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩
  exact det_submatrix_equiv_self e (rowGram A S)

omit [Fintype ι] in
lemma rowGram_map {D : Type} [CommRing D] (A : Matrix ι (Fin r) R)
    (f : R →+* D) (S : Finset ι) :
    (rowGram (A.map f) S).det = f (rowGram A S).det := by
  rw [f.map_det,RingHom.mapMatrix_apply]
  have hm : (A * Aᵀ).map f = A.map f * (A.map f)ᵀ := by
    rw [Matrix.map_mul]
    rfl
  exact congrArg Matrix.det (congrArg
    (fun M => M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) hm.symm)

open Complex

omit [Fintype ι] [DecidableEq ι] in
lemma gram_cast_all (A : Frame ι r) (S : Finset ι) :
    (gram A S).det = ((realGram A S).det : ℂ) := by
  simpa [sample] using sample_real A S 0

/-- Cauchy--Binet for the generating polynomial, allowing arbitrary row deletions. -/
theorem pmass_binet (A : Frame ι r) (d : ι → ℝ) (s : Finset ι) (y : ι → ℂ) :
    (∑ i ∈ s, ((d i : ℂ) * y i) • rankOne A i).det =
      ∑ S ∈ powersetCard r s, (pmass A d S : ℂ) * ∏ i ∈ S, y i := by
  apply (det_gram_sum (A.map ofRealHom) (fun i => (d i : ℂ) * y i) s).trans
  apply Finset.sum_congr rfl
  intro S hS
  rw [prod_mul_distrib,rowGram_map,pmass,gram_det_eq A S (mem_powersetCard.mp hS).2,
      ofReal_mul,ofReal_prod]
  change _ * ((rowGram A S).det : ℂ) = _
  ring

theorem pmass_hereditary (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    Hereditary r (pmass A d) := by
  intro s hs y hy
  obtain ⟨S,hS,hpos⟩ := hs
  rw [← pmass_binet]
  intro h
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hzero : (star v ⬝ᵥ ((∑ i ∈ s, ((d i:ℂ)*y i) • rankOne A i) *ᵥ v)).im = 0 := by
    rw [he]; simp
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,rank_eval,
    smul_eq_mul,im_sum,mul_im,ofReal_re,ofReal_im,mul_zero,zero_mul,add_zero,zero_add] at hzero
  have hnone := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ s) => mul_nonneg (mul_pos (hd i) (show 0 < (y i).im from hy i)).le
      (normSq_nonneg (row A i ⬝ᵥ v)))).mp hzero
  have heq : (gram A S) *ᵥ v = 0 := by
    rw [gram,sum_mulVec]
    apply Finset.sum_eq_zero
    intro i hi
    have hi0 := hnone i ((mem_powersetCard.mp hS).1 hi)
    have hne := (mul_pos (hd i) (show 0 < (y i).im from hy i)).ne'
    have hh := normSq_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hne)
    rw [rankOne,vecMulVec_mulVec,hh]
    simp
  have hz := exists_mulVec_eq_zero_iff.mp (show ∃ v, v ≠ 0 ∧ (gram A S) *ᵥ v = 0 from ⟨v,hv,heq⟩)
  rw [gram_cast_all,ofReal_eq_zero] at hz
  simp [pmass,hz] at hpos


private lemma expanded_base (A : Frame ι r) (d : ι → ℝ)
    (hn : ∑ i, d i • vecMulVec (A i) (A i) = 1) (J : Finset ι) :
    1 + (X : ℝ[X]) • (∑ i ∈ J, d i • vecMulVec (A i) (A i)).map C =
      ∑ i, (C (d i) * (if i ∈ J then X+1 else 1)) •
        vecMulVec ((A.map C) i) ((A.map C) i) := by
  let v (i : ι) := vecMulVec ((A.map C) i) ((A.map C) i)
  have hh (S : Finset ι) : (∑ i ∈ S, d i • vecMulVec (A i) (A i)).map C =
      ∑ i ∈ S, C (d i) • v i := by
    ext j k
    simp [v,Matrix.sum_apply,vecMulVec]
  have he : ∑ i, C (d i) • v i = 1 := by
    rw [← hh,hn]
    ext i j
    simp [Matrix.one_apply,apply_ite]
  have hi : ∑ i ∈ J, C (d i) • v i =
      ∑ i, if i ∈ J then C (d i) • v i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hh J,← he,hi,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ J
  · simp only [h,ite_true,smul_smul]
    rw [mul_add,mul_one,add_smul,mul_comm X,add_comm]
  simp [h,v]

omit [Fintype ι] in
private lemma pick_coeff (x : ℝ) (J S : Finset ι) :
    (C x * (X + 1)^(S ∩ J).card).coeff J.card = if J ⊆ S then x else 0 := by
  have he (n : ℕ) : ((X + 1 : ℝ[X])^n).coeff J.card = n.choose J.card := by
    simpa using coeff_X_add_C_pow (1 : ℝ) n J.card
  rw [coeff_C_mul,he]
  by_cases h : J ⊆ S
  · simp [h]
  have hlt : (S ∩ J).card < J.card := by
    by_contra! hle
    exact h (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hle))
  simp [h,Nat.choose_eq_zero_of_lt hlt]

/-- Inclusion marginal of a projection determinantal measure. -/
theorem pmass_marginal (A : Frame ι r) (d : ι → ℝ)
    (hn : ∑ i, d i • vecMulVec (A i) (A i) = 1) (J : Finset ι) :
    ∑ S ∈ powersetCard r univ with J ⊆ S, pmass A d S =
      (∏ i ∈ J, d i) * (rowGram A J).det := by
  have hm := minors_gram_sum A d J J.card
  rw [powersetCard_self,sum_singleton,expanded_base A d hn,det_gram_sum,
    finsetSum_coeff] at hm
  rw [← hm,sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← pick_coeff,pmass,gram_det_eq _ _ (mem_powersetCard.mp hS).2,
    prod_mul_distrib,prod_ite_mem,prod_const,rowGram_map,map_mul,map_prod]
  ring_nf

private lemma charpoly_minus (M : Matrix (Fin r) (Fin r) ℂ) (k : ℕ) (hk : k ≤ r) :
    (-M).charpoly.coeff (r-k) = minors M k := by
  have h := Matrix.charpoly_coeff_eq_sum_minors (-M) k (by simpa using hk)
  rw [Fintype.card_fin,Finset.mul_sum] at h
  rw [h,minors]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [submatrix_neg,Pi.neg_apply]
  rw [det_neg,Fintype.card_coe,(mem_powersetCard.mp hS).2,
    ← mul_assoc,← mul_pow]
  simp

theorem sample_expansion (A : Frame ι r) (S : Finset ι) (t : ℂ) :
    sample A S t = ∑ j ∈ range (r+1), (-t)^(r-j) *
      ∑ J ∈ powersetCard j S, ((rowGram A J).det : ℂ) := by
  have ht : sample A S t = eval (-t) (-gram A S).charpoly := by
    rw [eval_charpoly,sample,sub_neg_eq_add,add_comm]
    simp [sub_eq_add_neg,scalar_apply,← smul_one_eq_diagonal]
  rw [ht,Polynomial.eval_eq_sum_range,charpoly_natDegree_eq_dim,Fintype.card_fin,
    ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,charpoly_minus _ _ hj',mul_comm,← minors_coeff]
  congr 1
  have hg : gram A S =
      ∑ i ∈ S, (1 : ℂ) • vecMulVec ((A.map ofRealHom) i) ((A.map ofRealHom) i) := by
    simp only [one_smul]
    rfl
  rw [hg,minors_gram_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [prod_const_one,one_mul,rowGram_map]
  rfl

end RA18.Volume
