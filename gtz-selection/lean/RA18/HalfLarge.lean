module
public import RA18.HalfDefs
@[expose] public section

/-! Transferring a selection with at least as many missing main pairs as
parent columns. -/
open Matrix Finset Module
noncomputable section
namespace RA18.Half

variable {M k : ℕ} {B h : ℝ}

private lemma pairUpper (S : Finset (Fin M × Bool)) (x : Fin M → ℝ) :
    ∑ p ∈ S, (x p.1)^2 ≤ x ⬝ᵥ x + ∑ i ∈ both S, (x i)^2 := by
  have hs : univ.filter (fun p => p ∈ S) = S := by ext; simp
  calc
    _ = ∑ p : Fin M × Bool, if p ∈ S then (x p.1)^2 else 0 := by
      rw [← sum_filter,hs]
    _ ≤ _ := by
      rw [Fintype.sum_prod_type,dotProduct,both,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [Fintype.sum_bool,← sq]
      by_cases ht : (i,true) ∈ S <;> by_cases hf : (i,false) ∈ S <;>
        simp [ht,hf,sq_nonneg]

private lemma measured (S : Finset (Fin M × Bool))
    (U : Frame (Fin M) k) (ho : ortho U) (hl : ∀ i, (U * Uᵀ) i i ≤ h)
    (hb : 0 < B) (hw : ∀ x, Uᵀ *ᵥ x = 0 → x ⬝ᵥ x ≤ B * ∑ p ∈ S, (x p.1)^2)
    (v : Fin M → ℝ) (hv : ∀ p ∈ S, v p.1 = 0) :
    v ⬝ᵥ v ≤ (1 + B * (1 + (both S).card * h)) * ((Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v)) := by
  let z := Uᵀ *ᵥ v
  let u := U *ᵥ z
  let x := v-u
  have hu : u ⬝ᵥ u = z ⬝ᵥ z := norm_eq ho z
  have hx : Uᵀ *ᵥ x = 0 := by
    unfold x u
    rw [mulVec_sub,mulVec_mulVec,show Uᵀ * U = 1 from ho,one_mulVec]
    exact sub_self _
  have hxx : x ⬝ᵥ x = v ⬝ᵥ v - z ⬝ᵥ z := by
    have hcross : v ⬝ᵥ u = z ⬝ᵥ z := by
      unfold u
      rw [dotProduct_mulVec,← mulVec_transpose]
    unfold x
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u v,hcross,hu,sub_self,sub_zero]
  have row (i : Fin M) : (u i)^2 ≤ h * (z ⬝ᵥ z) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hl i) (self_nn z))
    simpa only [u,mulVec,dotProduct,Matrix.mul_apply,transpose_apply,sq] using
      sum_mul_sq_le_sq_mul_sq univ (U i) z
  have hdup : ∑ i ∈ both S, (u i)^2 ≤ (both S).card * h * (z ⬝ᵥ z) := by
    apply (sum_le_sum (s := both S) (fun i _ => row i)).trans
    simp only [sum_const,nsmul_eq_mul,mul_assoc,le_refl]
  have he : ∑ p ∈ S, (x p.1)^2 = ∑ p ∈ S, (u p.1)^2 := by
    apply sum_congr rfl
    intro p hp
    simp only [x,Pi.sub_apply,hv p hp,zero_sub,neg_sq]
  have hh := hw x hx
  rw [he,hxx] at hh
  have ha := (pairUpper S u).trans (add_le_add le_rfl hdup)
  rw [hu] at ha
  have hfinal := hh.trans (mul_le_mul_of_nonneg_left ha hb.le)
  change v ⬝ᵥ v ≤ (1 + B * (1 + (both S).card * h)) * (z ⬝ᵥ z)
  linarith only [hfinal]

private lemma transposeEnergy (P : Frame (Fin k) k)
    (hh : ∀ y, y ⬝ᵥ y ≤ B * ((Pᵀ *ᵥ y) ⬝ᵥ (Pᵀ *ᵥ y))) :
    ∀ x, x ⬝ᵥ x ≤ B * ((P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
  have hd : Pᵀ.det ≠ 0 := by
    intro hz
    obtain ⟨y,hy,he⟩ := exists_mulVec_eq_zero_iff.mpr hz
    have hh' := hh y
    rw [he,zero_dotProduct,mul_zero] at hh'
    exact (self_pos hy).not_ge hh'
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let z := (Pᵀ)⁻¹ *ᵥ x
  have hz : Pᵀ *ᵥ z = x := by
    unfold z
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hcross : z ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,hz]
  have hcs : (z ⬝ᵥ (P *ᵥ x))^2 ≤ (z ⬝ᵥ z) * ((P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ z (P *ᵥ x)
  rw [hcross] at hcs
  have h := hh z
  rw [hz] at h
  have hfinal := hcs.trans (mul_le_mul_of_nonneg_right h (self_nn _))
  apply le_of_mul_le_mul_right _ (self_pos hx)
  linarith only [hfinal]

/-- If at least the parent rank of main pairs have been missed, every successful
selection misses exactly that many. The missed labels give the parent basis. -/
theorem large (S : Finset (Fin M × Bool)) (hs : k ≤ (miss S).card)
    (U : Frame (Fin M) k) (ho : ortho U) (hl : ∀ i, (U * Uᵀ) i i ≤ h)
    (hb : 0 < B) (hw : ∀ x, Uᵀ *ᵥ x = 0 → x ⬝ᵥ x ≤ B * ∑ p ∈ S, (x p.1)^2) :
    (miss S).card ≤ k ∧ Uniform.Wins U (1 + B * (1 + (both S).card * h)) := by
  let e : Fin (miss S).card ↪ Fin M := ((miss S).orderEmbOfFin rfl).toEmbedding
  let J : Frame (Fin M) (miss S).card := (1 : Matrix (Fin M) (Fin M) ℝ).submatrix id e
  have hJ : ortho J := by
    unfold ortho J
    rw [transpose_submatrix,transpose_one,← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul,submatrix_one _ e.injective]
  have hrow : Uᵀ * J = (U.submatrix e id)ᵀ := by
    unfold J
    exact Matrix.mul_submatrix_one (Equiv.refl _) e Uᵀ
  have hbound (y : Fin (miss S).card → ℝ) :
      y ⬝ᵥ y ≤ (1 + B * (1 + (both S).card * h)) *
        (((U.submatrix e id)ᵀ *ᵥ y) ⬝ᵥ ((U.submatrix e id)ᵀ *ᵥ y)) := by
    rw [← hrow,← mulVec_mulVec,← norm_eq hJ y]
    apply measured S U ho hl hb hw
    intro p hp
    have hne (j) : p.1 ≠ e j := by
      have hmem : e j ∈ miss S := (miss S).orderEmbOfFin_mem rfl j
      intro heq
      rw [← heq] at hmem
      obtain ⟨i,b⟩ := p
      cases b <;> simp [miss,hp] at hmem
    simp [J,mulVec,dotProduct,hne]
  have hinj : Function.Injective ((U.submatrix e id)ᵀ).mulVecLin := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro y hy
    by_contra hm
    have hh := hbound y
    rw [mulVecLin_apply] at hy
    rw [hy,zero_dotProduct,mul_zero] at hh
    exact (self_pos hm).not_ge hh
  have hle : (miss S).card ≤ k := by
    simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hinj
  refine ⟨hle,?_⟩
  have heq := le_antisymm hs hle
  subst k
  exact ⟨e,transposeEnergy _ hbound⟩

#print axioms large

end RA18.Half

