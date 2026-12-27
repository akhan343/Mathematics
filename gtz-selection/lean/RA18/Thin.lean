module
public import RA18.Aspect
@[expose] public section

/-! Uniform repetition preserves the normalized selection obstruction
and makes all projection diagonals uniformly small. -/

open Matrix Finset
noncomputable section
namespace RA18.Uniform

private lemma projection_diagonal {n r : ℕ} {U : Frame (Fin n) r}
    (ho : ortho U) (i : Fin n) : (U * Uᵀ) i i ≤ 1 := by
  have h : (U i ⬝ᵥ U i) * (U i ⬝ᵥ U i) ≤ U i ⬝ᵥ U i := by
    have hs := single_le_sum (s := univ) (f := fun j => (U *ᵥ U i) j * (U *ᵥ U i) j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
    exact hs.trans_eq (RA18.norm_eq ho (U i))
  change U i ⬝ᵥ U i ≤ 1
  nlinarith

/-- Replace each row by d copies scaled by the reciprocal square root of d.
Any selection satisfying a positive spectral bound is independent and uses
distinct source labels. The diagonal entries remain rational. -/
theorem thin {n r : ℕ} (hr : 0 < r) (hn : r < n) (U : Frame (Fin n) r) (ho : ortho U)
    (hq : ∀ i, ∃ q : ℚ, (q:ℝ) = (U * Uᵀ) i i) (d : ℕ) (hd : 0 < d) :
    ∃ V : Frame (Fin (d*n)) r, ortho V ∧
      (∀ i, ∃ q : ℚ, (q:ℝ) = (V * Vᵀ) i i) ∧
      (∀ i, (V * Vᵀ) i i ≤ 1/(d:ℝ)) ∧
      ((∀ i, (U * Uᵀ) i i = (r:ℝ)/n) →
        ∀ i, (V * Vᵀ) i i = (r:ℝ)/((d*n:ℕ):ℝ)) ∧
      ∀ B : ℝ, 0 < B →
        (∃ e : Fin r ↪ Fin (d*n), ∀ x,
          x ⬝ᵥ x ≤ B * ((rows V e *ᵥ x) ⬝ᵥ (rows V e *ᵥ x))) →
        ∃ e : Fin r ↪ Fin n, ∀ x,
          x ⬝ᵥ x ≤ (B / d) * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  let E : Fin (d*n) ≃ Fin d × Fin n := finProdFinEquiv.symm
  let f := fun i => (E i).2
  let c : ℝ := (Real.sqrt d)⁻¹
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : c * c = (d:ℝ)⁻¹ := by
    rw [← sq]
    exact (inv_pow _ _).trans (congrArg Inv.inv (Real.sq_sqrt hd'.le))
  let V : Frame (Fin (d*n)) r := c • U.submatrix f id
  have hdiag (i) : (V * Vᵀ) i i = (U * Uᵀ) (f i) (f i) / (d:ℝ) := by
    simp only [V, Matrix.mul_apply, transpose_apply, Matrix.smul_apply,
      smul_eq_mul, submatrix_apply, id_eq, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← hc]
    ring
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [V, Matrix.mul_apply, transpose_apply, Matrix.smul_apply,
      smul_eq_mul, submatrix_apply, id_eq]
    change (∑ l, (fun p : Fin d × Fin n => c * U p.2 i * (c * U p.2 j)) (E l)) = _
    rw [Equiv.sum_comp E (fun p : Fin d × Fin n => c * U p.2 i * (c * U p.2 j)),
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have eq : (∑ k, c * U k i * (c * U k j)) = (c*c) * (Uᵀ * U) i j := by
      rw [Matrix.mul_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [transpose_apply]
      ring
    rw [eq, hc, ← mul_assoc, mul_inv_cancel₀ hd'.ne', one_mul, show Uᵀ * U = 1 from ho]
  · intro i
    obtain ⟨q,h⟩ := hq (f i)
    exact ⟨q/d, by rw [hdiag, Rat.cast_div, Rat.cast_natCast, h]⟩
  · intro i
    rw [hdiag]
    exact div_le_div_of_nonneg_right (projection_diagonal ho _) hd'.le
  · intro hu i
    rw [hdiag, hu, Nat.cast_mul]
    field_simp
  · rintro B _ ⟨e, he⟩
    have hdet : (rows V e).det ≠ 0 := by
      intro hz
      obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
      specialize he x
      rw [hz,zero_dotProduct,mul_zero] at he
      exact (self_pos hx).not_ge he
    have hi : Function.Injective (f ∘ e) := by
      intro i j hij
      by_contra hne
      refine hdet (det_zero_of_row_eq hne ?_)
      funext k
      change c * U (f (e i)) k = c * U (f (e j)) k
      rw [show f (e i) = f (e j) from hij]
    let g : Fin r ↪ Fin n := ⟨f ∘ e, hi⟩
    refine ⟨g, fun x => ?_⟩
    have eq : rows V e = c • rows U g := rfl
    specialize he x
    rw [eq, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc c c, hc, ← mul_assoc, ← div_eq_mul_inv] at he
    exact he

#print axioms thin

end RA18.Uniform
