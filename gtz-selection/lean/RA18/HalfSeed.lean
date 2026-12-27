module
public import RA18.HalfDefs
@[expose] public section

/-! Balanced groups for the two auxiliary layers. The parent frame can
have arbitrary leverage scores, including zeros. -/
open Matrix Finset
noncomputable section

namespace RA18.Half
variable {n k N L : ℕ}

/-- Uniform repetition with the source labels kept explicit. -/
private lemma copies {d : ℕ} (U : Frame (Fin n) k) (ho : ortho U) (hd : 0 < d)
    (E : Fin (d*n) ≃ Fin d × Fin n) :
    ∃ A : Frame (Fin (d*n)) k, ortho A ∧
      (∀ i, (A * Aᵀ) i i = (U * Uᵀ) (E i).2 (E i).2 / (d:ℝ)) ∧
      ∀ B : ℝ, Uniform.Wins A B → Uniform.Wins U (B/d) := by
  let f := fun i => (E i).2
  let c : ℝ := (Real.sqrt d)⁻¹
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : c * c = (d:ℝ)⁻¹ := by
    rw [← sq]
    exact (inv_pow _ _).trans (congrArg Inv.inv (Real.sq_sqrt hd'.le))
  let A : Frame (Fin (d*n)) k := c • U.submatrix f id
  refine ⟨A,?_,?_,?_⟩
  · ext i j
    simp only [A,Matrix.mul_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul,
      submatrix_apply,id_eq]
    change (∑ l, (fun p : Fin d × Fin n => c * U p.2 i * (c * U p.2 j)) (E l)) = _
    rw [Equiv.sum_comp E (fun p : Fin d × Fin n => c * U p.2 i * (c * U p.2 j)),
      Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have eq : (∑ l, c * U l i * (c * U l j)) = (c*c) * (Uᵀ * U) i j := by
      rw [Matrix.mul_apply,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [transpose_apply]
      ring
    rw [eq,hc,← mul_assoc,mul_inv_cancel₀ hd'.ne',one_mul,show Uᵀ * U = 1 from ho]
  · intro i
    simp only [A,f,Matrix.mul_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul,
      submatrix_apply,id_eq,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← hc]
    ring
  rintro B ⟨e,he⟩
  have hdet : (rows A e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize he x
    rw [hz,zero_dotProduct,mul_zero] at he
    exact (self_pos hx).not_ge he
  have hi : Function.Injective (f ∘ e) := by
    intro i j hij
    by_contra hne
    refine hdet (det_zero_of_row_eq hne ?_)
    funext l
    change c * U (f (e i)) l = c * U (f (e j)) l
    rw [show f (e i) = f (e j) from hij]
  let g : Fin k ↪ Fin n := ⟨f ∘ e,hi⟩
  refine ⟨g,fun x => ?_⟩
  have eq : rows A e = c • rows U g := rfl
  specialize he x
  rw [eq,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc c c,hc,← mul_assoc,← div_eq_mul_inv] at he
  exact he

private lemma identity_copies (hk : 0 < k) (hd : k ∣ N) (hN : 0 < N) :
    ∃ W : Frame (Fin N) k, ortho W ∧
      ∀ j, (W * Wᵀ) j j = (Real.sqrt ((k:ℝ)/N))^2 := by
  obtain ⟨d,he⟩ := hd
  rw [mul_comm] at he
  subst N
  have hd : 0 < d := Nat.pos_of_mul_pos_right hN
  let I : Frame (Fin k) k := 1
  obtain ⟨W,hw,hdg,_⟩ := copies I (by simp [I,ortho]) hd finProdFinEquiv.symm
  refine ⟨W,hw,fun j => ?_⟩
  rw [hdg,Real.sq_sqrt (by positivity),Nat.cast_mul]
  simp only [I,transpose_one,Matrix.mul_one,Matrix.one_apply_eq]
  field_simp

private lemma diag_le (U : Frame (Fin n) k) (ho : ortho U) (i : Fin n) :
    (U * Uᵀ) i i ≤ 1 := by
  have h : (U i ⬝ᵥ U i) * (U i ⬝ᵥ U i) ≤ U i ⬝ᵥ U i := by
    have hs := single_le_sum (s := univ) (f := fun j => (U *ᵥ U i) j * (U *ᵥ U i) j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
    exact hs.trans_eq (RA18.norm_eq ho (U i))
  change U i ⬝ᵥ U i ≤ 1
  nlinarith

private lemma group_total (E : Fin (N*L*n) ≃ Fin (N*L) × Fin n)
    (J : Fin (N*L) ≃ Fin N × Fin L) (f : Fin n → ℝ) (j : Fin N) :
    ∑ i ∈ univ.filter (fun i => (J (E i).1).1 = j), f (E i).2 =
      (L:ℝ) * ∑ l, f l := by
  rw [sum_filter]
  rw [E.sum_comp (fun p : Fin (N*L) × Fin n => if (J p.1).1 = j then f p.2 else 0),
    Fintype.sum_prod_type]
  rw [J.sum_comp (fun q : Fin N × Fin L => ∑ l, if q.1 = j then f l else 0),
    Fintype.sum_prod_type]
  simp [nsmul_eq_mul,sum_ite_irrel]

/-- Repeat the parent N L times in N groups of L full copies each.
The auxiliary frame consists of N/k scaled copies of the identity. -/
theorem seed (U : Frame (Fin n) k) (ho : ortho U) (hk : 0 < k) (hn : k < n)
    (hd : k ∣ N) (hN : 0 < N) (hL : 0 < L) :
    ∃ (A : Frame (Fin (N*L*n)) k) (W : Frame (Fin N) k)
      (c : Fin (N*L*n) → ℝ) (g : Fin (N*L*n) → Fin N),
      ortho A ∧ ortho W ∧
      (∀ j, (W * Wᵀ) j j = (Real.sqrt ((k:ℝ)/N))^2) ∧
      (∀ i, (A * Aᵀ) i i = (c i)^2) ∧
      (∀ i, (A * Aᵀ) i i ≤ 1/((N:ℝ)*L)) ∧
      groups c g (Real.sqrt ((k:ℝ)/N)) ∧
      ∀ B : ℝ, 0 < B → Uniform.Wins A B → Uniform.Wins U (B/((N:ℝ)*L)) := by
  let E : Fin (N*L*n) ≃ Fin (N*L) × Fin n := finProdFinEquiv.symm
  let J : Fin (N*L) ≃ Fin N × Fin L := finProdFinEquiv.symm
  let g := fun i => (J (E i).1).1
  have hsize : 0 < N*L*n := Nat.mul_pos (Nat.mul_pos hN hL) (hk.trans hn)
  obtain ⟨A,ha,hdiag,hpull⟩ := copies U ho (Nat.pos_of_mul_pos_right hsize) E
  obtain ⟨W,hw,hwd⟩ := identity_copies hk hd hN
  let c := fun i => Real.sqrt ((A * Aᵀ) i i)
  have hc (i) : (A * Aᵀ) i i = (c i)^2 :=
    (Real.sq_sqrt (show 0 ≤ (A * Aᵀ) i i from self_nn (A i))).symm
  refine ⟨A,W,c,g,ha,hw,hwd,hc,?_,?_,?_⟩
  · intro i
    rw [hdiag,Nat.cast_mul]
    exact div_le_div_of_nonneg_right (diag_le U ho _) (by positivity)
  · intro j
    simp_rw [← hc,hdiag]
    rw [group_total E J (fun i => (U * Uᵀ) i i / ((N*L:ℕ):ℝ)) j,← sum_div]
    have ht : ∑ i, (U * Uᵀ) i i = (k:ℝ) := by
      change Matrix.trace (U * Uᵀ) = _
      rw [trace_mul_comm,show Uᵀ * U = 1 from ho,trace_one,Fintype.card_fin]
    rw [ht,Real.sq_sqrt (by positivity),Nat.cast_mul]
    field_simp
  intro B _ h
  simpa only [Nat.cast_mul] using hpull B h

#print axioms seed
end RA18.Half
