module
public import RA18.Contact
@[expose] public section

/-! A weighted principal determinant obstruction. All size-r row sets
are tested. A zero determinant suffices because the total mass is
strictly below one and a strict comparison can be required. -/
noncomputable section
open Matrix Finset
namespace RA18.Seven
variable {n r : ℕ}

lemma of_no_strict {A : Frame (Fin n) r} (ha : full A)
    (hr : 0 < r) (hn : r < n) {w : Fin n → ℝ}
    (hs : Contact.mass w < 1) (hf : Contact.Feasible A w) :
    ¬Band r := by
  intro h
  obtain ⟨h1,h2,h3⟩ := Contact.inflation (by simp; omega) hf hs
  obtain ⟨t,ht,he⟩ := weighted_of_uniform A ha (by simp [hn])
      (fun m hm => h m r hr hm (min_le_left _ _)) (Contact.inflate w) h2 h3.le
  apply Contact.forbidden hf (by simp; omega) univ t ht (Contact.inflate w) _ he
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, (A *ᵥ x) i ≠ 0 := by
    by_contra! hh
    exact hx (ha (by rw [mulVec_zero]; exact funext hh))
  exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_right (h1 i) (sq_pos_of_ne_zero hi)⟩

lemma swap (B : Matrix (Fin r) (Fin r) ℝ) :
    (Bᵀ * B - 1).det = (B * Bᵀ - 1).det := by
  have eq := det_one_add_mul_comm (-Bᵀ) B
  rw [neg_mul, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at eq
  rw [← neg_sub 1 (Bᵀ * B),← neg_sub 1 (B * Bᵀ),det_neg,det_neg,eq]

lemma strict_subset (A : Frame (Fin n) r) (S : Contact.Choice (Fin n) r)
    (hs : ∀ x, x ≠ 0 → x ⬝ᵥ x < Contact.sample A S.val x) :
    ∃ e : Fin r ↪ Fin n, 0 < (rows A e * (rows A e)ᵀ - 1).det := by
  let E := (equivFinOfCardEq S.property).symm
  let e : Fin r ↪ Fin n := E.toEmbedding.trans (Function.Embedding.subtype _)
  let B := rows A e
  refine ⟨e,?_⟩
  rw [← swap]
  apply PosDef.det_pos
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.sub
    · ext i j
      simp [Matrix.mul_apply,mul_comm]
    exact isHermitian_one
  intro x hx
  have he : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = Contact.sample A S.val x := by
    unfold Contact.sample
    rw [← sum_attach]
    change (∑ i, ((B *ᵥ x) i) * ((B *ᵥ x) i)) = ∑ i : S.val, ((A *ᵥ x) i.val)^2
    exact Fintype.sum_equiv E _ _ (fun i => by rw [sq]; rfl)
  rw [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose,sub_pos]
  exact (hs x hx).trans_eq he.symm

theorem bad_principal (U : Frame (Fin n) r) (ho : ortho U)
    (hr : 0 < r) (hn : r < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i < 1)
    (hd : ∀ e : Fin r ↪ Fin n, ((U * Uᵀ - diagonal w).submatrix e e).det ≤ 0) :
    ¬Band r := by
  let d := fun i => √(w i)
  let A := diagonal (fun i => (d i)⁻¹) * U
  have dp (i) : 0 < d i := Real.sqrt_pos.mpr (hw i)
  have ax (x) (i) : (A *ᵥ x) i = (d i)⁻¹ * (U *ᵥ x) i := by
    rw [show A = _ from rfl,← mulVec_mulVec,mulVec_diagonal]
  have he (x) : Contact.cost A w x = x ⬝ᵥ x := by
    calc
      _ = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by
        unfold Contact.cost dotProduct
        refine sum_congr rfl fun i _ => ?_
        rw [ax,mul_pow,inv_pow,show d i ^ 2 = w i from Real.sq_sqrt (hw i).le]
        field_simp [(hw i).ne']
      _ = _ := by
        rw [dotProduct_mulVec, ← mulVec_transpose,mulVec_mulVec,ho,one_mulVec]
  have hf : full A := by
    intro x y h
    apply ortho_full ho
    ext i
    have h' := congrFun h i
    rw [ax,ax] at h'
    exact mul_left_cancel₀ (inv_ne_zero (dp i).ne') h'
  refine of_no_strict hf hr hn hs ⟨fun i => (hw i).le,hs.le,?_⟩
  intro S
  by_contra! hh
  obtain ⟨e,he'⟩ := strict_subset A S (fun x hx => (he x).symm.trans_lt (hh x hx))
  let D := diagonal (d ∘ e)
  have act : D * rows A e = rows U e := by
    ext i j
    rw [diagonal_mul]
    change d (e i) * A (e i) j = U (e i) j
    unfold A
    rw [diagonal_mul,mul_inv_cancel_left₀ (dp _).ne']
  have cong : (U * Uᵀ - diagonal w).submatrix e e =
      D * (rows A e * (rows A e)ᵀ - 1) * D := by
    have ac : (rows A e)ᵀ * D = (rows U e)ᵀ := by rw [← act,transpose_mul]; simp [D]
    rw [mul_sub,mul_one,← Matrix.mul_assoc,act,Matrix.sub_mul,Matrix.mul_assoc,ac]
    ext i j
    by_cases h : i = j
    · subst j
      simp [rows,D,d,Matrix.mul_apply,Real.mul_self_sqrt (hw _).le]
    · simp [rows,D,d,h,e.injective.ne h,Matrix.mul_apply]
  have de := hd e
  rw [cong,det_mul,det_mul] at de
  have dd : 0 < D.det := by
    rw [show D = _ from rfl,det_diagonal]
    exact prod_pos (fun i _ => dp _)
  exact de.not_gt (mul_pos (mul_pos dd he') dd)

end RA18.Seven
