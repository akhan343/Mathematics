import KE01.Stack

/-! # Rank, ridge scores and the size of the final sample

We use a variational estimate for a single ridge score. It avoids a
square root of the ridge Gram and gives coefficient one on both terms.
Projectors used below are witnesses in the analysis, not inputs to the algorithm.
-/

noncomputable section
open Matrix Finset
namespace KE01.Stack

variable {m n r : ℕ} {v : ℝ}

/-- A symmetric idempotent. -/
structure Projector (P : Mat m) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

/-- The orthogonal projector onto the column span of an arbitrary real matrix. -/
theorem project_range {ι : Type} [Finite ι] (L : Matrix (Fin m) ι ℝ) :
    ∃ P : Mat m, Projector P ∧ P * L = L ∧ P.trace = (L.rank : ℝ) := by
  classical
  obtain ⟨F,G,h⟩ := L.exists_eq_mul_of_rank_le le_rfl
  have hfull : F.rank = Fintype.card (Fin L.rank) := by
    apply le_antisymm F.rank_le_card_width
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank h).le.trans (rank_mul_le_left _ _)
  have hdet : IsUnit (Fᵀ * F).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      ← rank_eq_card_iff_mulVec_injective, rank_transpose_mul_self]
    exact hfull
  let P := F * (Fᵀ * F)⁻¹ * Fᵀ
  have hf : P * F = F := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  refine ⟨P, ⟨?_,?_⟩,?_,?_⟩
  · simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  · conv_lhs => rhs; unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hf]
  · calc P * L = P * (F * G) := congrArg (P * ·) h
         _ = L := by rw [← Matrix.mul_assoc, hf, ← h]
  · unfold P
    rw [trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, trace_one, Fintype.card_fin]

theorem joint_range (L : Rect m n) (K : Rect m r) :
    ∃ P : Mat m, Projector P ∧ P * L = L ∧ P * K = K ∧
      P.trace ≤ (L.rank : ℝ) + (K.rank : ℝ) := by
  have h : (fromCols L K).rank ≤ L.rank + K.rank := by
    have hj : fromCols L K =
        L * (fromCols (1 : Mat n) (0 : Rect n r)) +
        K * (fromCols (0 : Rect r n) (1 : Mat r)) := by
      rw [mul_fromCols, mul_fromCols, Matrix.mul_one, Matrix.mul_one,
        Matrix.mul_zero, Matrix.mul_zero]
      ext i j
      cases j <;> simp
    rw [hj]
    exact (rank_add_le _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_left _ _))
  obtain ⟨P,hP,hLK,htr⟩ := project_range (fromCols L K)
  rw [mul_fromCols] at hLK
  obtain ⟨hL,hK⟩ := fromCols_inj hLK
  refine ⟨P,hP,hL,hK,htr.trans_le ?_⟩
  exact_mod_cast h

variable {P : Mat m}
theorem Projector.pythagoras (h : Projector P) (x : Vec m) :
    len2 (P *ᵥ x) + len2 (x - P *ᵥ x) = len2 x := by
  have he : len2 (P *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    calc
      _ = x ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ x)) := by rw [dotProduct_transpose_mulVec]; rfl
      _ = _ := by rw [h.symm, mulVec_mulVec, h.idem]
  unfold len2 at *
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ x) x]
  linarith

theorem Projector.complement (h : Projector P) (x : Vec m) :
    len2 (x - P *ᵥ x) ≤ len2 x := by
  linarith only [h.pythagoras x, len2_nonneg (P *ᵥ x)]

theorem Projector.diag (h : Projector P) (i : Fin m) :
    len2 (P *ᵥ Pi.single i 1) = P i i := by
  rw [mulVec_single_one]
  change (Pᵀ * P) i i = _
  rw [h.symm, h.idem]

theorem Projector.range_diag (h : Projector P) (i : Fin m) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  rw [← h.diag]
  refine ⟨len2_nonneg _, ?_⟩
  have he : len2 (Pi.single i 1) = 1 := by simp [len2, dotProduct, Pi.single_apply]
  linarith only [h.pythagoras (Pi.single i 1), he,
    len2_nonneg (Pi.single i 1 - P *ᵥ Pi.single i 1)]

def score (X : Rect m n) (v : ℝ) (i : Fin m) : ℝ :=
  X i ⬝ᵥ ((Xᵀ * X + v • (1 : Mat n))⁻¹ *ᵥ X i)

private theorem gram_unit (X : Rect m n) (hv : 0 < v) :
    IsUnit (Xᵀ * X + v • (1 : Mat n)).det := by
  rw [add_comm, ← isUnit_iff_isUnit_det]
  have h : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact ((PosDef.one.smul hv).add_posSemidef h).isUnit

private theorem young (x y : Vec n) : 2 * (x ⬝ᵥ y) ≤ len2 x + len2 y := by
  have h := len2_nonneg (x-y)
  simp only [len2, sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at h ⊢
  linarith

/-- Variational upper bound for ridge leverage. Any decomposition of
a row into Xᵀw and a residual works, regardless of row dependence. -/
theorem score_trial {X : Rect m n} {i : Fin m} (hv : 0 < v)
    (w : Vec m) (e : Vec n) (he : X i = Xᵀ *ᵥ w + e) :
    score X v i ≤ len2 w + len2 e / v := by
  let G := Xᵀ * X + v • (1 : Mat n)
  let x := G⁻¹ *ᵥ X i
  have hx : G *ᵥ x = X i := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ (gram_unit X hv), one_mulVec]
  have hi : score X v i = x ⬝ᵥ X i := dotProduct_comm _ _
  have hg : score X v i = len2 (X *ᵥ x) + v * len2 x := by
    rw [hi, ← hx]
    unfold G
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, dotProduct_smul]
    rfl
  have hform : score X v i = w ⬝ᵥ (X *ᵥ x) + x ⬝ᵥ e := by
    rw [hi, he, dotProduct_add, dotProduct_transpose_mulVec]
  have h₁ := young w (X *ᵥ x)
  have h₂ := young (v • x) e
  have hscale : len2 (v • x) = v * (v * len2 x) := by
    rw [len2, smul_dotProduct, dotProduct_smul]
    rfl
  rw [hscale, smul_dotProduct, smul_eq_mul] at h₂
  rw [← sub_le_iff_le_add', le_div_iff₀ hv]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hv.le, congrArg (v * ·) hg,
    congrArg (v * ·) hform]

/-- Simultaneous per-coordinate estimate. For a stack use X = Dᵀ and
P the projector onto the joint right subspace. -/
theorem score_projection {X L E : Rect m n} (hv : 0 < v) (hP : Projector P)
    (hPL : P * L = L) (hX : X = L + E) (i : Fin m) :
    score X v i ≤ P i i + len2 (Eᵀ *ᵥ (Pi.single i 1 - P *ᵥ Pi.single i 1)) / v := by
  rw [← hP.diag]
  apply score_trial hv
  have ht : Lᵀ * P = Lᵀ := by
    simpa only [transpose_mul, hP.symm] using congrArg Matrix.transpose hPL
  rw [hX, transpose_add, add_mulVec, mulVec_mulVec _ Lᵀ, ht, mulVec_sub]
  rw [add_assoc, add_sub_cancel]
  simp only [mulVec_single_one]
  rfl

theorem score_row_bound {X L E : Rect m n} (hv : 0 < v) (hP : Projector P)
    (hPL : P * L = L) (hX : X = L + E) {b : ℝ} (hb : 0 ≤ b)
    (hE : ∀ x, len2 (Eᵀ *ᵥ x) ≤ b * len2 x) (i : Fin m) :
    score X v i ≤ P i i + b / v := by
  refine (score_projection hv hP hPL hX i).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right ((hE _).trans ?_) hv.le))
  refine mul_le_of_le_one_right hb ((hP.complement _).trans ?_)
  simp [len2, dotProduct, Pi.single_apply]

def frob2 (E : Rect m n) : ℝ := ∑ i, len2 (E i)

theorem frob2_transpose (E : Rect m n) : frob2 Eᵀ = frob2 E := by
  simp only [frob2, len2_sum, transpose_apply]
  rw [sum_comm]

theorem frob2_residual (hP : Projector P) (E : Rect m n) :
    frob2 (E - P * E) ≤ frob2 E := by
  rw [← frob2_transpose, ← frob2_transpose E]
  refine sum_le_sum fun i _ => ?_
  change len2 (Eᵀ i - P *ᵥ Eᵀ i) ≤ _
  exact hP.complement _

theorem score_mass {X L E : Rect m n} (hv : 0 < v) (hX : X = L + E) :
    ∑ i, score X v i ≤ L.rank + frob2 E / v := by
  obtain ⟨P,hP,hPL,ht⟩ := project_range L
  have h (i : Fin m) : score X v i ≤ P i i + len2 ((E - P * E) i) / v := by
    have he : (E - P * E) i = Eᵀ *ᵥ (Pi.single i 1 - P *ᵥ Pi.single i 1) := by
      rw [mulVec_sub, mulVec_mulVec, ← hP.symm, ← transpose_mul, mulVec_single_one,
        mulVec_single_one, hP.symm]
      rfl
    rw [he]
    exact score_projection hv hP hPL hX i
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib, ← Finset.sum_div, ← ht]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (frob2_residual hP E) hv.le)

end KE01.Stack
