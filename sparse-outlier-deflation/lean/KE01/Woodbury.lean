import KE01.Trim

/-! # Low-dimensional exact application of a shifted Gram inverse -/

noncomputable section
open Matrix Finset
namespace KE01

variable {n r : ℕ} {β : ℝ} {L : Mat n}

private theorem exchange_right_inverse (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (hβ : 0 < β)
    (h : IsUnit (β • (1 : Mat r) + V * U)) :
    (β • (1 : Mat n) + U * V) *
      (β⁻¹ • (1 - U * (β • (1 : Mat r) + V * U)⁻¹ * V)) = 1 := by
  let P := β • (1 : Mat n) + U * V
  let Q := β • (1 : Mat r) + V * U
  have he : P * U = U * Q := by
    simp only [P, Q, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  change P * (β⁻¹ • (1 - U * Q⁻¹ * V)) = 1
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, he, Matrix.mul_assoc U Q, mul_nonsing_inv Q
      ((isUnit_iff_isUnit_det Q).mp h), Matrix.mul_one]
  unfold P
  rw [add_sub_cancel_right, inv_smul_smul₀ hβ.ne']

theorem shifted_gram_pos (L : Mat n) (hβ : 0 < β) : (β • (1 : Mat n) + Lᵀ * L).PosDef := by
  apply (PosDef.one.smul hβ).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self L

variable {F : Matrix (Fin n) (Fin r) ℝ} {G : Matrix (Fin r) (Fin n) ℝ}

/-- No independence of the columns of F or the rows of G is required. -/
theorem core_isUnit (F : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin r) (Fin n) ℝ)
    (hβ : 0 < β) : IsUnit (β • (1 : Mat r) + (Fᵀ * F) * (G * Gᵀ)) := by
  have h : IsUnit (β • (1 : Mat n) + Gᵀ * (Fᵀ * F * G)) := by
    simpa only [transpose_mul, Matrix.mul_assoc] using (shifted_gram_pos (F * G) hβ).isUnit
  have hv := exchange_right_inverse (Fᵀ * F * G) Gᵀ hβ h
  have hw := isUnit_of_mul_isUnit_left ((congrArg IsUnit hv).mpr isUnit_one)
  simpa only [Matrix.mul_assoc] using hw

/-- Woodbury in a form with an r-by-r core even when L has deficient rank. -/
theorem woodbury (hL : L = F * G) (hβ : 0 < β) :
    (β • (1 : Mat n) + Lᵀ * L)⁻¹ =
      β⁻¹ • (1 - Gᵀ * (β • (1 : Mat r) + (Fᵀ * F) * (G * Gᵀ))⁻¹ * (Fᵀ * F) * G) := by
  have h : IsUnit (β • (1 : Mat r) + Fᵀ * F * G * Gᵀ) := by
    simpa only [Matrix.mul_assoc] using core_isUnit F G hβ
  apply Matrix.inv_eq_right_inv
  simpa only [hL, transpose_mul, Matrix.mul_assoc] using
    exchange_right_inverse Gᵀ (Fᵀ * F * G) hβ h

/-- Store this single small matrix after preprocessing. -/
def coreMap (β : ℝ) (F : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin r) (Fin n) ℝ) :
    Mat r :=
  (β • (1 : Mat r) + (Fᵀ * F) * (G * Gᵀ))⁻¹ * (Fᵀ * F)

/-- Application uses only G, Gᵀ, the stored core, one subtraction and one scaling. -/
theorem woodbury_apply (hL : L = F * G) (hβ : 0 < β) (x : Vec n) :
    (β • (1 : Mat n) + Lᵀ * L)⁻¹ *ᵥ x =
      β⁻¹ • (x - Gᵀ *ᵥ (coreMap β F G *ᵥ (G *ᵥ x))) := by
  rw [woodbury hL hβ]
  simp only [coreMap, smul_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]

/-- Sparse injection into the coordinates listed in s, in increasing order. -/
def selector (s : Finset (Fin n)) : Matrix (Fin n) (Fin s.card) ℝ :=
  Matrix.of fun i j => if i = s.orderEmbOfFin rfl j then 1 else 0

/-- The packed submatrix, without n zero-padded row slots. -/
def packed (A : Mat n) (s : Finset (Fin n)) : Matrix (Fin s.card) (Fin n) ℝ :=
  A.submatrix (s.orderEmbOfFin rfl) id

theorem selector_packed (A : Mat n) (s : Finset (Fin n)) (i j : Fin n) :
    (selector s * packed A s) i j = if i ∈ s then A i j else 0 := by
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    have hr : i ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [s.range_orderEmbOfFin rfl]; exact hi
    obtain ⟨a, rfl⟩ := hr
    simp [Matrix.mul_apply, selector, packed]
  · rw [ite_eq_right hi, Matrix.mul_apply]
    refine sum_eq_zero fun a _ => ?_
    have h : i ≠ s.orderEmbOfFin rfl a := by
      rintro rfl
      exact hi (s.orderEmbOfFin_mem rfl _)
    simp [selector, h]

theorem rows_factor (A : Mat n) (s : Finset (Fin n)) :
    restrictRows A s = selector s * packed A s := by
  ext i j
  exact (selector_packed A s i j).symm

theorem selector_gram (s : Finset (Fin n)) : (selector s)ᵀ * selector s = 1 := by
  ext i j
  simp [Matrix.mul_apply, selector, Matrix.one_apply, Function.swap, eq_comm]

variable {p : ℕ}

/-- Concatenate low-rank factors in the intermediate coordinate. -/
def joinCols (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (r + p)) ℝ := Matrix.of fun i => Fin.append (U i) (V i)

def joinRows (U : Matrix (Fin r) (Fin n) ℝ) (V : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin (r + p)) (Fin n) ℝ := Matrix.of (Fin.append (fun i => U i) (fun j => V j))

theorem sum_factor {H : Matrix (Fin n) (Fin p) ℝ} {J : Matrix (Fin p) (Fin n) ℝ}
    {K : Mat n} (hL : L = F * G) (hK : K = H * J) :
    L + K = joinCols F H * joinRows G J := by
  ext i j
  rw [hL, hK, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  simp only [joinCols, joinRows, Matrix.of_apply, Fin.append_left, Fin.append_right]

theorem transpose_factor (hL : L = F * G) : Lᵀ = Gᵀ * Fᵀ := by
  rw [hL, transpose_mul]

/-- Row support size for a rectangular factor. -/
def rowWidth (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :=
  (univ.filter fun j => U i j ≠ 0).card

theorem selector_width (s : Finset (Fin n)) (i : Fin n) :
    rowWidth (selector s) i ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  simp [selector] at ha hb
  exact (s.orderEmbOfFin rfl).injective (ha.symm.trans hb)

theorem packed_width (A : Mat n) (s : Finset (Fin n)) (i : Fin n) :
    rowWidth (packed A s)ᵀ i ≤ (colsOf Aᵀ i).card := by
  apply card_le_card_of_injOn (s.orderEmbOfFin rfl) _ (s.orderEmbOfFin rfl).injective.injOn
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

theorem width_sum (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowWidth U i = ∑ j, if U i j ≠ 0 then 1 else 0 := card_filter _ _

theorem join_width (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : rowWidth (joinCols U V) i = rowWidth U i + rowWidth V i := by
  rw [width_sum, width_sum, width_sum, Fin.sum_univ_add]
  simp only [joinCols, Matrix.of_apply,
    Fin.append_left, Fin.append_right]

theorem join_width_t (U : Matrix (Fin r) (Fin n) ℝ) (V : Matrix (Fin p) (Fin n) ℝ)
    (i : Fin n) : rowWidth (joinRows U V)ᵀ i = rowWidth Uᵀ i + rowWidth Vᵀ i := by
  rw [width_sum, width_sum, width_sum, Fin.sum_univ_add]
  simp only [joinRows, transpose_apply, Matrix.of_apply,
    Fin.append_left, Fin.append_right]
  rfl

/-- Number of row outer-product contributions in the Gram matrix. -/
def gramTerms (U : Matrix (Fin n) (Fin r) ℝ) := ∑ i, rowWidth U i ^ 2

theorem gramTerms_le {w : ℕ} (h : ∀ i, rowWidth F i ≤ w) : gramTerms F ≤ n * w ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin n, w ^ 2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) _
    _ = _ := by simp

private theorem factor_sum_aux {ι : Type*} (B : ι → Mat n) (d : ι → ℕ) (w : ℕ)
    (h : ∀ i, ∃ (F : Matrix (Fin n) (Fin (d i)) ℝ) (G : Matrix (Fin (d i)) (Fin n) ℝ),
      B i = F * G ∧ (∀ a, rowWidth F a ≤ w) ∧ (∀ a, rowWidth Gᵀ a ≤ w)) (s : Finset ι) :
    ∃ (F : Matrix (Fin n) (Fin (∑ i ∈ s, d i)) ℝ)
      (G : Matrix (Fin (∑ i ∈ s, d i)) (Fin n) ℝ), (∑ i ∈ s, B i) = F * G ∧
      (∀ a, rowWidth F a ≤ s.card * w) ∧ (∀ a, rowWidth Gᵀ a ≤ s.card * w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    refine ⟨0, 0, (Matrix.zero_mul _).symm, ?_, ?_⟩ <;> simp [rowWidth]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha, add_mul, one_mul, add_comm _ w]
    obtain ⟨F, G, h₁, hF, hG⟩ := h a
    obtain ⟨H, J, h₂, hH, hJ⟩ := ih
    refine ⟨joinCols F H, joinRows G J, sum_factor h₁ h₂, ?_, ?_⟩
    · intro i
      rw [join_width]
      exact Nat.add_le_add (hF i) (hH i)
    · intro i
      rw [join_width_t]
      exact Nat.add_le_add (hG i) (hJ i)

/-- Both Gram products can be assembled by sparse outer products. Each
ambient coordinate meets at most max(1,d) factor entries per layer. -/
theorem layers_factor_sparse {l d : ℕ} (B : Fin l → Mat n) (s : Fin l → Finset (Fin n))
    (flip : Fin l → Bool) (hd : ∀ i, Thin (B i) d) :
    ∃ (F : Matrix (Fin n) (Fin (∑ i, (s i).card)) ℝ)
      (G : Matrix (Fin (∑ i, (s i).card)) (Fin n) ℝ),
      (∑ i, if flip i then (restrictRows (B i) (s i))ᵀ else restrictRows (B i) (s i)) =
        F * G ∧ (∀ a, rowWidth F a ≤ l * max 1 d) ∧ (∀ a, rowWidth Gᵀ a ≤ l * max 1 d) := by
  have h₁ (i : Fin l) (a : Fin n) : rowWidth (selector (s i)) a ≤ max 1 d :=
    (selector_width (s i) a).trans (le_max_left _ _)
  have h₂ (i : Fin l) (a : Fin n) : rowWidth (packed (B i) (s i))ᵀ a ≤ max 1 d :=
    (packed_width (B i) (s i) a).trans ((hd i a).trans (le_max_right _ _))
  have h := factor_sum_aux
    (fun i => if flip i then (restrictRows (B i) (s i))ᵀ else restrictRows (B i) (s i))
    (fun i => (s i).card) (max 1 d) (by
      intro i
      split
      · exact ⟨_, _, transpose_factor (rows_factor (B i) (s i)), h₂ i,
          by rw [transpose_transpose]; exact h₁ i⟩
      · exact ⟨_, _, rows_factor (B i) (s i), h₁ i, h₂ i⟩) univ
  simpa only [card_univ, Fintype.card_fin] using h
/-- A row or column selection in each layer can be packed with total inner
dimension the sum of the numbers selected, including empty layers. -/
theorem layers_factor {l : ℕ} (B : Fin l → Mat n) (s : Fin l → Finset (Fin n))
    (flip : Fin l → Bool) :
    ∃ (F : Matrix (Fin n) (Fin (∑ i, (s i).card)) ℝ)
      (G : Matrix (Fin (∑ i, (s i).card)) (Fin n) ℝ),
      (∑ i, if flip i then (restrictRows (B i) (s i))ᵀ else restrictRows (B i) (s i)) =
        F * G := by
  have h : ∀ i, Thin (B i) n := by
    intro i j
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨F, G, he, -, -⟩ := layers_factor_sparse B s flip h
  exact ⟨F, G, he⟩

end KE01
