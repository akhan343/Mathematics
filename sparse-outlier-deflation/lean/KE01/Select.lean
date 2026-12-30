import KE01.Trim

noncomputable section
open Matrix Finset
namespace KE01
variable {n : ℕ}

/-- Keep a complete tie group only if its final position is within the budget. -/
def keep (A : Mat n) (r : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (univ.filter fun j => len2 (A i) ≤ len2 (A j)).card ≤ r

theorem keep_card (A : Mat n) (r : ℕ) : (keep A r).card ≤ r := by
  rcases (keep A r).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => len2 (A i)) h
  exact (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ j, hmin j hj⟩)).trans
    (mem_filter.mp hi).2

def remainder (A : Mat n) (r : ℕ) := restrictRows A (keep A r)ᶜ

theorem rem_row (A : Mat n) (r : ℕ) (i : Fin n) :
    remainder A r i = if i ∈ keep A r then 0 else A i := by
  funext j
  by_cases h : i ∈ keep A r <;> simp [remainder, restrictRows, h]

theorem retained (A : Mat n) (r : ℕ) :
    A - remainder A r = restrictRows A (keep A r) := by
  ext i j
  by_cases h : i ∈ keep A r <;> simp [remainder, restrictRows, h]

theorem rem_bound {A : Mat n} {d k : ℕ} (hd : Thin A d) (i : Fin n) :
    len2 (remainder A (2*d*k) i) ≤ 2 * sv A k ^ 2 := by
  rw [rem_row]
  split
  · simp only [len2, zero_dotProduct]
    positivity
  next hn =>
    by_contra! h
    apply hn
    refine mem_filter.mpr ⟨mem_univ _, le_trans (card_le_card ?_) (heavy_count hd)⟩
    exact fun j hj => mem_filter.mpr ⟨mem_univ _, h.trans_le (mem_filter.mp hj).2⟩

theorem rem_thin {A : Mat n} {d : ℕ} (hd : Thin A d) (r : ℕ) :
    Thin (remainder A r) d := by
  intro j
  apply le_trans _ (hd j)
  apply card_le_card
  intro i hi
  simp only [colsOf, mem_filter, transpose_apply, rem_row] at hi ⊢
  split at hi
  · simp at hi
  · exact mem_filter.mpr hi

/-- Include zero so the bound also covers empty layers. -/
def peak (A : Mat n) : ℝ :=
  (insert 0 (univ.image (fun i => len2 (A i)))).max' (by simp)

theorem peak_nn (A : Mat n) : 0 ≤ peak A := le_max' _ _ (by simp)

theorem peak_ge (A : Mat n) (i : Fin n) : len2 (A i) ≤ peak A :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun a => len2 (A a)) (mem_univ i)))

theorem peak_le {A : Mat n} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, len2 (A i) ≤ c) :
    peak A ≤ c := by
  apply max'_le
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact h i

theorem transpose_bound {A : Mat n} {c : ℝ}
    (h : ∀ x, len2 (A *ᵥ x) ≤ c * len2 x) (x : Vec n) :
    len2 (Aᵀ *ᵥ x) ≤ c * len2 x := by
  let y := Aᵀ *ᵥ x
  have hy : len2 y = x ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    rfl
  have hy0 := len2_nonneg y
  have hx0 := len2_nonneg x
  by_cases h0 : len2 y = 0
  · change len2 y ≤ _
    rw [h0]
    exact (len2_nonneg _).trans (h x)
  have hcs : len2 y ^ 2 ≤ len2 x * len2 (A *ᵥ y) := by
    rw [hy, len2_sum, len2_sum]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  change len2 y ≤ _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne' hy0 h0)
  nlinarith only [hcs, mul_le_mul_of_nonneg_left (h y) hx0]

end KE01
