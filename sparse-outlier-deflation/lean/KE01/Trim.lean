import KE01.Spectrum

/-! Row selection for a column-sparse rectangle. Indices of the large singular
vectors never enter the selection algorithm. The SVD is used only in the proof. -/
noncomputable section
open Matrix Finset
namespace KE01
variable {n : ℕ}

def colsOf (A : Mat n) (i : Fin n) := univ.filter fun j => A i j ≠ 0

def Thin (A : Mat n) (d : ℕ) : Prop := ∀ j, (colsOf Aᵀ j).card ≤ d

theorem sparse_CS (A : Mat n) (x : Vec n) (i : Fin n) :
    (A *ᵥ x) i ^ 2 ≤ len2 (A i) * ∑ j ∈ colsOf A i, x j ^ 2 := by
  have h : (A *ᵥ x) i = ∑ j ∈ colsOf A i, A i j * x j := by
    unfold mulVec dotProduct
    exact (sum_subset (subset_univ _) fun j hj h => by
      simp [colsOf] at h
      simp [h]).symm
  rw [h, len2_sum]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem incidence {A : Mat n} {d : ℕ} (hd : Thin A d) (x : Vec n) :
    ∑ i, (∑ j ∈ colsOf A i, x j ^ 2) ≤ d * len2 x := by
  simp only [colsOf, sum_filter, len2_sum]
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd j)) (sq_nonneg _)

theorem thin_bound {A : Mat n} {d : ℕ} (hd : Thin A d)
    {m : ℝ} (hm : 0 ≤ m) (h : ∀ i, len2 (A i) ≤ m) (x : Vec n) :
    len2 (A *ᵥ x) ≤ d * m * len2 x := by
  rw [len2_sum, mul_comm (d : ℝ), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (incidence hd x) hm)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => (sparse_CS A x i).trans (mul_le_mul_of_nonneg_right
    (h i) (sum_nonneg fun _ _ => sq_nonneg _))

private theorem spectral_row {A : Mat n} {U V : unitaryGroup (Fin n) ℝ}
    (h : A = (U : Mat n) * diagonal (fun i : Fin n => sv A i) * (V : Mat n))
    (i : Fin n) (k : ℕ) :
    len2 (A i) ≤ (∑ j : Fin n with j.val < k, (A *ᵥ (V : Mat n) j) i ^ 2) + sv A k ^ 2 := by
  have hc (j : Fin n) : (A *ᵥ (V : Mat n) j) i = (U : Mat n) i j * sv A j := by
    change (A * (V : Mat n)ᵀ) i j = _
    conv_lhs => rw [h, mul_assoc, ortho, mul_one, mul_diagonal]
  have he : len2 (A i) = ∑ j : Fin n, (A *ᵥ (V : Mat n) j) i ^ 2 := by
    rw [← orth_len (ortho_t V) (A i), len2_sum]
    exact sum_congr rfl fun j _ => congrArg (· ^ 2) (dotProduct_comm _ _)
  rw [he, ← sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val < k)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ j : Fin n with ¬ j.val < k, (U : Mat n) i j ^ 2 * sv A k ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      rw [hc, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sv_nn A _)
        (sv_mono A (not_lt.mp (mem_filter.mp hj).2)) _) (sq_nonneg _)
    _ ≤ ∑ j : Fin n, (U : Mat n) i j ^ 2 * sv A k ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by rw [← Finset.sum_mul, ← len2_sum, unit_len, one_mul]

def heavy (A : Mat n) (k : ℕ) := univ.filter fun i => 2 * sv A k ^ 2 < len2 (A i)

/-- The number of rows above the spectral threshold is at most twice the
column support bound times the outlier budget. -/
theorem heavy_count {A : Mat n} {d k : ℕ} (hd : Thin A d) :
    (heavy A k).card ≤ 2 * d * k := by
  obtain ⟨U,V,h⟩ := coord_svd A
  let J := univ.filter fun j : Fin n => j.val < k
  let mass := fun i j : Fin n => ∑ a ∈ colsOf A i, (V : Mat n) j a ^ 2
  have hmass (i : Fin n) (hi : i ∈ heavy A k) : (1:ℝ)/2 ≤ ∑ j ∈ J, mass i j := by
    have hbig := (mem_filter.mp hi).2
    have he := spectral_row h i k
    have hb : (∑ j ∈ J, (A *ᵥ (V : Mat n) j) i ^ 2) ≤
        len2 (A i) * (∑ j ∈ J, mass i j) := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ => sparse_CS A _ i
    have hp : 0 < len2 (A i) := by nlinarith [sq_nonneg (sv A k)]
    apply le_of_mul_le_mul_left _ hp
    change len2 (A i) ≤ (∑ j ∈ J, (A *ᵥ (V : Mat n) j) i ^ 2) + sv A k ^ 2 at he
    linarith
  have hj : J.card ≤ k := by
    have hi : Set.InjOn Fin.val (↑J : Set (Fin n)) := Fin.val_injective.injOn
    rw [← card_image_of_injOn hi]
    apply le_trans (b := (range k).card) _ (card_range k).le
    apply card_le_card
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (mem_filter.mp hi).2
  have he : ((heavy A k).card : ℝ) * (1/2) ≤ (k:ℝ) * d := by
    calc
      _ = ∑ _i ∈ heavy A k, (1:ℝ)/2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ heavy A k, (∑ j ∈ J, mass i j) := sum_le_sum hmass
      _ ≤ ∑ j ∈ J, (d:ℝ) := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        calc
          _ ≤ ∑ i, mass i j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
          _ ≤ (d:ℝ) * len2 ((V : Mat n) j) := incidence hd _
          _ = _ := by rw [unit_len, mul_one]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
  have hh : ((heavy A k).card : ℝ) ≤ 2 * d * k := by linarith
  exact_mod_cast hh

end KE01
