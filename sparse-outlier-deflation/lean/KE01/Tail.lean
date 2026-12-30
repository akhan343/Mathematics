import KE01.Mask

noncomputable section
open Matrix Finset
namespace KE01
variable {n : ℕ}

def SqBound (E : Mat n) (b : ℝ) : Prop := ∀ x, len2 (E *ᵥ x) ≤ b * len2 x

def energy (E : Mat n) := ∑ i, len2 (E i)

theorem SqBound.row {E : Mat n} {b : ℝ} (h : SqBound E b) (i : Fin n) :
    len2 (E i) ≤ b := by
  have he := transpose_bound h (Pi.single i 1)
  rw [mulVec_single_one] at he
  have hu : len2 (n := n) (Pi.single i 1) = 1 := by simp [len2]
  rw [hu, mul_one] at he
  exact he

theorem truncate_svd (A : Mat n) (k : ℕ) :
    ∃ L E : Mat n, A = L + E ∧ L.rank ≤ k ∧ SqBound E (sv A k ^ 2) := by
  obtain ⟨U,V,h⟩ := coord_svd A
  let a := fun i : Fin n => if i.val < k then sv A i else 0
  let b := fun i : Fin n => if i.val < k then 0 else sv A i
  refine ⟨(U : Mat n) * diagonal a * (V : Mat n),
    (U : Mat n) * diagonal b * (V : Mat n), ?_, ?_, ?_⟩
  · rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    have he : (fun i => a i + b i) = fun i : Fin n => sv A i := by
      funext i
      by_cases hi : i.val < k <;> simp [a,b,hi]
    rw [he]
    exact h
  · refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal]
    let f : {i : Fin n // a i ≠ 0} → Fin k := fun i => ⟨i.val.val, by
      by_contra hn
      exact i.property (ite_eq_right hn)⟩
    exact (Fintype.card_le_of_injective f
      (fun _ _ hij => Subtype.ext (Fin.ext (congrArg (fun u : Fin k => u.val) hij)))).trans_eq (Fintype.card_fin _)
  · intro x
    rw [← mulVec_mulVec, ← mulVec_mulVec, orth_len (ortho_t U)]
    conv_rhs => rw [← orth_len (ortho_t V) x]
    rw [len2_sum, len2_sum, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold b
    split
    · simpa using sq_nonneg (sv A k)
    next hi => exact pow_le_pow_left₀ (sv_nn _ _) (sv_mono A (not_lt.mp hi)) 2

theorem SqBound.cut {E : Mat n} {b : ℝ} (h : SqBound E b) (I : Finset (Fin n)) :
    SqBound (restrictRows E I) b := by
  intro x
  refine le_trans ?_ (h x)
  rw [len2_sum, len2_sum]
  refine sum_le_sum fun i _ => ?_
  rw [rows_val]
  split <;> simp [sq_nonneg]

theorem SqBound.cols {E : Mat n} {b : ℝ} (h : SqBound E b) (C : Finset (Fin n)) :
    SqBound (colCut E C) b := by
  have ht : SqBound Eᵀ b := transpose_bound h
  exact transpose_bound (ht.cut C)

theorem SqBound.mask {E : Mat n} {b : ℝ} (h : SqBound E b) (C I : Finset (Fin n)) :
    SqBound (cross E C I) (4*b) := by
  intro x
  rw [cross, add_mulVec]
  have ht := quasi_triangle ((colCut E C *ᵥ x) + (restrictRows (colCut E Cᶜ) I *ᵥ x))
    (restrictRows (colCut E Cᶜ) I *ᵥ x)
  rw [add_sub_cancel_right] at ht
  linarith only [ht, h.cols C x, (h.cols Cᶜ).cut I x]

theorem SqBound.cut_energy {E : Mat n} {b : ℝ} (h : SqBound E b) (I : Finset (Fin n)) :
    energy (restrictRows E I) ≤ I.card * b := by
  have he : energy (restrictRows E I) = ∑ i ∈ I, len2 (E i) := by
    rw [energy, ← sum_filter_of_ne (s := univ) (p := fun i => i ∈ I) (by
      intro i _ hi
      by_contra hn
      apply hi
      have hz : restrictRows E I i = 0 := by ext; simp [restrictRows, hn]
      rw [hz]; exact zero_dotProduct _)]
    simp only [filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    ext j
    simp [restrictRows, hi]
  rw [he]
  simpa using sum_le_sum (s := I) (fun i _ => h.row i)

theorem energy_trans (A : Mat n) : energy Aᵀ = energy A := by
  simp only [energy, len2_sum, transpose_apply]
  rw [sum_comm]

theorem SqBound.cross_energy {E : Mat n} {b : ℝ} (h : SqBound E b) (C I : Finset (Fin n)) :
    energy (cross E C I) ≤ ((C.card:ℝ) + I.card) * b := by
  have ht : SqBound Eᵀ b := transpose_bound h
  have he : energy (cross E C I) = energy (colCut E C) + energy (restrictRows (colCut E Cᶜ) I) := by
    simp only [energy, len2_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ C <;> by_cases hi : i ∈ I <;> simp [cross, colCut, restrictRows, hj, hi, Function.swap]
  rw [he, add_mul, colCut, energy_trans]
  exact add_le_add (ht.cut_energy C) ((h.cols Cᶜ).cut_energy I)

theorem cross_add (L E : Mat n) (C I : Finset (Fin n)) :
    cross (L + E) C I = cross L C I + cross E C I := by
  ext i j
  simp only [cross_apply, Matrix.add_apply]
  split <;> simp

/-- Terminal mask at the square-root sparsity scale. Its error is controlled
against the true kth tail, and a rank-2k witness carries the Frobenius bound.
The decomposition is a conclusion, not part of the input. -/
theorem compression {A : Mat n} {k d : ℕ} (hd : 0 < d) (hN : nnz A ≤ k*d^2) :
    SqBound (A - terminal A d k) (2*d*sv A k ^ 2) ∧
    ∃ L E : Mat n, terminal A d k = L + E ∧ L.rank ≤ 2*k ∧
      SqBound E (4 * sv A k ^ 2) ∧ energy E ≤ 3*k*d*sv A k ^ 2 := by
  refine ⟨mask_error A d k, ?_⟩
  let C := thick A d
  let I := keep (light A d) (2*d*k)
  have hc : C.card ≤ k*d := by
    apply le_of_mul_le_mul_right _ hd
    simpa only [sq, mul_assoc] using (thick_count A d).trans hN
  have hi : I.card ≤ 2*d*k := keep_card _ _
  obtain ⟨L,E,hA,hr,hE⟩ := truncate_svd A k
  refine ⟨cross L C I, cross E C I, ?_, (cross_rank L C I).trans
    (Nat.mul_le_mul_left _ hr), hE.mask _ _, (hE.cross_energy _ _).trans ?_⟩
  · change cross A C I = _
    conv_lhs => arg 1; rw [hA]
    exact cross_add _ _ _ _
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hc' : (C.card:ℝ) ≤ k*(d:ℝ) := by exact_mod_cast hc
    have hi' : (I.card:ℝ) ≤ 2*d*(k:ℝ) := by exact_mod_cast hi
    linarith

end KE01
