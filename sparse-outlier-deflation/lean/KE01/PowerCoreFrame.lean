import KE01.PowerCore
import KE01.TracePower
import KE01.Woodbury

/-! # High-space witnesses for the filtered terminal preconditioner

The two ridge comparisons suffice to bound the number of large
eigenvalues of the compressed dual form. The proof uses only the
upper half of each comparison. All dimensions may be zero.
-/

noncomputable section
open Matrix Finset
namespace KE01.PowerCore
open KE01.Stack (Rect)
open KE01.TracePower (coord q q_spectral coord_len)
variable {m n k d t : ℕ} {A : Mat n} {B : Rect m n} {C : Rect m d}
  {Q : Rect m t} {u : ℝ}

/-- Leading right singular coordinates padded by zeros if k exceeds n. -/
theorem tail_map (hs : sv A k ^ 2 ≤ u) :
    ∃ V : Rect k n, ∀ x, V *ᵥ x = 0 → len2 (A *ᵥ x) ≤ u * len2 x := by
  obtain ⟨U,W,h⟩ := coord_svd A
  let V : Rect k n := Matrix.of fun i j =>
    if hi : i.val < n then (W : Mat n) ⟨i.val,hi⟩ j else 0
  refine ⟨V, fun x hx => ?_⟩
  conv_lhs => rw [h, ← mulVec_mulVec, ← mulVec_mulVec, orth_len (ortho_t U)]
  conv_rhs => rw [← orth_len (ortho_t W) x]
  rw [len2_sum, len2_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  by_cases hi : i.val < k
  · have hz : ((W : Mat n) *ᵥ x) i = 0 := by
      simpa [V, mulVec, dotProduct, i.isLt] using congrFun hx ⟨i.val,hi⟩
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (sv_nn A i)
      (sv_mono A (not_lt.mp hi)) 2).trans hs) (sq_nonneg _)

private theorem frame_len (hq : Qᵀ * Q = 1) (x : Vec t) :
    len2 (Q *ᵥ x) = len2 x := by
  rw [len2, dotProduct_mulVec, vecMul_mulVec, hq, vecMul_one]
  rfl

private theorem low_dual (hu : 0 < u) (hrow : Stack.Approx A B u) (y : Vec m)
    (hy : len2 (A *ᵥ (Bᵀ *ᵥ y)) ≤ u * len2 (Bᵀ *ᵥ y)) :
    len2 (Bᵀ *ᵥ y) ≤ 2*u*len2 y := by
  let x := Bᵀ *ᵥ y
  have hb : len2 (B *ᵥ x) ≤ 2*u*len2 x := by
    have h := (hrow x).2
    unfold Stack.ridge at h
    change len2 (A *ᵥ x) ≤ u * len2 x at hy
    linarith only [h,hy]
  change len2 x ≤ _
  rcases le_or_gt (len2 x) 0 with hx|hx
  · exact hx.trans (mul_nonneg (by positivity) (len2_nonneg y))
  have he : len2 x = y ⬝ᵥ (B *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    rfl
  have hcs : len2 x ^ 2 ≤ len2 y * len2 (B *ᵥ x) := by
    rw [he, len2_sum, len2_sum]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_mul_le_mul_right _ hx
  linarith only [hcs, mul_le_mul_of_nonneg_left hb (len2_nonneg y)]

/-- The leading-coordinate map is injective after composition with
the pullback of any high-space frame through the row sample. -/
theorem frame_dim (hu : 0 < u) (hs : sv A k ^ 2 ≤ u)
    (hrow : Stack.Approx A B u) (hcol : Stack.Approx Bᵀ Cᵀ u)
    (hq : Qᵀ * Q = 1)
    (hhigh : ∀ z, 16*u*len2 z ≤ len2 (Cᵀ *ᵥ (Q *ᵥ z))) : t ≤ k := by
  obtain ⟨V,hV⟩ := tail_map hs
  let T := V * Bᵀ * Q
  have hker (z : Vec t) (hz : T *ᵥ z = 0) : z = 0 := by
    unfold T at hz
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hz
    have hb := low_dual hu hrow (Q *ᵥ z) (hV _ hz)
    have hc := (hcol (Q *ᵥ z)).2
    unfold Stack.ridge at hc
    rw [frame_len hq] at hb hc
    apply dotProduct_self_eq_zero.mp
    change len2 z = 0
    apply le_antisymm _ (len2_nonneg _)
    apply le_of_mul_le_mul_left _ hu
    linarith only [hhigh z, hb, hc]
  have hi : Function.Injective T.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    exact hker _ (by rw [mulVec_sub, h, sub_self])
  have hr := (rank_eq_card_iff_mulVec_injective T).mpr hi
  have hw := T.rank_le_card_height
  simpa only [hr,Fintype.card_fin] using hw

private theorem restrict_diag (v : Vec m) (s : Finset (Fin m)) :
    diagonal v * selector s = selector s * diagonal (fun i => v (s.orderEmbOfFin rfl i)) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hi : i = s.orderEmbOfFin rfl j
  · simp [selector, hi]
  · simp [selector, hi]

private theorem spectral_frame_aux {H : Mat m} (h : H.IsHermitian)
    (s : Finset (Fin m)) :
    let U : Mat m := h.eigenvectorUnitary
    let Q := U * selector s
    let w := fun i => h.eigenvalues (s.orderEmbOfFin rfl i)
    Qᵀ * Q = 1 ∧ H * Q = Q * diagonal w ∧
    Commute (Q * Qᵀ) H ∧
    ∀ (x : Vec m) (i : Fin m), i ∈ s → Qᵀ *ᵥ x = 0 → coord h x i = 0 := by
  intro U Q w
  have hu : Uᵀ * U = 1 := ortho_t _
  have hq : Qᵀ * Q = 1 := by
    unfold Q
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu,
      Matrix.one_mul, selector_gram]
  have hh : H = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [pow_one, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using TracePower.power_diag h 1
  have hpair : H * Q = Q * diagonal w := by
    unfold Q w
    conv_lhs => lhs; rw [hh]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul,
      Matrix.mul_assoc, restrict_diag, Matrix.mul_assoc]
  refine ⟨hq,hpair,?_,?_⟩
  · have ht : Qᵀ * H = diagonal w * Qᵀ := by
      simpa only [transpose_mul, (isHermitian_iff_isSymm.mp h).eq, diagonal_transpose]
        using congrArg Matrix.transpose hpair
    show Q * Qᵀ * H = H * (Q * Qᵀ)
    rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc H, hpair, ← Matrix.mul_assoc Q (diagonal w)]
  · intro x i hi hx
    have hr : i ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [s.range_orderEmbOfFin rfl]
      exact hi
    obtain ⟨j,rfl⟩ := hr
    unfold Q at hx
    rw [transpose_mul, ← mulVec_mulVec] at hx
    have he : (Uᵀ *ᵥ x) (s.orderEmbOfFin rfl j) = 0 := by
      simpa [selector, mulVec, dotProduct] using congrFun hx j
    simpa [U, coord, star] using he

/-- The high spectral part is defined by a strict cut. The theorem
does not require a choice among tied eigenvectors at the cut. -/
theorem spectral_frame (C : Rect m d) (a : ℝ) :
    ∃ (t : ℕ) (Q : Rect m t), t ≤ m ∧ Qᵀ * Q = 1 ∧
      Commute (Q * Qᵀ) (C * Cᵀ) ∧
      (∀ z, a * len2 z ≤ len2 (Cᵀ *ᵥ (Q *ᵥ z))) ∧
      ∀ x, Qᵀ *ᵥ x = 0 → len2 (Cᵀ *ᵥ x) ≤ a * len2 x := by
  let H := C * Cᵀ
  have h : H.IsHermitian := isHermitian_iff_isSymm.mpr (by simp [H, IsSymm])
  let s := univ.filter fun i => a < h.eigenvalues i
  let U : Mat m := h.eigenvectorUnitary
  let Q := U * selector s
  let w := fun i => h.eigenvalues (s.orderEmbOfFin rfl i)
  obtain ⟨hq,he,hc,hz⟩ := spectral_frame_aux h s
  have hquad (x : Vec m) : len2 (Cᵀ *ᵥ x) = x ⬝ᵥ (H *ᵥ x) := by
    unfold H
    rw [← mulVec_mulVec, dotProduct_mulVec x C, ← mulVec_transpose]
    rfl
  refine ⟨s.card,Q,(card_le_univ s).trans_eq (Fintype.card_fin m),hq,hc,?_,?_⟩
  · intro z
    have hcq : Qᵀ * H * Q = diagonal w := by
      rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, hq, Matrix.one_mul]
    rw [hquad, dotProduct_comm, ← dotProduct_transpose_mulVec]
    rw [mulVec_mulVec _ Qᵀ H, mulVec_mulVec, hcq, len2_sum, Finset.mul_sum, dotProduct]
    refine sum_le_sum fun i _ => ?_
    have hi : a ≤ w i := ((mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2).le
    rw [mulVec_diagonal, mul_left_comm, ← sq]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · intro x hx
    have heq : len2 (Cᵀ *ᵥ x) = ∑ i, h.eigenvalues i * (coord h x i)^2 := by
      rw [hquad]
      simpa only [q, pow_one] using q_spectral h 1 x
    rw [heq, ← coord_len h x, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt (h.eigenvalues i) a with hi | hi
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · rw [hz x i (mem_filter.mpr ⟨mem_univ i,hi⟩) hx]
      simp

/-- Two successful ridge comparisons and the original tail bound provide
a frame with no more than k columns for the power preconditioner. -/
theorem frame (hu : 0 < u) (hs : sv A k ^ 2 ≤ u)
    (hrow : Stack.Approx A B u) (hcol : Stack.Approx Bᵀ Cᵀ u) :
    ∃ (t : ℕ) (Q : Rect m t), t ≤ k ∧ t ≤ m ∧ Qᵀ * Q = 1 ∧
      Commute (Q * Qᵀ) (C * Cᵀ) ∧
      ∀ x, Qᵀ *ᵥ x = 0 → len2 (Cᵀ *ᵥ x) ≤ 16*u*len2 x := by
  obtain ⟨t,Q,ht,hq,hc,hh,hl⟩ := spectral_frame C (16*u)
  exact ⟨t,Q,frame_dim hu hs hrow hcol hq hh,ht,hq,hc,hl⟩

#print axioms frame

end KE01.PowerCore
