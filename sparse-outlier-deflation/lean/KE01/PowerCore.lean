import KE01.Switch

/-! # A terminal power preconditioner

For a rectangular matrix C we apply powers of the rescaled dual
Gram to sketch columns. The high-space frame occurs only in the proof.
The comparison uses a sum-of-squares interpolation bound and requires
neither a spectral gap nor any upper bound on the high eigenvalues.
-/

noncomputable section
open Matrix
namespace KE01.PowerCore
open KE01.Stack (Rect)
open KE01.Switch

variable {m n k r L p : ℕ} {C : Rect m n} {Q : Rect m k} {R F : Rect m r}
  {u : ℝ} {M : Mat m}

/-- A sketch filtered by repeated applications of a rescaled dual Gram. -/
def filter (C : Rect m n) (R : Rect m r) (u : ℝ) (L : ℕ) : Rect m r :=
  ((16*u)⁻¹ • (C * Cᵀ))^(10*L) * R

/-- A positive shift plus a correction factoring through the sketch dimension. -/
def preconditioner (C : Rect m n) (F : Rect m r) (u : ℝ) : Mat n :=
  u • (1 : Mat n) + Cᵀ * F * (primal F 1)⁻¹ * Fᵀ * C

private theorem symm_dot (hM : Mᵀ = M) (x y : Vec m) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

private theorem step_gap (hM : Mᵀ = M) (x : Vec m) :
    4 * (len2 (M *ᵥ x) - 4 * len2 x) ≤
      len2 (M *ᵥ (M *ᵥ x)) - 4 * len2 (M *ᵥ x) := by
  have h := len2_nonneg (M *ᵥ (M *ᵥ x) - (4:ℝ) • x)
  simp only [len2, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm (M *ᵥ (M *ᵥ x)) x, symm_dot hM x] at h ⊢
  linarith only [h]

private theorem iter_gap (hM : Mᵀ = M) (x : Vec m) (p : ℕ) :
    4^p * (len2 (M *ᵥ x) - 4 * len2 x) ≤ len2 (M^(p+1) *ᵥ x) := by
  induction p generalizing x with
  | zero =>
    rw [pow_zero, one_mul, zero_add, pow_one]
    linarith only [len2_nonneg x]
  | succ p ih =>
    rw [pow_succ (4:ℝ), mul_assoc, pow_succ M (p+1), ← mulVec_mulVec]
    exact (mul_le_mul_of_nonneg_left (step_gap hM x) (by positivity)).trans (ih _)

/-- A quadratic form can be bounded by a high power even for an
indefinite symmetric matrix. This proof uses no diagonalization. -/
theorem interpolate (hM : Mᵀ = M) (hp : 1 ≤ p) (x : Vec m) :
    2^p * (x ⬝ᵥ (M *ᵥ x) - 2 * len2 x) ≤ len2 (M^p *ᵥ x) := by
  by_cases h : x ⬝ᵥ (M *ᵥ x) - 2 * len2 x ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (len2_nonneg _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ 4) p) (le_of_not_ge h)).trans ?_
  obtain ⟨t,rfl⟩ : ∃ t, p = t + 1 := ⟨p-1, by omega⟩
  have hb : 4 * (x ⬝ᵥ (M *ᵥ x) - 2 * len2 x) ≤ len2 (M *ᵥ x) - 4 * len2 x := by
    have hh := len2_nonneg (M *ᵥ x - (2:ℝ) • x)
    simp only [len2, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_comm (M *ᵥ x) x] at hh ⊢
    linarith only [hh]
  rw [pow_succ (4:ℝ), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (iter_gap hM x t)

/-- Orthogonal complement of the high space, applied to one vector. -/
def rest (Q : Rect m k) (y : Vec m) := y - Q *ᵥ (Qᵀ *ᵥ y)

theorem rest_perp (hq : Qᵀ * Q = 1) (x : Vec m) :
    Qᵀ *ᵥ rest Q x = 0 := by
  rw [rest, mulVec_sub, mulVec_mulVec _ Qᵀ Q, hq, one_mulVec, sub_self]

theorem split_length (hq : Qᵀ * Q = 1) (x : Vec m) :
    len2 (Qᵀ *ᵥ x) + len2 (rest Q x) = len2 x := by
  have h : len2 (rest Q x) = rest Q x ⬝ᵥ x := by
    rw [len2]
    conv_lhs => rhs; rw [rest]
    rw [dotProduct_sub, dotProduct_mulVec (rest Q x) Q, ← mulVec_transpose,
      rest_perp hq, zero_dotProduct, sub_zero]
  rw [h, rest, sub_dotProduct, dotProduct_comm (Q *ᵥ (Qᵀ *ᵥ x)) x, dotProduct_mulVec x Q,
    ← mulVec_transpose, len2, add_sub_cancel]
  rfl

theorem rest_apply (hc : Commute (Q * Qᵀ) M) (x : Vec m) :
    rest Q (M *ᵥ x) = M *ᵥ rest Q x := by
  unfold rest
  rw [mulVec_sub, mulVec_mulVec _ Q Qᵀ, mulVec_mulVec _ Q Qᵀ, mulVec_mulVec, hc.eq,
    ← mulVec_mulVec]

/-- The low-space Rayleigh bound controls the norm of every iterate.
For z in the low space, apply positivity to z - M z. -/
theorem rest_bound (hM : Mᵀ = M) (hpos : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (hq : Qᵀ * Q = 1) (hc : Commute (Q * Qᵀ) M)
    (hlow : ∀ z, Qᵀ *ᵥ z = 0 → z ⬝ᵥ (M *ᵥ z) ≤ len2 z)
    (p : ℕ) (x : Vec m) : len2 (rest Q (M^p *ᵥ x)) ≤ len2 x := by
  have hstep (y : Vec m) : len2 (rest Q (M *ᵥ y)) ≤ len2 (rest Q y) := by
    let z := rest Q y
    have h₁ := hlow z (rest_perp hq y)
    have h₂ := hlow (M *ᵥ z) (by unfold z; rw [← rest_apply hc]; exact rest_perp hq _)
    have h₃ := hpos (z - M *ᵥ z)
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      symm_dot hM z (M *ᵥ z)] at h₃
    rw [rest_apply hc]
    change len2 (M *ᵥ z) ≤ len2 z
    unfold len2 at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃]
  induction p with
  | zero =>
    rw [pow_zero, one_mulVec]
    linarith only [split_length hq x, len2_nonneg (Qᵀ *ᵥ x)]
  | succ p ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (hstep _).trans ih

private theorem sub_bound (x y : Vec m) : len2 (x-y) ≤ 2*(len2 x + len2 y) := by
  have h := len2_nonneg (x+y)
  simp only [len2, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  linarith only [h]

/-- The embedding acts on the high space alone. The error of ignoring
the low component is charged at most once at the full sketch norm. -/
theorem sketch_bound (hq : Qᵀ * Q = 1)
    (hemb : ∀ x, len2 x / 2 ≤ len2 (Rᵀ *ᵥ (Q *ᵥ x)))
    (hop : ∀ y, len2 (Rᵀ *ᵥ y) ≤ 2^p * len2 y) (y : Vec m) :
    len2 y ≤ 4 * len2 (Rᵀ *ᵥ y) + (4 * 2^p + 1) * len2 (rest Q y) := by
  have e : Rᵀ *ᵥ (Q *ᵥ (Qᵀ *ᵥ y)) = Rᵀ *ᵥ y - Rᵀ *ᵥ rest Q y := by
    rw [← mulVec_sub, rest, sub_sub_cancel]
  have h := hemb (Qᵀ *ᵥ y)
  rw [e] at h
  linarith only [split_length hq y, h, sub_bound (Rᵀ *ᵥ y) (Rᵀ *ᵥ rest Q y), hop (rest Q y)]

theorem filtered_bound (hM : Mᵀ = M) (hpos : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (hq : Qᵀ * Q = 1) (hc : Commute (Q * Qᵀ) M)
    (hlow : ∀ z, Qᵀ *ᵥ z = 0 → z ⬝ᵥ (M *ᵥ z) ≤ len2 z)
    (hp : 1 ≤ p) (hemb : ∀ x, len2 x / 2 ≤ len2 (Rᵀ *ᵥ (Q *ᵥ x)))
    (hop : ∀ y, len2 (Rᵀ *ᵥ y) ≤ 2^p * len2 y) (x : Vec m) :
    x ⬝ᵥ (M *ᵥ x) ≤ 7 * (x ⬝ᵥ (dual (M^p * R) 1 *ᵥ x)) := by
  rw [dual_form, transpose_mul, transpose_pow, hM, ← mulVec_mulVec, one_mul]
  have hi := (interpolate hM hp x).trans (sketch_bound hq hemb hop _)
  have hr := rest_bound hM hpos hq hc hlow p x
  have htwo : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^p by positivity)
  linarith only [hi, mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 4 * 2^p + 1 by positivity),
    mul_le_mul_of_nonneg_right htwo (len2_nonneg x),
    mul_le_mul_of_nonneg_right htwo (len2_nonneg (Rᵀ *ᵥ (M^p *ᵥ x))),
    len2_nonneg (Rᵀ *ᵥ (M^p *ᵥ x))]

theorem filter_dual (hu : 0 < u) (hL : 1 ≤ L) (hq : Qᵀ * Q = 1)
    (hc : Commute (Q * Qᵀ) (C * Cᵀ))
    (hlow : ∀ x, Qᵀ *ᵥ x = 0 → len2 (Cᵀ *ᵥ x) ≤ 16*u*len2 x)
    (hemb : ∀ x, len2 x / 2 ≤ len2 (Rᵀ *ᵥ (Q *ᵥ x)))
    (hop : ∀ y, len2 (Rᵀ *ᵥ y) ≤ 2^(10*L)*len2 y) (x : Vec m) :
    len2 (Cᵀ *ᵥ x) ≤ 112*u * (x ⬝ᵥ (dual (filter C R u L) 1 *ᵥ x)) := by
  let S := (16*u)⁻¹ • (C * Cᵀ)
  have hs : Sᵀ = S := by simp [S]
  have hu' : 0 < 16*u := by positivity
  have he (y : Vec m) : 16*u * (y ⬝ᵥ (S *ᵥ y)) = len2 (Cᵀ *ᵥ y) := by
    rw [show S = _ from rfl, smul_mulVec, dotProduct_smul, smul_eq_mul,
      mul_inv_cancel_left₀ hu'.ne', ← mulVec_mulVec, dotProduct_mulVec y C, ← mulVec_transpose]
    rfl
  have hpos (y : Vec m) : 0 ≤ y ⬝ᵥ (S *ᵥ y) := by
    apply le_of_mul_le_mul_left _ hu'
    rw [mul_zero, he]
    exact len2_nonneg _
  have hsc : Commute (Q * Qᵀ) S := by
    show Q * Qᵀ * S = S * (Q * Qᵀ)
    unfold S
    rw [Matrix.mul_smul, Matrix.smul_mul, hc.eq]
  have hsl (y : Vec m) (hy : Qᵀ *ᵥ y = 0) : y ⬝ᵥ (S *ᵥ y) ≤ len2 y := by
    apply le_of_mul_le_mul_left _ hu'
    rw [he]
    exact hlow y hy
  have hb := filtered_bound hs hpos hq hsc hsl (by omega : 1 ≤ 10*L) hemb hop x
  rw [← he]
  unfold filter
  linarith only [mul_le_mul_of_nonneg_left hb hu'.le]

/-- A comparison of dual forms bounds the exact defect in the primal
preconditioner. The proof applies Cauchy--Schwarz at G⁻¹ C x. -/
theorem inverse_bound {G : Mat m} {a : ℝ} (hg : G.PosDef)
    (hb : ∀ y, len2 (Cᵀ *ᵥ y) ≤ a * (y ⬝ᵥ (G *ᵥ y))) (ha : 0 ≤ a) (x : Vec n) :
    (C *ᵥ x) ⬝ᵥ (G⁻¹ *ᵥ (C *ᵥ x)) ≤ a * len2 x := by
  let y := G⁻¹ *ᵥ (C *ᵥ x)
  have hy : G *ᵥ y = C *ᵥ x := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hg.isUnit), one_mulVec]
  have h := hb y
  rw [hy] at h
  change (C *ᵥ x) ⬝ᵥ y ≤ _
  rw [dotProduct_comm]
  rcases le_or_gt (y ⬝ᵥ (C *ᵥ x)) 0 with hn|hn
  · exact hn.trans (mul_nonneg ha (len2_nonneg x))
  have hs : (y ⬝ᵥ (C *ᵥ x))^2 ≤ len2 (Cᵀ *ᵥ y) * len2 x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, len2_sum, len2_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_mul_le_mul_right _ hn
  linarith only [hs, mul_le_mul_of_nonneg_right h (len2_nonneg x)]

theorem preconditioner_pos (C : Rect m n) (F : Rect m r) (hu : 0 < u) :
    (preconditioner C F u).PosDef := by
  apply (PosDef.one.smul hu).add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
    Matrix.mul_assoc] using ((primal_pos F zero_lt_one).inv.posSemidef.conjTranspose_mul_mul_same
      (Fᵀ * C))

theorem preconditioner_form (C : Rect m n) (F : Rect m r) (u : ℝ) (x : Vec n) :
    x ⬝ᵥ (preconditioner C F u *ᵥ x) = u * len2 x +
      (Fᵀ *ᵥ (C *ᵥ x)) ⬝ᵥ ((primal F 1)⁻¹ *ᵥ (Fᵀ *ᵥ (C *ᵥ x))) := by
  simp only [preconditioner, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Cᵀ, ← mulVec_transpose, transpose_transpose,
    dotProduct_mulVec (C *ᵥ x) F, ← mulVec_transpose]
  rfl

theorem preconditioner_error (C : Rect m n) (F : Rect m r) (u : ℝ) (x : Vec n) :
    Stack.ridge C u x - x ⬝ᵥ (preconditioner C F u *ᵥ x) =
      (C *ᵥ x) ⬝ᵥ ((dual F 1)⁻¹ *ᵥ (C *ᵥ x)) := by
  rw [Stack.ridge, preconditioner_form, complement F zero_lt_one]
  ring

/-- A complete deterministic comparison, conditional on two sketch norm
bounds and a reducing subspace with a bounded orthogonal complement.
The high-space frame Q is not an input to the filtered sketch. -/
theorem terminal (hu : 0 < u) (hL : 1 ≤ L) (hq : Qᵀ * Q = 1)
    (hc : Commute (Q * Qᵀ) (C * Cᵀ))
    (hlow : ∀ x, Qᵀ *ᵥ x = 0 → len2 (Cᵀ *ᵥ x) ≤ 16*u*len2 x)
    (hemb : ∀ x, len2 x / 2 ≤ len2 (Rᵀ *ᵥ (Q *ᵥ x)))
    (hop : ∀ y, len2 (Rᵀ *ᵥ y) ≤ 2^(10*L)*len2 y) :
    let P := preconditioner C (filter C R u L) u
    P.PosDef ∧ ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ Stack.ridge C u x ∧
      Stack.ridge C u x ≤ 113*(x ⬝ᵥ (P *ᵥ x)) := by
  intro P
  refine ⟨preconditioner_pos _ _ hu, fun x => ?_⟩
  let D := filter C R u L
  have h : (dual D 1).PosDef := dual_pos D zero_lt_one
  have hi := inverse_bound h (filter_dual hu hL hq hc hlow hemb hop) (by positivity) x
  have he := preconditioner_error C D u x
  have hn : 0 ≤ (C *ᵥ x) ⬝ᵥ ((dual D 1)⁻¹ *ᵥ (C *ᵥ x)) := by
    simpa using h.inv.posSemidef.dotProduct_mulVec_nonneg (C *ᵥ x)
  have hl : u * len2 x ≤ x ⬝ᵥ (preconditioner C D u *ᵥ x) := by
    rw [preconditioner_form]
    apply le_add_of_nonneg_right
    simpa using (primal_pos D zero_lt_one).inv.posSemidef.dotProduct_mulVec_nonneg
      (Dᵀ *ᵥ (C *ᵥ x))
  constructor
  · exact sub_nonneg.mp (he.trans_ge hn)
  · change _ ≤ 113*(x ⬝ᵥ (preconditioner C D u *ᵥ x))
    linarith only [hi,he,hl]

#print axioms terminal

end KE01.PowerCore
