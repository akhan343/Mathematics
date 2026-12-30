import KE01.Base

/-! # A shared column sample for adjacent ridge systems

The stack is expressed in separate row coordinates. Its regularized Gram
inequalities act on every pair of test vectors. The transfer works without
a bound on the operator norm of the common column sketch. -/

noncomputable section
open Matrix Finset
namespace KE01.Stack

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {m r n t s : ℕ} {u v c : ℝ}
variable {B : Rect m n} {F : Rect r n} {S : Rect t n}

def ridge (B : Rect m n) (u : ℝ) (x : Vec n) : ℝ :=
  len2 (B *ᵥ x) + u * len2 x

/-- The two regularized Gram inequalities, with error 1/2. -/
def Approx (A : Rect r n) (B : Rect m n) (u : ℝ) : Prop :=
  ∀ x, ridge A u x / 2 ≤ ridge B u x ∧ ridge B u x ≤ 3/2 * ridge A u x

/-- Both diagonal blocks and the cross terms are tested simultaneously. -/
def Joint (B : Rect m n) (F : Rect r n) (S : Rect t n) (u : ℝ) : Prop :=
  ∀ (y : Vec m) (z : Vec r),
    let w := Bᵀ *ᵥ y + Fᵀ *ᵥ z
    let a := u * (len2 y + len2 z)
    (len2 w + a) / 2 ≤ len2 (S *ᵥ w) + a ∧
    len2 (S *ᵥ w) + a ≤ 3/2 * (len2 w + a)

theorem Approx.increase (h : Approx B F u) (huv : u ≤ v) : Approx B F v := by
  intro x
  obtain ⟨h₁,h₂⟩ := h x
  have hx := mul_le_mul_of_nonneg_right huv (len2_nonneg x)
  unfold ridge at *
  constructor <;> linarith

theorem Joint.increase (h : Joint B F S u) (huv : u ≤ v) : Joint B F S v := by
  intro y z
  obtain ⟨h₁,h₂⟩ := h y z
  have hx := mul_le_mul_of_nonneg_right huv (add_nonneg (len2_nonneg y) (len2_nonneg z))
  dsimp only
  constructor <;> linarith

theorem Joint.swap (h : Joint B F S u) : Joint F B S u := by
  intro z y
  dsimp only
  rw [add_comm (Fᵀ *ᵥ z), add_comm (len2 z)]
  exact h y z

theorem Joint.block (h : Joint B F S u) : Approx Bᵀ (B * Sᵀ)ᵀ u := by
  intro y
  simpa only [ridge, transpose_mul, transpose_transpose, ← mulVec_mulVec, mulVec_zero,
    add_zero, show len2 (0 : Vec r) = 0 from zero_dotProduct _] using h y 0

/-- Any two regularized sketches of the same matrix are mutually comparable. -/
theorem approx_compare {A : Rect s n} (hB : Approx A B u) (hF : Approx A F u) (x : Vec n) :
    ridge B u x ≤ 3 * ridge F u x ∧ ridge F u x ≤ 3 * ridge B u x := by
  obtain ⟨h₁,h₂⟩ := hB x
  obtain ⟨h₃,h₄⟩ := hF x
  constructor <;> linarith

private theorem normal_point (B : Rect m n) (F : Rect r n) (hu : 0 < u) (d : Vec n) :
    ∃ e : Vec n, Bᵀ *ᵥ (B *ᵥ e) + Fᵀ *ᵥ (F *ᵥ e) = u • (d - e) := by
  let G := u • (1 : Mat n) + (Bᵀ * B + Fᵀ * F)
  have hg : G.PosDef := by
    apply (PosDef.one.smul hu).add_posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self B).add (posSemidef_conjTranspose_mul_self F)
  let e := G⁻¹ *ᵥ (u • d)
  have he : G *ᵥ e = u • d := by
    unfold e
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.isUnit), one_mulVec]
  simp only [G, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at he
  refine ⟨e, ?_⟩
  rw [smul_sub, eq_sub_iff_add_eq, add_comm]
  exact he

/-- A variational lift using only the upper bound on the stacked Gram.
The inverse defining the minimizer is a proof device. -/
theorem lift_bound (hu : 0 < u) (h : Joint B F S u) (x : Vec t) :
    ∃ e : Vec n, u * len2 (Sᵀ *ᵥ x - e) + len2 (B *ᵥ e) + len2 (F *ᵥ e) ≤
      3/2 * u * len2 x := by
  let d := Sᵀ *ᵥ x
  obtain ⟨e,he⟩ := normal_point B F hu d
  let w := Bᵀ *ᵥ (B *ᵥ e) + Fᵀ *ᵥ (F *ᵥ e)
  let E := u * len2 (d-e) + len2 (B *ᵥ e) + len2 (F *ᵥ e)
  have hw : w = u • (d-e) := he
  have hew : e ⬝ᵥ w = len2 (B *ᵥ e) + len2 (F *ᵥ e) := by
    rw [show w = _ from rfl, dotProduct_add, dotProduct_transpose_mulVec,
      dotProduct_transpose_mulVec]
    rfl
  have hdw : (d-e) ⬝ᵥ w = u * len2 (d-e) := by
    rw [hw, dotProduct_smul]
    rfl
  have hid : E = x ⬝ᵥ (S *ᵥ w) := by
    rw [← dotProduct_transpose_mulVec, dotProduct_comm w]
    change E = d ⬝ᵥ w
    rw [sub_dotProduct] at hdw
    unfold E
    linarith only [hdw, hew]
  have hnorm : len2 w = u ^ 2 * len2 (d-e) := by
    rw [hw]
    simp only [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]
  have hS : len2 (S *ᵥ w) ≤ 3/2 * u * E := by
    have hh : len2 (S *ᵥ w) + u * (len2 (B *ᵥ e) + len2 (F *ᵥ e)) ≤
        3/2 * (len2 w + u * (len2 (B *ᵥ e) + len2 (F *ᵥ e))) := (h _ _).2
    rw [hnorm] at hh
    unfold E
    linarith only [hh, mul_nonneg hu.le (add_nonneg (len2_nonneg (B *ᵥ e))
      (len2_nonneg (F *ᵥ e)))]
  have hcs : E ^ 2 ≤ len2 x * len2 (S *ᵥ w) := by
    rw [hid, len2_sum, len2_sum]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  refine ⟨e, ?_⟩
  change E ≤ _
  rcases le_or_gt E 0 with hl|hl
  · exact hl.trans (by have := len2_nonneg x; positivity)
  apply le_of_mul_le_mul_right _ hl
  linarith only [hcs, mul_le_mul_of_nonneg_left hS (len2_nonneg x)]


private theorem add_bound {a b : Vec n} : len2 (a+b) ≤ 2 * (len2 a + len2 b) := by
  have h := len2_nonneg (a-b)
  simp only [len2, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct] at h ⊢
  linarith

private theorem sub_bound {a b : Vec n} : len2 (a-b) ≤ 2 * (len2 a + len2 b) := by
  have h := len2_nonneg (a+b)
  simp only [len2, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct] at h ⊢
  linarith

theorem transfer (hu : 0 < u) (hc : 1 ≤ c) (h : Joint B F S u)
    (hr : ∀ y, ridge B u y ≤ c * ridge F u y) (x : Vec t) :
    ridge (B * Sᵀ) u x ≤ (6*c+1) * ridge (F * Sᵀ) u x := by
  obtain ⟨e,hel⟩ := lift_bound hu h x
  let d := Sᵀ *ᵥ x
  have hB : len2 (B *ᵥ d) ≤ 2 * (len2 (B *ᵥ (d-e)) + len2 (B *ᵥ e)) := by
    simpa only [← mulVec_add, sub_add_cancel] using
      (add_bound (a := B *ᵥ (d-e)) (b := B *ᵥ e))
  have hF : len2 (F *ᵥ (d-e)) ≤ 2 * (len2 (F *ᵥ d) + len2 (F *ᵥ e)) := by
    rw [mulVec_sub]
    exact sub_bound
  have hraw := hr (d-e)
  unfold ridge at hraw ⊢
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change len2 (B *ᵥ d) + u * len2 x ≤ (6*c+1) * (len2 (F *ᵥ d) + u * len2 x)
  change u * len2 (d-e) + len2 (B *ᵥ e) + len2 (F *ᵥ e) ≤ _ at hel
  have hcn : 0 ≤ c := by linarith
  linarith only [hB, hraw, mul_le_mul_of_nonneg_left hel hcn,
    mul_le_mul_of_nonneg_left hF hcn, mul_nonneg (sub_nonneg.mpr hc) (len2_nonneg (B *ᵥ e)),
    len2_nonneg (B *ᵥ e), mul_nonneg hcn (mul_nonneg hu.le (len2_nonneg (d-e))),
    mul_nonneg hu.le (len2_nonneg (d-e)), mul_nonneg hcn (len2_nonneg (F *ᵥ d)),
    len2_nonneg (F *ᵥ d)]

/-- The compressed primal forms are comparable with constant 6c+1 when
the uncompressed forms are comparable with constant c. -/
theorem primal (hu : 0 < u) (hc : 1 ≤ c) (h : Joint B F S u)
    (hr : ∀ y, ridge B u y ≤ c * ridge F u y ∧ ridge F u y ≤ c * ridge B u y)
    (x : Vec t) :
    ridge (B * Sᵀ) u x ≤ (6*c+1) * ridge (F * Sᵀ) u x ∧
    ridge (F * Sᵀ) u x ≤ (6*c+1) * ridge (B * Sᵀ) u x :=
  ⟨transfer hu hc h (fun y => (hr y).1) x,
   transfer hu hc h.swap (fun y => (hr y).2) x⟩

/-- Successive 1/2-ridge row approximations give constant 19. The
joint sketch can use the smaller shift v. -/
theorem primal19 {A : Rect s n} (hu : 0 < u) (hvu : v ≤ u)
    (h : Joint B F S v) (hB : Approx A B v) (hF : Approx A F u) (x : Vec t) :
    ridge (B * Sᵀ) u x ≤ 19 * ridge (F * Sᵀ) u x ∧
    ridge (F * Sᵀ) u x ≤ 19 * ridge (B * Sᵀ) u x := by
  have hh := primal hu (c := 3) (by norm_num) (h.increase hvu)
    (approx_compare (hB.increase hvu) hF) x
  norm_num at hh
  exact hh

/-- Dual comparison for two possibly different column sample sizes. -/
theorem dual {T : Rect s n} (hvu : v ≤ u) (h : Joint B F S v)
    (hT : Approx Fᵀ (F * Tᵀ)ᵀ u) (z : Vec r) :
    ridge (F * Sᵀ)ᵀ u z ≤ 3 * ridge (F * Tᵀ)ᵀ u z ∧
    ridge (F * Tᵀ)ᵀ u z ≤ 3 * ridge (F * Sᵀ)ᵀ u z :=
  approx_compare (h.swap.block.increase hvu) hT z


/-- Removing a term with squared norm at most twice the regularizer
changes the ridge form in either direction by at most five. -/
theorem mask_compare {A D : Rect s n} (h : ∀ x, len2 ((A - D) *ᵥ x) ≤ 2 * u * len2 x)
    (x : Vec n) : ridge A u x ≤ 5 * ridge D u x ∧ ridge D u x ≤ 5 * ridge A u x := by
  have hd := h x
  rw [sub_mulVec] at hd
  have h₁ := add_bound (a := (A *ᵥ x) - (D *ᵥ x)) (b := D *ᵥ x)
  have h₂ := sub_bound (a := A *ᵥ x) (b := (A *ᵥ x) - (D *ᵥ x))
  rw [sub_add_cancel] at h₁
  rw [sub_sub_cancel] at h₂
  unfold ridge
  constructor <;> linarith only [hd,h₁,h₂,len2_nonneg (A *ᵥ x),len2_nonneg (D *ᵥ x)]

/-- The final transition can compare row sketches of *different* raw
matrices, one obtained from the other by a controlled truncation. -/
theorem primal91 {A D : Rect s n} (hu : 0 < u) (hvu : v ≤ u)
    (hd : ∀ x, len2 ((A - D) *ᵥ x) ≤ 2 * u * len2 x)
    (h : Joint B F S v) (hB : Approx A B v) (hF : Approx D F u) (x : Vec t) :
    ridge (B * Sᵀ) u x ≤ 91 * ridge (F * Sᵀ) u x ∧
    ridge (F * Sᵀ) u x ≤ 91 * ridge (B * Sᵀ) u x := by
  have hc (y : Vec n) : ridge B u y ≤ 15 * ridge F u y ∧ ridge F u y ≤ 15 * ridge B u y := by
    obtain ⟨h₁,h₂⟩ := mask_compare hd y
    obtain ⟨h₃,h₄⟩ := hB.increase hvu y
    obtain ⟨h₅,h₆⟩ := hF y
    constructor <;> linarith
  have hh := primal hu (c := 15) (by norm_num) (h.increase hvu) hc x
  norm_num at hh
  exact hh

end KE01.Stack
