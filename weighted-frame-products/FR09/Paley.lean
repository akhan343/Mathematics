module
public import FR09.Data
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley inputs

The projective model of Paley's construction uses the quadratic character
of the determinant of two line representatives. For the monomial symmetry
we use a projective involution of nonsquare determinant, as in Glazyrin,
arXiv:2608.16116, Lemma 3.1 and Remark 2. The same proof handles both
residue classes of odd field orders.
-/
@[expose] public section
noncomputable section
open Matrix
namespace FR09
namespace Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem odd_char (h : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro hF
  exact Nat.zero_ne_one ((FiniteField.even_card_of_char_two hF).symm.trans (Nat.odd_iff.mp h))

def χ (x : F) : ℂ := quadraticChar F x

@[simp] theorem χ_zero : χ (0 : F) = 0 := by simp [χ]

@[simp] theorem χ_one : χ (1 : F) = 1 := by simp [χ]

theorem χ_mul (x y : F) : χ (x * y) = χ x * χ y := by simp only [χ, map_mul, Int.cast_mul]

@[simp] theorem star_χ (x : F) : star (χ x) = χ x := by simp [χ]

theorem signs {x : F} (hx : x ≠ 0) : χ x = 1 ∨ χ x = -1 := by
  rcases quadraticChar_dichotomy hx with he|he <;> simp [χ, he]

theorem χ_norm {x : F} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  rcases signs hx with he|he <;> simp [he]

theorem χ_sq {x : F} (hx : x ≠ 0) : χ x * χ x = 1 := by
  rcases signs hx with he|he <;> simp [he]

theorem χ_sum (hF : ringChar F ≠ 2) : ∑ x : F, χ x = 0 := by
  rw [show (∑ x : F, χ x) = ((∑ x : F, quadraticChar F x : ℤ) : ℂ) by
    rw [Int.cast_sum]; rfl, quadraticChar_sum_zero hF, Int.cast_zero]

theorem χ_row (hF : ringChar F ≠ 2) (x : F) : ∑ k : F, χ (x - k) = 0 :=
  ((Equiv.subLeft x).sum_comp χ).trans (χ_sum hF)

theorem χ_col (hF : ringChar F ≠ 2) (y : F) : ∑ k : F, χ (k - y) = 0 :=
  ((Equiv.subRight y).sum_comp χ).trans (χ_sum hF)

theorem phase_exists {x : F} (hx : x ≠ 0) :
    ∃ z : ℂ, z*z = χ x ∧ star z * χ x = z ∧ ‖z‖ = 1 := by
  rcases signs hx with h|h
  · exact ⟨1, by simp [h]⟩
  · exact ⟨Complex.I, by simp [h]⟩

theorem χ_swap {z : ℂ} (hz : star z * χ (-1 : F) = z) (x : F) :
    star (z * χ (-x)) = z * χ x := by
  rw [show -x = -1*x by ring, χ_mul, star_mul', star_mul', star_χ, star_χ, ← mul_assoc, hz]

theorem core_sum (hF : ringChar F ≠ 2) {z : ℂ} (hz : z*z = χ (-1 : F)) (x y : F) :
    ∑ k : F, z * χ (x-k) * (z * χ (k-y)) =
      (if x = y then (Fintype.card F : ℂ) - 1 else -1) := by
  have hJ := congrArg (Int.cast : ℤ → ℂ) (TauCeti.sum_quadraticChar_mul_sub hF (x-y))
  rw [Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    Int.cast_neg, Int.cast_one] at hJ
  simp only [sub_eq_zero] at hJ
  calc
    _ = ∑ k : F, χ (-1 : F) * χ ((x-k) * ((x-y) - (x-k))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show (x-y) - (x-k) = k-y by ring, χ_mul, ← hz]
      ring
    _ = χ (-1 : F) * ∑ u : F, χ (u*((x-y)-u)) := by
      rw [← Finset.mul_sum]
      exact congrArg (χ (-1 : F) * ·)
        ((Equiv.subLeft x).sum_comp (fun u => χ (u*((x-y)-u))))
    _ = _ := by
      unfold χ
      rw [hJ, ← mul_assoc, show (quadraticChar F (-1) : ℂ) * (quadraticChar F (-1) : ℂ)
        = 1 by exact χ_sq (neg_ne_zero.mpr one_ne_zero), one_mul]

end Paley
open Paley

/-- The purely imaginary Paley core in every field of order 3 modulo 4. -/
theorem paley_skew (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 3) : ∃ W : Matrix F F ℂ, SkewCore W := by
  have hF := odd_char (F := F) (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three h))
  have hm : χ (-1 : F) = -1 := by
    unfold χ
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr
      (mt FiniteField.isSquare_neg_one_iff.mp (not_not.mpr h))]
    simp
  let W : Matrix F F ℂ := Matrix.of fun i j => Complex.I * χ (i-j)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [conjTranspose_apply]
    change star (Complex.I * χ (j-i)) = Complex.I * χ (i-j)
    rw [← neg_sub i j]
    exact χ_swap (by simp [hm]) (i-j)
  · intro i
    simp [W]
  · intro i j hne
    rcases signs (sub_ne_zero.mpr hne) with he|he <;> simp [W, he]
  · ext i j
    simp [Matrix.mul_apply, W, allOne, ← Finset.mul_sum, χ_row hF]
  · ext i j
    simp only [Matrix.mul_apply, W, of_apply, core_sum hF (Complex.I_mul_I.trans hm.symm)]
    by_cases hij : i = j <;> simp [hij, allOne]

namespace Paley

variable {F : Type*} [Field F]

/-- Coordinates of the representatives (x,1) and (1,0). -/
def first : Option F → F
  | none => 1
  | some x => x

def last : Option F → F
  | none => 0
  | some _ => 1

def detRep (i j : Option F) : F := first i * last j - last i * first j

theorem det_swap (i j : Option F) : detRep j i = -detRep i j := by
  unfold detRep
  ring

theorem det_ne {i j : Option F} (h : i ≠ j) : detRep i j ≠ 0 := by
  cases i <;> cases j <;> simp_all [detRep, first, last, sub_eq_zero]

variable [Fintype F] [DecidableEq F]

def bordered (F : Type*) [Field F] [Fintype F] [DecidableEq F] (z : ℂ) :
    Matrix (Option F) (Option F) ℂ :=
  Matrix.of fun i j => z * χ (detRep i j)

theorem bordered_conference (hF : ringChar F ≠ 2) {z : ℂ}
    (hz : z*z = χ (-1 : F)) (hz' : star z * χ (-1 : F) = z)
    (hn : ‖z‖ = 1) : Conference (bordered F z) where
  herm := by
    ext i j
    simp only [conjTranspose_apply, bordered, of_apply, det_swap i j, χ_swap hz']
  diag i := by simp [bordered, detRep, mul_comm (first i) (last i)]
  flat i j h := by simp [bordered, χ_norm (det_ne h), hn]
  square := by
    have hu : z * χ (-1 : F) * z = 1 := by
      rw [mul_right_comm, hz, χ_sq (neg_ne_zero.mpr one_ne_zero)]
    have hv : z * (z * χ (-1 : F)) = 1 := by
      rw [← mul_assoc, hz, χ_sq (neg_ne_zero.mpr one_ne_zero)]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none => simp [bordered, detRep, first, last, hv]
      | some y =>
        simp [bordered, detRep, first, last, ← Finset.mul_sum, χ_col hF]
    | some x =>
      cases j with
      | none =>
        simp [bordered, detRep, first, last, ← Finset.sum_mul, ← Finset.mul_sum, χ_row hF]
      | some y =>
        simp only [bordered, of_apply, detRep, first, last, mul_zero, one_mul, zero_sub,
          mul_one, zero_mul, sub_zero, χ_one, hu, core_sum hF hz]
        by_cases he : x = y <;> simp [he]

section Inversion

variable (a : F)

/-- The projective involution x ↦ a/x. -/
def τ : Option F → Option F
  | none => some 0
  | some x => if x = 0 then none else some (a/x)

/-- The change of representative under (x,y) ↦ (a y,x). -/
def c : Option F → F
  | none => 1
  | some x => if x = 0 then a else x

variable {a}

omit [Fintype F] in
theorem involution (ha : a ≠ 0) : Function.Involutive (τ a) := by
  rintro (_|x)
  · simp [τ]
  by_cases hx : x = 0
  · simp [τ, hx]
  simp [τ, hx, div_ne_zero ha hx, ha]

omit [Fintype F] in
theorem c_product (ha : a ≠ 0) (i : Option F) : c a i * c a (τ a i) = a := by
  cases i with
  | none => simp [τ, c]
  | some x =>
    by_cases hx : x = 0
    · simp [τ, c, hx]
    simp [τ, c, hx, div_ne_zero ha hx, mul_div_cancel₀]

omit [Fintype F] in
theorem c_ne (ha : a ≠ 0) (i : Option F) : c a i ≠ 0 := by
  intro he
  apply ha
  rw [← c_product ha i, he, zero_mul]

omit [Fintype F] in
theorem first_image (a : F) (i : Option F) :
    c a i * first (τ a i) = a * last i := by
  cases i with
  | none => simp [τ, c, first, last]
  | some x =>
    by_cases hx : x = 0 <;> simp [τ, c, first, last, hx, mul_div_cancel₀]

omit [Fintype F] in
theorem last_image (a : F) (i : Option F) :
    c a i * last (τ a i) = first i := by
  cases i with
  | none => simp [τ, c, first, last]
  | some x =>
    by_cases hx : x = 0 <;> simp [τ, c, first, last, hx]

omit [Fintype F] in
theorem det_image (a : F) (i j : Option F) :
    c a i * c a j * detRep (τ a i) (τ a j) = -a * detRep i j := by
  unfold detRep
  calc
    _ = (c a i * first (τ a i)) * (c a j * last (τ a j)) -
        (c a i * last (τ a i)) * (c a j * first (τ a j)) := by ring
    _ = _ := by rw [first_image, first_image, last_image, last_image]; ring

theorem transfer (ha : a ≠ 0) (ha' : χ (-a) = -1) (i j : Option F) :
    χ (c a i) * χ (detRep (τ a i) j) = - (χ (detRep i (τ a j)) * χ (c a (τ a j))) := by
  have he := congrArg χ (det_image a i (τ a j))
  rw [involution ha j, χ_mul, χ_mul, χ_mul (-a), ha'] at he
  calc
    _ = χ (c a i) * χ (c a (τ a j)) * χ (detRep (τ a i) j) * χ (c a (τ a j)) := by
      rw [mul_right_comm _ (χ (c a (τ a j))), mul_assoc, χ_sq (c_ne ha _), mul_one]
    _ = _ := by rw [he]; ring

end Inversion

def reversing (a : F) (δ : ℂ) : Matrix (Option F) (Option F) ℂ :=
  Matrix.of fun i j => if τ a i = j then δ * χ (c a i) else 0

theorem mul_left (a : F) (δ : ℂ) (S : Matrix (Option F) (Option F) ℂ) (i j : Option F) :
    (reversing a δ * S) i j = δ * χ (c a i) * S (τ a i) j := by
  simp [Matrix.mul_apply, reversing, ite_mul]

theorem mul_right {a : F} (ha : a ≠ 0) (δ : ℂ) (S : Matrix (Option F) (Option F) ℂ)
    (i j : Option F) :
    (S * reversing a δ) i j = S i (τ a j) * (δ * χ (c a (τ a j))) := by
  simp [Matrix.mul_apply, reversing, (involution ha).eq_iff, mul_ite]

theorem reverses {a : F} (ha : a ≠ 0) (ha' : χ (-a) = -1)
    {δ : ℂ} (hd : δ * δ = χ a) (hs : star δ * χ a = δ) (hn : ‖δ‖ = 1)
    (z : ℂ) : Reverses (bordered F z) (reversing a δ) where
  herm := by
    ext i j
    rw [conjTranspose_apply]
    by_cases ht : τ a i = j
    · subst j
      have he : χ (c a (τ a i)) = χ a * χ (c a i) := by
        rw [← congrArg χ (c_product ha i), χ_mul, mul_comm (χ (c a i)), mul_assoc,
          χ_sq (c_ne ha i), mul_one]
      simp only [reversing, of_apply, involution ha i, ite_true, star_mul', star_χ]
      rw [he, ← mul_assoc, hs]
    · have ht' : τ a j ≠ i := mt (involution ha).eq_iff.mp (Ne.symm ht)
      simp [reversing, ht, ht']
  sq := by
    ext i j
    rw [mul_left]
    simp only [reversing, of_apply, involution ha i, Matrix.one_apply]
    split
    · rw [mul_mul_mul_comm, hd, ← χ_mul, c_product ha, χ_sq ha]
    · rw [mul_zero]
  anti := by
    ext i j
    rw [mul_left, Matrix.neg_apply, mul_right ha]
    simp only [bordered, of_apply]
    rw [mul_mul_mul_comm, transfer ha ha' i j]
    ring
  mono := by
    intro j
    refine ⟨τ a j, ?_, ?_⟩
    · simp [reversing, involution ha j, hn, χ_norm (c_ne ha _)]
    · intro k hne
      simp [reversing, mt (involution ha).eq_iff.mp hne]

end Paley

/-- The Paley conference matrix on the projective line and its reversing symmetry
over every finite field of odd order. -/
theorem paley_pair (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Odd (Fintype.card F)) :
    ∃ X M : Matrix (Option F) (Option F) ℂ, Conference X ∧ Reverses X M := by
  have hF := odd_char h
  obtain ⟨z,hz,hz',hn⟩ := phase_exists (neg_ne_zero.mpr (one_ne_zero' F))
  obtain ⟨b,hb⟩ := quadraticChar_exists_neg_one hF
  have ha : -b ≠ 0 := neg_ne_zero.mpr (by
    intro he
    simp [he] at hb)
  have ha' : χ (- -b) = -1 := by rw [neg_neg, χ, hb]; simp
  obtain ⟨δ,hd,hs,hdn⟩ := phase_exists ha
  exact ⟨_, _, bordered_conference hF hz hz' hn, reverses ha ha' hd hs hdn z⟩

end FR09
