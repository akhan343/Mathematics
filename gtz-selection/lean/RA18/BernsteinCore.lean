module
public import Mathlib
@[expose] public section

/-!
Small tensor-product Bernstein certificates on the unit square.
The coefficients include the binomial factors. Bisection multiplies all child
coefficients by a positive power of two, so only integer arithmetic is needed.
-/

noncomputable section
namespace RA18.Bern

def B3 (x a b c d : ℝ) :=
  (1-x)^3*a + x*(1-x)^2*b + x^2*(1-x)*c + x^3*d

def B4 (x a b c d e : ℝ) :=
  (1-x)^4*a + x*(1-x)^3*b + x^2*(1-x)^2*c + x^3*(1-x)*d + x^4*e

def B5 (x a b c d e f : ℝ) :=
  (1-x)^5*a + x*(1-x)^4*b + x^2*(1-x)^3*c + x^3*(1-x)^2*d + x^4*(1-x)*e + x^5*f

lemma B3_pos {x a b c d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < B3 x a b c d := by
  unfold B3
  rcases hx.eq_or_lt with h|h
  · simp [←h,ha]
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx'
  positivity

lemma B4_pos {x a b c d e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < B4 x a b c d e := by
  unfold B4
  rcases hx.eq_or_lt with h|h
  · simp [←h,ha]
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx'
  positivity

lemma B5_pos {x a b c d e f : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    0 < B5 x a b c d e f := by
  unfold B5
  rcases hx.eq_or_lt with h|h
  · simp [←h,ha]
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx'
  positivity

abbrev Grid := Fin 5 → Fin 4 → ℤ

def row (A : Grid) (j : Fin 5) (y : ℝ) :=
  B3 y (A j 0) (A j 1) (A j 2) (A j 3)

def eval (A : Grid) (x y : ℝ) :=
  B4 x (row A 0 y) (row A 1 y) (row A 2 y) (row A 3 y) (row A 4 y)

def Good (A : Grid) := ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 < eval A x y

theorem good_of_pos (A : Grid) (h : ∀ i j, 0 < A i j) : Good A := by
  intro x y hx hx' hy hy'
  have hr (j) : 0 < row A j y := by
    refine B3_pos hy hy' ?_ ?_ ?_ ?_ <;> exact Int.cast_pos.mpr (h _ _)
  exact B4_pos hx hx' (hr 0) (hr 1) (hr 2) (hr 3) (hr 4)

def leftX (A : Grid) : Grid := fun i j =>
  let a := A 0 j
  let b := A 1 j
  let c := A 2 j
  let d := A 3 j
  let e := A 4 j
  ![16*a, 8*(4*a+b), 4*(6*a+3*b+c), 2*(4*a+3*b+2*c+d), a+b+c+d+e] i

def rightX (A : Grid) : Grid := fun i j =>
  let a := A 0 j
  let b := A 1 j
  let c := A 2 j
  let d := A 3 j
  let e := A 4 j
  ![a+b+c+d+e, 2*(b+2*c+3*d+4*e), 4*(c+3*d+6*e), 8*(d+4*e), 16*e] i

def leftY (A : Grid) : Grid := fun i j =>
  let a := A i 0
  let b := A i 1
  let c := A i 2
  let d := A i 3
  ![8*a, 4*(3*a+b), 2*(3*a+2*b+c), a+b+c+d] j

def rightY (A : Grid) : Grid := fun i j =>
  let a := A i 0
  let b := A i 1
  let c := A i 2
  let d := A i 3
  ![a+b+c+d, 2*(b+2*c+3*d), 4*(c+3*d), 8*d] j

set_option maxHeartbeats 3000000 in
lemma leftX_eval (A : Grid) (x y : ℝ) : eval (leftX A) (2*x) y = 16 * eval A x y := by
  simp [eval,row,B4,B3,leftX]
  ring

set_option maxHeartbeats 3000000 in
lemma rightX_eval (A : Grid) (x y : ℝ) : eval (rightX A) (2*x-1) y = 16 * eval A x y := by
  simp [eval,row,B4,B3,rightX]
  ring

set_option maxHeartbeats 3000000 in
lemma leftY_eval (A : Grid) (x y : ℝ) : eval (leftY A) x (2*y) = 8 * eval A x y := by
  simp [eval,row,B4,B3,leftY]
  ring

set_option maxHeartbeats 3000000 in
lemma rightY_eval (A : Grid) (x y : ℝ) : eval (rightY A) x (2*y-1) = 8 * eval A x y := by
  simp [eval,row,B4,B3,rightY]
  ring

theorem goodX (A : Grid) (hl : Good (leftX A)) (hr : Good (rightX A)) : Good A := by
  intro x y hx hx' hy hy'
  by_cases h : 2*x ≤ 1
  · have hh := hl (2*x) y (by linarith) h hy hy'
    rw [leftX_eval] at hh
    linarith
  · have hh := hr (2*x-1) y (by linarith) (by linarith) hy hy'
    rw [rightX_eval] at hh
    linarith

theorem goodY (A : Grid) (hl : Good (leftY A)) (hr : Good (rightY A)) : Good A := by
  intro x y hx hx' hy hy'
  by_cases h : 2*y ≤ 1
  · have hh := hl x (2*y) hx hx' (by linarith) h
    rw [leftY_eval] at hh
    linarith
  · have hh := hr x (2*y-1) hx hx' (by linarith) (by linarith)
    rw [rightY_eval] at hh
    linarith

end RA18.Bern
