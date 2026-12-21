module
public import SP03.Cancellation

/-! Coefficient extraction for the bivariate rational functions of the two-plane calculation.
This file starts from the three numerators and their geometric denominators. -/
@[expose] public section
namespace SP03.Two
open Finset

/-- Common denominator (1-x)^2 (1-y)^2. The constructors give the remaining
factors (1-xy)^3, (1-xy)(1-xy²) and (1-xy)^2 respectively. -/
inductive Kind where
  | both | mixed | neither

/-- For a fixed y-degree j of the extra factors, collect the x contributions.
On the mixed denominator l is the exponent of xy². -/
def inner : Kind → ℕ → ℤ → ℤ
  | .both, j, w => ∑ l ∈ range (j+1), ((l:ℤ)+1)*w
  | .mixed, j, w => ∑ l ∈ range (j/2+1), (w+l)
  | .neither, j, w => ((j:ℤ)+1)*w

def twice : Kind → ℕ → ℤ → ℤ
  | .both, j, w => ((j:ℤ)+1)*(j+2)*w
  | .mixed, j, w => ((↑(j/2:ℕ):ℤ)+1)*(2*w+↑(j/2:ℕ))
  | .neither, j, w => 2*((j:ℤ)+1)*w

theorem inner_eval (i : Kind) (j : ℕ) (w : ℤ) :
    2*inner i j w = twice i j w := by
  cases i
  · induction j with
    | zero => simp [inner, twice]
    | succ j ih =>
      simp only [inner, twice] at *
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  · simp only [inner, twice]
    generalize j/2 = r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  · simp [inner, twice, mul_assoc]

/-- Coefficient of x^(m-1) y^(m-1) with numerator x^p y^q for m ≥ 1, p ≤ q+1.
The y-factor forces j < m-q and in this range m-j-p is nonnegative. -/
def term (i : Kind) (m p q : ℕ) : ℤ :=
  ∑ j ∈ range (m-q), ((m:ℤ)-q-j)*inner i j ((m:ℤ)-p-j)

def moment (i : Kind) (k : ℕ) (h : ℤ) : ℤ :=
  ∑ j ∈ range k, ((k:ℤ)-j)*inner i j ((k:ℤ)-j+h)

theorem term_moment (i : Kind) (m p q : ℕ) :
    term i m p q = moment i (m-q) ((q:ℤ)-p) := by
  unfold term moment
  by_cases h : q ≤ m
  · rw [Nat.cast_sub h]
    refine sum_congr rfl fun j _ => ?_
    rw [show (m:ℤ)-q-j+(q-p) = (m:ℤ)-p-j by ring]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private def pairSum (k h t : ℤ) : ℤ :=
  720*t^4 + t^3*(-640*h-1120*k+80) +
  t^2*(480*h*k-240*h+480*k^2-480*k-480) +
  t*(480*h*k+400*h+480*k^2+640*k+160)

private def primitive : Kind → ℤ → ℤ → ℕ → ℤ
  | .both, k, h, j =>
    let t := (j:ℤ)
    4*(12*t^5 + t^4*(-15*h-30*k+15) + t^3*(20*h*k-30*h+20*k^2-60*k-30) +
      t^2*(60*h*k+15*h+60*k^2+30*k-15) + t*(40*h*k+30*h+40*k^2+60*k+18))
  | .mixed, k, h, j =>
    let t := (↑(j/2:ℕ):ℤ)
    pairSum k h t + 240*↑(j%2:ℕ)*(k-2*t)*(t+1)*(2*(k-2*t+h)+t)
  | .neither, k, h, j =>
    let t := (j:ℤ)
    4*(30*t^4 + t^3*(-40*h-80*k-20) + t^2*(60*h*k+60*k^2-30) +
      t*(60*h*k+40*h+60*k^2+80*k+20))

def formula : Kind → ℤ → ℤ → ℤ → ℤ
  | .both, k, h, _ => 4*k*(k+1)*(k+2)*(k+3)*(5*h+2*k+3)
  | .mixed, k, h, e => 5*k*(k+2)*(8*h*k+20*h+5*k^2+16*k+8) + e*15*(4*h+2*k+1)
  | .neither, k, h, _ => 40*k*(k+1)*(k+2)*(2*h+k+1)

private theorem step (i : Kind) (k h : ℤ) (j : ℕ) :
    480*((k-j)*inner i j (k-j+h)) = primitive i k h (j+1) - primitive i k h j := by
  rw [show (480:ℤ)*((k-j)*inner i j (k-j+h)) =
      240*(k-j)*(2*inner i j (k-j+h)) by ring, inner_eval]
  cases i
  · simp only [twice, primitive]; push_cast; ring
  · simp only [twice, primitive, pairSum]
    by_cases e : j%2=0
    · rw [e, show (j+1)/2 = j/2 by omega, show (j+1)%2 = 1 by omega,
        show (j:ℤ)=2*↑(j/2:ℕ) by omega]
      push_cast
      ring
    · rw [show j%2 = 1 by omega, show (j+1)/2 = j/2+1 by omega,
        show (j+1)%2 = 0 by omega, show (j:ℤ)=2*↑(j/2:ℕ)+1 by omega]
      push_cast
      ring
  · simp only [twice, primitive]; push_cast; ring

theorem moment_eval (i : Kind) (k : ℕ) (h : ℤ) :
    480 * moment i k h = formula i k h (↑(k%2:ℕ)) := by
  unfold moment
  rw [mul_sum]
  simp only [step]
  rw [sum_range_sub (primitive i k h)]
  cases i
  · simp only [primitive, formula, Nat.cast_zero]; ring
  · simp only [primitive, formula, pairSum]
    by_cases e : k%2=0
    · rw [e, show (k:ℤ)=2*↑(k/2:ℕ) by omega]
      norm_num
      ring
    · rw [show k%2=1 by omega, show (k:ℤ)=2*↑(k/2:ℕ)+1 by omega]
      norm_num
      ring
  · simp only [primitive, formula, Nat.cast_zero]; ring

def offset (m q : ℕ) : ℤ := if q%2=0 then ↑(m%2:ℕ) else 1-↑(m%2:ℕ)

theorem term_eval (i : Kind) (m p q : ℕ) (hm : 2 ≤ m) (hq : q ≤ 4) :
    480 * term i m p q = formula i ((m:ℤ)-q) ((q:ℤ)-p) (offset m q) := by
  rw [term_moment, moment_eval]
  unfold offset
  by_cases h : q ≤ m
  · rw [Nat.cast_sub h]
    split <;> congr 1 <;> omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    have e : (m:ℤ)-q = -1 ∨ (m:ℤ)-q = -2 := by omega
    rcases e with e | e
    · rw [e, show (if q%2=0 then (↑(m%2:ℕ):ℤ) else 1-↑(m%2:ℕ))=1 by split <;> omega]
      cases i <;> norm_num [formula]; ring
    · rw [e, show (if q%2=0 then (↑(m%2:ℕ):ℤ) else 1-↑(m%2:ℕ))=0 by split <;> omega]
      cases i <;> norm_num [formula]

/-- The three numerators expanded in the monomial basis. -/
def poly00 (f : ℕ → ℕ → ℤ) : ℤ :=
  4*(3*f 3 4 + 3*f 4 3 + 45*f 3 3 - 5*f 2 3 - 5*f 3 2 - 24*f 2 2 -
    2*f 1 2 - 2*f 2 1 - 13*f 1 1)

def poly01 (f : ℕ → ℕ → ℤ) : ℤ :=
  4*(3*f 3 3 + f 2 4 + 16*f 2 3 + 22*f 2 2 + 3*f 2 1 + 9*f 1 2 + 10*f 1 1)

def poly11 (f : ℕ → ℕ → ℤ) : ℤ :=
  -4*(f 3 2 + f 2 3 + 12*f 2 2 + 5*f 2 1 + 5*f 1 2 + 8*f 1 1)

def diagonal (m : ℕ) : ℤ :=
  poly00 (term .both m) + 2*poly01 (term .mixed m) + poly11 (term .neither m)

private theorem scaled (m : ℕ) (hm : 2 ≤ m) :
    480 * diagonal m = -320 * m * ((m:ℤ)-1) * (8*(m:ℤ)^2 - 32*m + 35) := by
  let f := fun i p q => 480 * term i m p q
  calc
    _ = poly00 (f .both) + 2*poly01 (f .mixed) + poly11 (f .neither) := by
      unfold diagonal poly00 poly01 poly11 f
      ring
    _ = _ := by
      have e (i : Kind) (p q : ℕ) (hq : q ≤ 4) :
          f i p q = formula i ((m:ℤ)-q) ((q:ℤ)-p) (offset m q) := term_eval i m p q hm hq
      simp only [poly00, poly01, poly11, e _ _ 1 (by decide), e _ _ 2 (by decide),
        e _ _ 3 (by decide), e _ _ 4 (by decide), formula, offset]
      norm_num
      ring

theorem diagonal_formula (m : ℕ) :
    3 * diagonal m = -2 * m * ((m:ℤ)-1) * (8*(m:ℤ)^2 - 32*m + 35) := by
  match m with
  | 0 | 1 => simp [diagonal, poly00, poly01, poly11, term]
  | m+2 =>
    have h := scaled (m+2) (by omega)
    apply mul_left_cancel₀ (show (160:ℤ) ≠ 0 by decide)
    rw [← mul_assoc, show (160:ℤ)*3=480 by decide, h]
    ring

theorem diagonal_four :
    poly00 (term .both 4) = -2168 ∧ poly01 (term .mixed 4) = 1616 ∧
    poly11 (term .neither 4) = -1344 ∧ diagonal 4 = -280 := by
  norm_num [diagonal, poly00, poly01, poly11, term, inner, sum_range_succ]

end SP03.Two
