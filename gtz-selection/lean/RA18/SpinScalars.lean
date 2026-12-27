module
public import RA18.ShiftScalars
@[expose] public section
/-! Scalar tests for the fourth moment at mass nine tenths. -/
noncomputable section
namespace RA18.Fourth.Spin
open Relax (Y1 Z1)

def gain (x y : ℝ) := y*(8/3*x^2-18*x*y-5*y^2)

def upH (s h d x y m L N : ℝ) :=
  Shift.altitude s x y m L N + s^3*d +
  2/3*h*(2*(36/5+13/4-6*c0 s x y-s*(6*y)*L-m*(L-c0 s x y-s*(6*y)/2))-h*(6-m))

def upZ (s h x y m : ℝ) := Z1 s x y m - 2*h*m*s

def upQ (s h x y m L N : ℝ) :=
  let a := Y1 s y m
  let b := upZ s h x y m
  x*y*(a^2*N+2*a*b*L+b^2)

def loA (s k r x y m L N : ℝ) :=
  let u := 6*y
  let c := c0 s x y
  18-18*s*x-6*s*u+9*s^2*(x-y)^2-s^3*((x-y)^3-gain x y)-4*c^2 +
  4*(c-6/5)^2 + s*u*(3*L-2*N) + s^2*m*u*(x-2*r) +
  2/3*(k*s*u)*(N-12/5*L+36/25)

def slope (s k x y : ℝ) := 2/3*(18/5-2*c0 s x y-k*s*(6*y)/5)

def loH (s k r x y m L N : ℝ) := loA s k r x y m L N + (13/4)*slope s k x y

def remQ (s k r x y L : ℝ) :=
  let u := 6*y
  let z := 2-4*k/7
  (-2)*(k*s*u)*(L-6/5) + 18/35*(k*s*u)^2 + 315/4*s^2*u*(x+z^2*y+2*z*r)

def loQ (s k r x y L : ℝ) := 4/9*(13/4)^2 * (13/4+remQ s k r x y L)/30

def Upper (s h d x y m L N : ℝ) :=
  0 < upH s h d x y m L N ∧ upQ s h x y m L N < (upH s h d x y m L N)^2

def Lower (s k r₀ r₁ x y m L N : ℝ) :=
  0 < loA s k r₁ x y m L N ∧ 0 < loH s k r₁ x y m L N ∧
    loQ s k r₀ x y L < (loH s k r₁ x y m L N)^2

def Cases (x y m L N r : ℝ) :=
  (Upper (9/10) 0 0 x y m L N ∨ Upper (9/10) (1/5) 0 x y m L N) ∧
  (Upper (9/10) 0 (gain x y) x y m L N ∨ Lower (9/10) (19/4) r r x y m L (L^2))

end RA18.Fourth.Spin
