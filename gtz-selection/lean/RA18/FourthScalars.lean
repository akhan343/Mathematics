module
public import Mathlib
@[expose] public section
/-! The scalar lower bound after completing the operator square. -/
noncomputable section
namespace RA18.Fourth

def c0 (s x y : ℝ) := 9/8 + 3*s*x/8 - 3*s*y/2

def H0 (s x y m : ℝ) :=
  let c := c0 s x y
  let W := x+4*y
  18-18*s*x-36*s*y+9*s^2*(x-y)^2-s^3*(x-y)^3-4*c^2-
  (9/2)*s^2*y*W+(2/3)*m*(c^2-6*s*y*c+(9/4)*s^2*y*W)

def X0 (s x y m : ℝ) :=
  18*s*y+(9/2)*s^2*y*x+(2/3)*m*(-2*c0 s x y+6*s*y)

def Y0 (s y m : ℝ) := -18*s^2*y+2*s*m

def Z0 (s x y m : ℝ) := -18*s^2*y+(2/3)*m*(-3*s*c0 s x y+9*s^2*y)

def height (s x y m L N : ℝ) :=
  H0 s x y m + ((2/3)*m-12*s*y)*N + X0 s x y m * L

def radicand (s x y m L N : ℝ) :=
  let Y := Y0 s y m
  let Z := Z0 s x y m
  x*y*(Y^2*N + 2*Y*Z*L + Z^2)

def objH (x p l n : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+L*(3-L)*n
  height (7/8) x y m L N

def objD (x p l n : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+L*(3-L)*n
  (height (7/8) x y m L N)^2 - radicand (7/8) x y m L N

end RA18.Fourth
