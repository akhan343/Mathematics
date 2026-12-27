module
public import RA18.SpinBlendScalars
@[expose] public section
/-! Scalar endpoint tests at a rational mass above the icosahedral root. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp
open Blend (tilt delta loss Cube)
open Relax (Y1)

def cutoff (y : ℝ) := 13/4-7*y

def base (s k b x y m L N : ℝ) :=
  loA s k 0 x y m L N + s^3*(delta x y - gain x y) +
  (2*b-b^2)*s^2*x*(6*y)*(L-m)

def grad (s k M x y L : ℝ) :=
  slope s k x y - 1/4 - (2/135)*(M+remQ s k 0 x y L)

def gradMixed (s k y : ℝ) := 7/3*(2-4*k/7)*s^2*(6*y)

def lower (s k b M t x y m L N : ℝ) :=
  base s k b x y m L N + t*grad s k M x y L

def linear (s k b t x y m : ℝ) :=
  loss s x y m - 2*b*s^2*m*(6*y) + t*gradMixed s k y

def adj (s h t x y m L N : ℝ) :=
  upH s h (delta x y) x y m L N + 4/3*h*(t-13/4)

def altitude (s k w b h M t x y m L N : ℝ) :=
  adj s h t x y m L N + w*lower s k b M t x y m L N

def coeffY (s w b y m : ℝ) := Y1 s y m - 2*w*b*s^2*(6*y)

def coeffZ (s k w b h t x y m : ℝ) :=
  upZ s h x y m - tilt s x y - w*linear s k b t x y m

def radiusSq (s k w b h t x y m L N : ℝ) :=
  let Y := coeffY s w b y m
  let Z := coeffZ s k w b h t x y m
  x*y*(Y^2*N+2*Y*Z*L+Z^2)

def Test (s k w b h M t x y m L N : ℝ) :=
  0 < altitude s k w b h M t x y m L N ∧
  radiusSq s k w b h t x y m L N < (altitude s k w b h M t x y m L N)^2

def Zero (x y m L N : ℝ) := Test (61/67) 0 0 0 0 0 0 x y m L N

def highTest (x y m L N : ℝ) := Zero x y m L N ∨
  Test (61/67) 0 0 0 (11/50) 0 (cutoff y) x y m L N

def rangeTest (t M x y m L N : ℝ) := Zero x y m L N ∨
  ∃ k w b h : ℝ, 0 ≤ w ∧
    Test (61/67) k w b h M t x y m L N ∧ Test (61/67) k w b h M M x y m L N

def mediumTest (x y m L N : ℝ) := rangeTest 2 (cutoff y) x y m L N

def lowTest (x p l : ℝ) := Cube (rangeTest 0 2) (99/100*x) p l

end RA18.Fourth.Spin.Sharp
