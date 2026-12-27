module
public import RA18.FourthScalars
@[expose] public section
/-! Scalar terms after subtracting the rank-one operator s b bᵀ
from the test matrix in the residual trace inequality. -/
noncomputable section
namespace RA18.Fourth.Relax

def altitude (s x y m L N : ℝ) :=
  height s x y m L N + (3/4)*s^3*(x-y)^3 + 8*s*y*(N-m*L-c0 s x y*(L-m))

def Y1 (s y m : ℝ) := Y0 s y m + 12*s^2*y
def Z1 (s x y m : ℝ) := Z0 s x y m - 12*s^2*y*m

def rad (s x y m L N : ℝ) :=
  let Y := Y1 s y m
  let Z := Z1 s x y m
  x*y*(Y^2*N + 2*Y*Z*L + Z^2)

def objH (x p l n : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+L*(3-L)*n
  altitude (11/12) x y m L N

def objD (x p l n : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+L*(3-L)*n
  (altitude (11/12) x y m L N)^2 - rad (11/12) x y m L N

end RA18.Fourth.Relax
