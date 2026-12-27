module
public import RA18.RelaxedScalars
@[expose] public section
/-! The trace bound for the original cubic using the shifted operator. -/
noncomputable section
namespace RA18.Fourth.Shift

def altitude (s x y m L N : ℝ) :=
  height s x y m L N + 8*s*y*(N-m*L-c0 s x y*(L-m))

def objH (x p l n : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+L*(3-L)*n
  altitude (43/49) x y m L N

def objD (x p l n : ℝ) :=
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+L*(3-L)*n
  (altitude (43/49) x y m L N)^2 - Relax.rad (43/49) x y m L N

end RA18.Fourth.Shift
