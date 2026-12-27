module
public import Mathlib
@[expose] public section
/-! Polynomial after clearing denominators in the six-row estimate. -/
noncomputable section
namespace RA18.Adapt

def poly (z t l : ℝ) : ℝ :=
  let d := z-0.2
  let a := 0.2+2*(0.03+t)
  let b := 0.2+2*(0.03+l)
  let A := 2*z+3*(0.03+t)
  let B := 2*z+3*(0.03+l)
  let H := z+3*t
  let I := z+3*l
  let Y := 0.8-t-l
  let K := 4*z+3*Y
  let u := 2*t*(1-t)
  let v := 2*l*(1-l)
  let R := b*I+B*2*(1-l)
  ((1-d-t)*a*H-A*u)*(b*I-d*(b*I+R)/2)*K-d*R*(H*t+u)*a*K-
    (11*z-0.8)*a*b*(u*I*K+v*H*K+2*Y*(4-Y)*H*I-2.2*H*I*K)

end RA18.Adapt
