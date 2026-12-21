module
public import SP03.JetFrameSpinSolve
public import SP03.JetFrameCubeFormula

/-! The two cancellations before the cubic radial test. All quantities
used by the test are rational operations in the normalized frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2600000
variable {K : Type} [Field K]

def markF (P : M K) (q : B K) := -(q * (canonical P).linear 2 0)
def markV (P : M K) (q : B K) := (-(canonical P).linear 3 2 + (markF P q)ᵀ)*k
def markC (v : B K) : M K := !![0,0,0,0;0,0,0,0;0,0,0,0;v,0,0,0]
def markW : M K := !![0,0,-k,0;0,0,0,0;0,0,0,0;0,0,0,0]

def markLeft (P : M K) (q : B K) : M K :=
  let L := (canonical P).linear
  let f := markF P q
  spinA (L 3 3 - L 3 1*q*P 2 3)ᵀ ((2:K)⁻¹ • (P 0 1*f))
    (L 3 1*q)ᵀ ((2:K)⁻¹ • (L 1 0 + P 1 1*f))

def markBase (P : M K) (q : B K) : M K :=
  -(canonical P).linear - markLeft P q * P - P * spinB (markF P q) 0 -
    markC (markV P q) * markW

def markSecond (P T A B C : M K) : M K :=
  linearDeriv P T + (canonical P).quadratic - (1/2:K) • (C*P) -
    (1/2:K) • (A*A*P) - A*P*B - (1/2:K) • (P*B*B)

def markAngle (P : M K) (q : B K) : K :=
  let E := markSecond P (markBase P q) (markLeft P q) (spinB (markF P q) 0) (markC (markV P q))
  (-(E 3 2 + q * (E 2 0 - P 2 3 * E 3 0)).trace) / spinSlope P q

def markThird (P T A B E : M K) : M K :=
  quadDeriv P T + A*E + E*B + (1/4:K) • (A*A*A*P+P*B*B*B) +
    (1/2:K) • (A*A*P*B+A*P*B*B)

def markGap (P : M K) (q : B K) : K :=
  let θ := markAngle P q
  let T := markBase P q + θ • spinDir P q
  let A := markLeft P q + θ • spinLeft P q
  let B := spinB (markF P q) (θ • k)
  let E := markSecond P T A B (markC (markV P q))
  let G := markThird P T A B E
  G 3 0 0 1 - G 3 0 1 0

def markAccel (P T T' A B C H : M ℂ) : M ℂ :=
  let E := T' + spinAccel P T A B C
  linearDeriv P T' + quadDeriv P T + H + A*E + E*B + (1/4:ℂ) • (A*A*A*P+P*B*B*B) +
    (1/2:ℂ) • (A*A*P*B+A*P*B*B)

def markExtra (P T A B C C' N : M ℂ) :=
  N + C * ((middleDeriv P T + (canonical P).last) * g -
      (1/2:ℂ) • (T + (canonical P).linear)) +
    C' * ((canonical P).middle * g + A*anchor + anchor*B - (1/2:ℂ) • P)

end SP03.Series.JetFrame
end
