module
public import SP03.JetFrameTraceAxis
public import SP03.JetTraceTilt

/-! Three rational nonvanishing tests for a trace contact. The first two
fix the principal scale by cancelling the third angular term, and the
last gives a transverse radial coefficient at the fourth order. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3000000
variable {K : Type} [Field K]

def Z₀ (P : M K) (q : B K) :=
  adj P q (E P q) + markC (stretch q (E P q)) * markW

def offset (P : M K) (q : B K) :=
  extra3 (spinLeft P q) (spinB 0 k) (left P q (E P q)) (right q (E P q)) (spinDir P q) (Z₀ P q)

def drift (P : M K) (q : B K) :=
  let L := traceL P q
  let Z := lift P q L
  let T := spinDir P q
  (1/2:K) • (spinLeft P q * Z + Z * spinB 0 k + left P q L * T + T * right q L)

def H (P : M K) (q : B K) := traceK P q (adj P q (E P q))
def N (P : M K) (q : B K) := traceN P q (adj P q (traceL P q))
def lin (P : M K) (q : B K) := tau P q (drift P q + H P q)
def quad (P : M K) (q : B K) := tau P q (N P q)
def rate (P : M K) (q : B K) := -(lin P q) / quad P q

def motionA (P : M K) (q : B K) (r : K) :=
  left P q (E P q) + r • left P q (traceL P q)
def motionB (P : M K) (q : B K) (r : K) :=
  right q (E P q) + r • right q (traceL P q)
def motionT (P : M K) (q : B K) (r : K) :=
  adj P q (E P q) + r • adj P q (traceL P q)
def motionV (P : M K) (q : B K) (r : K) :=
  stretch q (E P q) + r • stretch q (traceL P q)
def Q (P : M K) (q : B K) (r : K) := Z₀ P q + r • lift P q (traceL P q)
def R (P : M K) (q : B K) (r : K) := r • (H P q + r • N P q)
def radial (P : M K) (q : B K) :=
  let r := rate P q
  tGap (extra4 (spinLeft P q) (spinB 0 k) (motionA P q r) (motionB P q r) 0 0
      (spinDir P q) (Q P q r) (R P q r) 3 0)

variable {P : M ℂ} {q : B ℂ}
theorem traceL_tau (hq : P 2 1*q = 1) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace = 0)
    (e : (P 1 1)ᵀ * P 2 1 = P 2 1 * P 1 1)
    (b : (P 0 1)ᵀ = P 2 1 * (P 1 3 - (1/2:ℂ) • (P 1 1 * P 1 2)))
    (r : P 2 3 = (1/2:ℂ) • (P 2 1 * P 1 2)) :
    tau P q (traceL P q) = 0 := by
  simpa [tau,traceL,normTilt] using axis_cancel hq hd ht e b r (spinDir P q)

#print axioms traceL_tau
end SP03.Series.JetFrame.TraceFlow
end
