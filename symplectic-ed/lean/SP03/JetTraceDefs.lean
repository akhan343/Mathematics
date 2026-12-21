module
public import SP03.JetTraceShearModel
public import SP03.JetFrameCubeBlock

/-! Regular coefficients for the symmetric blocks across a simple trace zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {K : Type} [Field K]

def tGap (A : B K) := A 0 1 - A 1 0
def tLeft (P T : M K) := tGap (P 2 1 * (T 1 1).adjugate)
def tRight (P T : M K) := tGap ((P 1 1).adjugate * T 1 2)

def tAlpha (P T V : M K) := -(tLeft P V + tLeft V P + tLeft T T) / (T 1 1).trace
def tAlpha' (P T V W : M K) :=
  (-(tLeft P W + tLeft W P + (tLeft V T + tLeft T V)) - tAlpha P T V * (V 1 1).trace) /
    (T 1 1).trace

def tBeta (P T : M K) := -tRight P P / (T 1 1).trace
def tBeta' (P T V : M K) :=
  (-(tRight T P + tRight P T) - tBeta P T * (V 1 1).trace) / (T 1 1).trace
def tBeta'' (P T V W : M K) :=
  (-(tRight V P + tRight T T + tRight P V) - tBeta' P T V * (V 1 1).trace -
      tBeta P T * (W 1 1).trace) / (T 1 1).trace

def tA (P T V : M K) : B K := tAlpha P T V • k
def tA' (P T V W : M K) : B K := tAlpha' P T V W • k
def tS (P : M K) := -P 2 1 * (P 1 1)⁻¹
def tS' (P T V : M K) := (tA P T V - T 2 1 - tS P * T 1 1) * (P 1 1)⁻¹
def tS'' (P T V W : M K) :=
  (tA' P T V W - V 2 1 - tS' P T V * T 1 1 - tS P * V 1 1) * (P 1 1)⁻¹

def tZ (P T : M K) := (P 1 1)⁻¹ * (tBeta P T • k)
def tZ' (P T V : M K) := (P 1 1)⁻¹ * (tBeta' P T V • k - P 1 2 - T 1 1 * tZ P T)
def tZ'' (P T V W : M K) :=
  (P 1 1)⁻¹ * (tBeta'' P T V W • k - T 1 2 - T 1 1 * tZ' P T V - V 1 1 * tZ P T)

def tSweep (P T V W Y : M ℂ) :=
  putM P + parameter • putM T + parameter^2 • putM V + parameter^3 • putM W + parameter^4 • putM Y

end SP03.Series.JetFrame
end
