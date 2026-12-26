module
public import SP03.SymAffineThreeTest

/-! Encode the 524 simultaneous quartic inclusions in parallel with
one spare digit. A right side of zero uses the out-of-range index. -/
@[expose] public section
namespace SP03.SymAffine.Next
open SymHidden
set_option maxHeartbeats 2000000

abbrev count := 525

def mask (c : ℕ) := (((1 : ℕ) <<< (28*count)) - 1) / (SymHidden.base-1) * c
def valid (c x : ℕ) := (x &&& mask c) == x
def unitAt (i : ℕ) := if i<count then 1 <<< (28*i) else 0
def residual (i v : ℕ) :=
  let u := unitAt i
  let q := (v-u)/1009
  valid 262143 q && v == u + 1009*q

end SP03.SymAffine.Next
