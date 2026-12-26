module
public import SP03.SymPowerCheck

/-! A shift of the multiplier monomial sends a consecutive interval of
source coefficients to a consecutive interval of target coefficients.
Use a list of these intervals to avoid decoding entries individually. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Shift

def width (n : ℕ) := 1 <<< (28*n)
def take (x n : ℕ) := x % width n
def drop (x n : ℕ) := x >>> (28*n)
def put (x n : ℕ) := x <<< (28*n)

def len (z : ℕ) := z % 2048
def dst (z : ℕ) := z/2048%8192

def move : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, z, x => put (take x (len z)) (dst z) + move n (z >>> 24) (drop x (len z))

def correct (a b : ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, start, _ => start == lanes
  | n+1, z, start, lower =>
    decide (lower ≤ dst z) && decide (dst z + len z ≤ N) &&
    (all (len z) fun j => a (start+j) == b (dst z+j)) &&
    correct a b N n (z >>> 24) (start+len z) (dst z+len z)

structure Maps where
  lengths : ℕ
  moves : Array ℕ
  keep : ℕ

def Maps.size (m : Maps) (i : ℕ) := read m.lengths i
def Maps.shift (m : Maps) (i x : ℕ) := move (m.size i) (row m.moves i) x
def Maps.matches (m : Maps) (t : Chart) (i : ℕ) :=
  correct (fun w => t.L.key w i) t.L.sig t.count (m.size i) (row m.moves i) 0 0
def Maps.clears (m : Maps) (t : Chart) (k : ℕ) :=
  Data.skip (t.L.sig k) || digit m.keep k == base-1

def collected (m : Maps) (d : Data) (u : ℕ) :=
  total (fun i => m.shift i (d.side i u)) 10
def bonus (t : Chart) (u : ℕ) :=
  (if u=429 then put 1 t.pureX else 0) + (if u=350 then put 1 t.pureY else 0)

def ones (n : ℕ) := (width n - 1) / (base - 1)
def finish (m : Maps) (d : Data) (t : Chart) (u : ℕ) :=
  let v := (collected m d u + bonus t u) &&& m.keep
  let q := v/1009
  (q &&& (ones t.count * 15)) == q && v == 1009*q

structure Sound (m : Maps) (t : Chart) : Prop where
  fits : all 10 (m.matches t) = true
  clears : all t.count (m.clears t) = true
  headX : t.pureX < t.count ∧ t.L.sig t.pureX = 10 * mark 1
  headY : t.pureY < t.count ∧ t.L.sig t.pureY = 1 + 4 * mark 2

end Shift
end SP03.SymPower
end
