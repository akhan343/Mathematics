module
public import SP03.SymFourthWord
public import SP03.SymHiddenMinors

/-! Certificate format. Each multiplier contributes one term for every
quadratic column in its group. The regrouping by output monomial is
certified by an injection and equality of cardinalities. Multiplicities
of variables in a monomial are stored as base-eight digits. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open SymHidden SymBoundary
set_option maxHeartbeats 1500000

abbrev Grid := Array (Array ℕ)
def get (a : Grid) (i j : ℕ) := row (a[i]?.getD #[]) j

/-- Smaller blocks keep array lookups short while retaining the kernel's
fast natural arithmetic for decoding individual rows. -/
def fetch (a : Grid) (per bits i : ℕ) :=
  (get a (i/per/32) (i/per%32) >>> (bits*(i%per))) % (1 <<< bits)

def single (i : ℕ) := 1 <<< (3*i)
def sigWord : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => single (x%32) + sigWord d (x/32)

structure Layout where
  degree : ℕ
  lanes : ℕ
  start : ℕ
  n : ℕ
  count : ℕ
  volume : ℕ
  widths : ℕ
  goal : Array ℕ
  pairSigs : Grid
  multipliers : ℕ → ℕ
  outputs : ℕ → ℕ

namespace Layout
def width (a : Layout) (g : ℕ) := read a.widths g
def group (a : Layout) (i : ℕ) := a.multipliers i % 8
def size (a : Layout) (i : ℕ) := a.width (a.group i)
def off (a : Layout) (i : ℕ) := (a.multipliers i >>> 3) % 1048576
def word (a : Layout) (i : ℕ) := (a.multipliers i >>> 23) % 32768
def mono (a : Layout) (i : ℕ) := a.multipliers i >>> 38
def ways (a : Layout) (t : ℕ) := a.outputs t % 16
def lane (a : Layout) (t : ℕ) := (a.outputs t >>> 4) % 256
def prior (a : Layout) (t : ℕ) := (a.outputs t >>> 12) % 1048576
def sig (a : Layout) (t : ℕ) := (a.outputs t >>> 32) % (1 <<< 96)
def back (a : Layout) (t r : ℕ) := (a.outputs t >>> (128+22*r)) % 4194304
def index (s : ℕ) := s / 1024
def grd (s : ℕ) := s / 128 % 8
def col (s : ℕ) := s % 128

def matchTest (a : Layout) (b : Basis) := all 8 fun g =>
  (a.width g == b.width g) && all (a.width g) fun k =>
    let c := SymBoundary.pair Tables.cols (b.col g k)
    get a.pairSigs g k == single c.1.val + single c.2.val

def basicTest (a : Layout) :=
  decide (a.degree+2 ≤ 7) && decide (a.lanes ≤ 96) &&
  all a.lanes fun j =>
    let t := row a.goal j
    decide (t < a.count) && (a.lane t == j) &&
    (a.sig t == (a.degree+2) * single (a.start+j))

def offsetTest (n v : ℕ) (start size : ℕ → ℕ) (i : ℕ) :=
  (if i = 0 then start i == 0 else true) &&
  (start i + size i == if i+1<n then start (i+1) else v)

def sourceTest (a : Layout) (i : ℕ) :=
  offsetTest a.n a.volume a.off a.size i &&
    (a.mono i == sigWord a.degree (a.word i))

def termTest (a : Layout) (t r : ℕ) :=
  let s := a.back t r
  decide (index s < a.n) && (grd s == a.group (index s)) &&
  decide (col s < a.width (grd s)) &&
  (a.mono (index s) + get a.pairSigs (grd s) (col s) == a.sig t) &&
  (if r+1 < a.ways t then decide (s < a.back t (r+1)) else true)

def routeTest (a : Layout) (t : ℕ) :=
  offsetTest a.count a.volume a.prior a.ways t &&
  (if t+1 < a.count then decide (a.sig t < a.sig (t+1)) else true) &&
  (if a.lane t < a.lanes then row a.goal (a.lane t) == t else true) &&
  decide (a.ways t ≤ 10) &&
  all (a.ways t) (a.termTest t)
end Layout

structure Witness where
  mask : ℕ
  left : Grid
  right : ℕ → ℕ

namespace Witness
open Layout Fast
def leftTest (w : Witness) (a : Layout) (b : Basis) :=
  maskTest a.lanes w.mask && all 8 fun g => all (a.width g) fun k =>
    get w.left g k == spread a.lanes (b.coeff g k) 18

def rightTest (w : Witness) (i : ℕ) := (w.right i &&& w.mask) == w.right i

def entry (w : Witness) (a : Layout) (i g k : ℕ) :=
  dot a.lanes (get w.left g k) (w.right i)

def product (w : Witness) (a : Layout) (t r : ℕ) :=
  let s := a.back t r
  w.entry a (index s) (grd s) (col s)

def sumTest (w : Witness) (a : Layout) (t : ℕ) :=
  residue a.lanes (a.lane t) (total (w.product a t) (a.ways t))
end Witness

/-- Check all data shared by the two projective systems once. -/
structure Routed (a : Layout) : Prop where
  pos : 0 < a.n ∧ 0 < a.count
  basic : a.basicTest = true
  src : between 0 a.n a.sourceTest
  out : between 0 a.count a.routeTest

structure Solved (a : Layout) (b : Basis) (w : Witness) : Prop where
  shape : a.matchTest b = true
  left : w.leftTest a b = true
  right : between 0 a.n w.rightTest
  sums : between 0 a.count (w.sumTest a)

end SP03.SymFourth
end
