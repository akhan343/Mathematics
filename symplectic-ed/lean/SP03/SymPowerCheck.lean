module
public import SP03.SymFourthBasis
public import SP03.SymHiddenMinors

/-! Numerical predicates for simultaneous quartic reductions. Each
column of the right-hand side occupies a 28-bit digit. The first
1146 columns certify a thirteenth power and the last 46 a seventh
power modulo the first variable. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev lanes := 1192
abbrev Bank := ℕ → ℕ
abbrev Bank.fetch (a : Bank) (i : ℕ) : ℕ := a i

def rep (c : ℕ) := (((1 <<< (28*lanes))-1)/(base-1))*c
def small (w : ℕ) := (w &&& rep 1023) == w
def zeroTest (w : ℕ) :=
  let q := w/1009
  (q &&& rep 262143) == q && w == 1009*q

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

/-- A bucket records at most ten addresses with the same monomial. -/
structure Plan where
  n : ℕ
  count : ℕ
  width : ℕ → ℕ
  key : ℕ → ℕ → ℕ
  orders : Bank

namespace Plan
def packet (t : Plan) (k : ℕ) := Bank.fetch t.orders k
def sig (t : Plan) (k : ℕ) := t.packet k % (1 <<< 128)
def size (t : Plan) (k : ℕ) := (t.packet k >>> 128)%16
def back (t : Plan) (k j : ℕ) := (t.packet k >>> (132+20*j))%1048576
def a (s : ℕ) := s/512
def b (s : ℕ) := s%512

def term (t : Plan) (k j : ℕ) :=
  let s := t.back k j
  decide (a s < t.n) && decide (b s < t.width (a s)) &&
    (t.key (a s) (b s) == t.sig k) &&
    (if j+1 < t.size k then decide (s < t.back k (j+1)) else true)

def check (t : Plan) (k : ℕ) :=
  (if k+1 < t.count then decide (t.sig k < t.sig (k+1)) else true) &&
   decide (t.size k ≤ 10) && all (t.size k) (t.term k)

def SameSize (t : Plan) : Prop := total t.width t.n = total t.size t.count

structure Verified (t : Plan) : Prop where
  same : t.SameSize
  routes : between 0 t.count t.check
end Plan

def letter (i : ℕ) := if i < 8 then i+1 else if i=8 then 16 else 24
def mark (i : ℕ) := 1 <<< (4*i)
def pairMark (x : ℕ) := mark (x/32%32) + mark (x%32)

structure Chart where
  groups : Bank
  members : Bank
  pivots : Bank
  widths : ℕ
  lengths : ℕ
  labels : Bank
  triples : Bank
  shifts : Bank
  quartics : Bank
  powers : Bank
  count : ℕ
  pureX : ℕ
  pureY : ℕ

namespace Chart
def grade (t : Chart) (i : ℕ) := t.groups i
def width (t : Chart) (g : ℕ) := read t.widths g
def len (t : Chart) (g : ℕ) := read t.lengths g
def col (t : Chart) (g k : ℕ) := read (t.members g) k
def pivot (t : Chart) (g k : ℕ) := read (t.pivots g) k
def Q (t : Chart) : Plan where
  n := 538
  count := 7280
  width := fun i => if i<528 then t.width (t.grade i) else 430
  key := fun i k => if i<528 then t.labels i + t.labels (t.col (t.grade i) k)
                    else mark (letter (i-528)) + t.triples k
  orders := t.quartics

def L (t : Chart) : Plan where
  n := lanes
  count := t.count
  width := fun _ => 10
  key := fun w i => Bank.fetch t.shifts w + mark (letter i)
  orders := t.powers
end Chart

structure Data where
  trace : Bank
  left : Bank
  off : Bank
  weights : Bank
  extra : ℕ
  edge : Bank

namespace Data
open Plan

def comb (d : Data) (a w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => comb d a w r + read w r * Bank.fetch d.weights (a+r)

def pair (d : Data) (t : Chart) (i k : ℕ) :=
  let g := t.grade i
  comb d (d.off i) (d.left (t.col g k)) (t.len g) +
    read (d.trace i) (t.col g k) * d.extra

def side (d : Data) (i k : ℕ) := Bank.fetch d.edge (430*i+k)

def term (d : Data) (t : Chart) (i k : ℕ) :=
  if i<528 then d.pair t i k else d.side (i-528) k

def quartic (d : Data) (t : Chart) (k : ℕ) :=
  zeroTest (total (fun j =>
    let s := t.Q.back k j
    d.term t (a s) (b s)) (t.Q.size k))

def validW (d : Data) (t : Chart) (i : ℕ) :=
  all (t.len (t.grade i)) (fun r => small (Bank.fetch d.weights (d.off i + r)))

def validH (d : Data) (i : ℕ) := small (Bank.fetch d.edge i)

/-- The seventh-power terms with a factor X₁ are irrelevant when X₁=0. -/
def skip (z : ℕ) := decide (z%16 ≠ 0 ∧ (z >>> 4)%16 ≠ 0)

def coeff (d : Data) (t : Chart) (k u : ℕ) :=
  total (fun j =>
    let s := t.L.back k j
    digit (d.side (b s) u) (a s)) (t.L.size k)

def finalTest (d : Data) (t : Chart) (u k : ℕ) :=
  skip (t.L.sig k) || (d.coeff t k u + (if (k=t.pureX ∧ u=429) ∨ (k=t.pureY ∧ u=350) then 1 else 0)) %
    1009 == 0
end Data
end SP03.SymPower
end
