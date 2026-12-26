module
public import SP03.SymPowerScatter
public import SP03.SymPowerTraceData

/-! Checks on the quadratic columns, the labels of the retained triples,
and the two right-hand sides. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open SymBoundary

structure Index where
  back : ℕ
  masks : Array ℕ

def nibble (s i : ℕ) := (s >>> (4*i)) % 16

def columnTest (t : Chart) (u : Index) (i : ℕ) :=
  let g := t.grade i
  let k := read u.back i
  decide (g < 8) && (g == SymFourth.groupAt i) &&
    (t.labels i == pairMark (row Tables.cols i)) &&
    decide (k < t.width g) && (t.col g k == i)

def groupTest (t : Chart) (u : Index) (g : ℕ) :=
  decide (t.len g ≤ 29) &&
  (all (t.width g) fun j =>
    let i := t.col g j
    decide (i < 528) && (t.grade i == g) && (read u.back i == j)) &&
  (all (t.len g) fun r =>
    let i := t.pivot g r
    decide (i < 128) && (t.grade i == g)) &&
  all 528 fun i => (t.grade i == g) || (read (row u.masks g) i == 0)

def rowTest (t : Chart) (d : Data) (p : Bool) (u : Index) (i : ℕ) :=
  let g := t.grade i
  (d.trace i == row (Trace.table p) i) &&
  ((d.trace i &&& row u.masks g) == d.trace i) &&
  all (t.len g) fun r =>
    read (d.left i) r == SymFourth.rawCoeff p (t.pivot g r) i

def loose (s : ℕ) := all 32 fun j => decide (nibble s j ≤ 14)

structure Form (t : Chart) (u : Index) : Prop where
  columns : all 528 (columnTest t u) = true
  groups : all 8 (groupTest t u) = true
  shifts : all lanes (fun i => loose (Bank.fetch t.shifts i)) = true
  triples : all 430 (fun i => loose (t.triples i)) = true
  one : t.triples 429 = 3*mark 1
  two : t.triples 350 = 3*mark 2

structure Checked (t : Chart) (u : Index) (p : Bool) (d : Data) (m : Shift.Maps) : Prop where
  coeff : between 0 528 (rowTest t d p u)
  extra : small d.extra = true
  W : between 0 528 (d.validW t)
  H : between 0 4300 d.validH
  reductions : between 0 7280 (d.quartic t)
  sums : between 0 430 (Shift.finish m d t)
end SP03.SymPower
end
