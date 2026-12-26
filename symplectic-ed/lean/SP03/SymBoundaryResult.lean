module
public import SP03.SymBoundaryMiddle
public import SP03.SymBoundaryWords

/-! Two concrete lists of polynomial row inclusions suffice for the
two projective spans. No free choice of pivots or representatives remains. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

open Tail

def ordinary : Lists where
  n5 := 8354
  n6 := 6825
  n7 := 4816
  a3 := link Test0.words3 400 (by decide)
  a4 := link Test0.words4 2641 (by decide)
  a5 := link Test0.words5 8097 (by decide)
  a6 := link Test0.words6 8354 (by decide)
  a7 := link Test0.words7 6825 (by decide)
  a8 := link Test0.words8 4816 (by decide)
  a9 := takeIndex Test0.nine 2301 (by decide)
  a10 := takeIndex Test0.ten 509 (by decide)
  choose := takeIndex Test0.chosen 509 (by decide)
  A := wide 75 Test0.A
  B := wide 75 Test0.B

def mixed : Lists where
  n5 := 8415
  n6 := 6854
  n7 := 4844
  a3 := link Test1.words3 400 (by decide)
  a4 := link Test1.words4 2641 (by decide)
  a5 := link Test1.words5 8097 (by decide)
  a6 := link Test1.words6 8415 (by decide)
  a7 := link Test1.words7 6854 (by decide)
  a8 := link Test1.words8 4844 (by decide)
  a9 := takeIndex Test1.nine 2301 (by decide)
  a10 := takeIndex Test1.ten 509 (by decide)
  choose := takeIndex Test1.chosen 509 (by decide)
  A := wide 75 Test1.A
  B := wide 75 Test1.B

theorem ordinary_spans (h : ordinary.Checks false) : Spans Marked.chart false :=
  ordinary.close Test0.checked h

theorem mixed_spans (h : mixed.Checks true) : Spans Marked.chart true :=
  mixed.close Test1.checked h

#print axioms ordinary_spans
#print axioms mixed_spans
end SP03.SymBoundary
end
