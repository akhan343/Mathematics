module
public import SP03.SymSparseData

/-! The sparse lookup and its concrete checks. Each row consists of
20-bit terms with a low ten-bit weight and a high ten-bit column. -/
@[expose] public section
namespace SP03.SymSparse
open SymHidden SymBoundary SymmetricCut.Place.TracePole.Macaulay.Steps
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
set_option Elab.async false

def number (i l : ℕ) : ℕ := (indexWord >>> (10*(32*i+l))) % 1024

def pivot (p : Bool) (j : ℕ) : ℕ :=
  (row (if p then blocks1 else blocks0) (j/8) >>> (1920*(j%8))) % (2^1920)

def rowCode (p : Bool) (j : ℕ) : ℕ :=
  if j < 128 then pivot p j else 1+1024*(j-128)

def code (p : Bool) (i l : ℕ) : ℕ := rowCode p (number i l)

def target (w : ℕ) : Fin 400 :=
  ⟨(w / 1024 % 1024) % 400,Nat.mod_lt _ (by decide)⟩

def tsum : ℕ → ℕ → (Fin 400 → F) → F
  | 0,_,_ => 0
  | n+1,w,z =>
    if w=0 then 0 else ((w%1024 : ℕ) : F) * z (target w) + tsum n (w >>> 20) z

def erase (v t : ℕ) := v ^^^ (read v t <<< (10*t))

def test : ℕ → ℕ → ℕ → Bool
  | 0,w,v => (w == 0) && (v == 0)
  | n+1,w,v =>
    if w = 0 then v == 0 else
    let t := (w / 1024 % 1024) % 400
    ((w%1024 + read v t) % 1009 == 0) && test n (w >>> 20) (erase v t)

def check (p : Bool) (j : ℕ) :=
  test 96 (pivot p j) (row (if p then Tables.rem1 else Tables.rem0) j)

def pairCheck (i : ℕ) := all 32 fun l =>
  number i l == row Tables.idx (if i ≤ l then 32*i+l else 32*l+i) % 528

private theorem row0 : between 0 2 pairCheck := segment (by decide +kernel)
private theorem row2 : between 2 4 pairCheck := segment (by decide +kernel)
private theorem row4 : between 4 6 pairCheck := segment (by decide +kernel)
private theorem row6 : between 6 8 pairCheck := segment (by decide +kernel)
private theorem row8 : between 8 10 pairCheck := segment (by decide +kernel)
private theorem row10 : between 10 12 pairCheck := segment (by decide +kernel)
private theorem row12 : between 12 14 pairCheck := segment (by decide +kernel)
private theorem row14 : between 14 16 pairCheck := segment (by decide +kernel)
private theorem row16 : between 16 18 pairCheck := segment (by decide +kernel)
private theorem row18 : between 18 20 pairCheck := segment (by decide +kernel)
private theorem row20 : between 20 22 pairCheck := segment (by decide +kernel)
private theorem row22 : between 22 24 pairCheck := segment (by decide +kernel)
private theorem row24 : between 24 26 pairCheck := segment (by decide +kernel)
private theorem row26 : between 26 28 pairCheck := segment (by decide +kernel)
private theorem row28 : between 28 30 pairCheck := segment (by decide +kernel)
private theorem row30 : between 30 32 pairCheck := segment (by decide +kernel)

theorem positions : all 32 pairCheck = true :=
  whole (join (join (join (join row0 row2) (join row4 row6))
    (join (join row8 row10) (join row12 row14)))
    (join (join (join row16 row18) (join row20 row22))
    (join (join row24 row26) (join row28 row30))))

theorem pivots0 : all 128 (check false) = true := by decide +kernel
theorem pivots1 : all 128 (check true) = true := by decide +kernel

#print axioms positions
#print axioms pivots0
#print axioms pivots1
end SP03.SymSparse
end
