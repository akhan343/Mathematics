module
public import Mathlib.Data.Nat.ModEq

/-! Integer operations for the merged localization sum in rank four. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


def radix : ℕ := 4294967297
def md : ℕ := radix^26

/-- In Euclidean division by a positive integer at most 256 every nonzero
remainder is also invertible modulo md. -/
def unitInv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => if w == 1 then 1 else
    md - ((md / w) * unitInv k (md % w)) % md

def cached : ℕ → ℕ
  | 0 => 0
  | n+1 => unitInv 20 (n+1)

def small (w : ℤ) : ℕ :=
  let a := cached w.natAbs
  if w < 0 then md - a else a

def signed (w : ℤ) : ℕ :=
  if w < 0 then md - (w.natAbs * radix) % md else radix * w.natAbs % md

/-- 1 / (1 + t h) at t = radix, modulo t^26. -/
def seriesValue (h : ℤ) : ℕ :=
  let a := md - signed h
  let b := (a*a)%md
  let c := (b*b)%md
  let d := (c*c)%md
  let e := (d*d)%md
  ((1+a)*(1+b)*(1+c)*(1+d)*(1+e))%md

def series : ℤ → ℕ
  | .ofNat 0 => 1
  | .ofNat (i+1) => seriesValue (.ofNat (i+1))
  | .negSucc 0 => seriesValue (-1)
  | .negSucc (i+1) => seriesValue (.negSucc (i+1))

def valid (n : ℕ) : Bool :=
  let z : ℤ := n
  ((n == 0) || ((small z * n) % md == 1 && (small (-z) * (md-n)) % md == 1)) &&
    (series z * (1+signed z))%md == 1 &&
    (series (-z) * (1+signed (-z)))%md == 1

theorem unit_tests : (List.range 257).all valid = true := by decide +kernel

theorem units {n : ℕ} (hn : n ≤ 256) : valid n=true :=
  List.all_eq_true.mp unit_tests _ (List.mem_range.mpr (Nat.lt_succ_of_le hn))

def ordinary (L : List ℤ) : ℕ :=
  L.foldl (fun r w => (r*(radix + small w))%md) 1

/-- x marks a left height th or a right height -1-th. -/
structure Level where
  right : Bool
  h : ℤ

def jump (i j : Level) : ℕ :=
  if i.right == j.right then
    if i.right then small (i.h - j.h) else small (j.h - i.h)
  else
    let a := (radix * series (i.h+j.h))%md
    if i.right then a else md - a

def interact (Y R : List ℤ) (x : ℤ) :=
  Y.foldl (fun v y =>
    let a := signed (x+y)
    (v * (if R.contains y then a else md-1-a))%md) 1

def tensor (X Y : List ℤ) :=
  X.foldl (fun r x => (r * (Y.foldl (fun s y => (s * series (x+y))%md) 1))%md) 1

end SP03.Merge
