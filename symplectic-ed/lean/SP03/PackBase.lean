module
public import SP03.MergeSum

/-! Exact coefficient recovery by a second evaluation with explicit bounds. The three fields are a denominator, a norm bound, and a packed numerator. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000


def base : ℕ := 2^640
def modulus : ℕ := 2^16640
def cut (n : ℕ) := n &&& (modulus - 1)
def opposite (n : ℕ) := modulus - cut n

structure Code where
  d : ℕ
  b : ℕ
  v : ℕ
  deriving DecidableEq

def scalar (n : ℕ) : Code := ⟨1,n,n⟩
instance (n : ℕ) : OfNat Code n := ⟨scalar n⟩

def add (p q : Code) : Code :=
  let g := Nat.gcd p.d q.d
  let l := q.d / g
  let r := p.d / g
  ⟨p.d*l,p.b+q.b,cut (l*p.v+r*q.v)⟩

def mul (p q : Code) : Code :=
  ⟨p.d*q.d,p.b*q.b,cut (p.v*q.v)⟩

instance : Add Code := ⟨add⟩
instance : Mul Code := ⟨mul⟩

def minus (p : Code) : Code := ⟨p.d,p.b,opposite p.v⟩

def t : Code := ⟨1,1,base⟩
def tpow (k : ℕ) : Code := ⟨1,1,base^k⟩
def invSmall (w : ℤ) : Code :=
  if w.natAbs ≤ 256 ∧ w ≠ 0 then
    ⟨w.natAbs,1,if w<0 then modulus-1 else 1⟩
  else scalar (small w)

def lin (w : ℤ) : ℕ := if w < 0 then opposite (base*w.natAbs) else base*w.natAbs
def pos (w : ℤ) : Code := ⟨1,if w.natAbs ≤ 512 then 1 else w.natAbs,lin w⟩
def neg (w : ℤ) : Code :=
  if signed w + 1 ≤ md then minus (1+pos w) else scalar (md-1-signed w)

def geom (w : ℤ) : ℕ :=
  let a := opposite (lin w)
  let b := cut (a*a)
  let c := cut (b*b)
  let d := cut (c*c)
  let e := cut (d*d)
  cut (cut (cut (cut ((1+a)*(1+b))*(1+c))*(1+d))*(1+e))

def invSeries (w : ℤ) : Code :=
  if w.natAbs ≤ 256 then ⟨1,2,geom w⟩ else scalar (series w)

def gap (i j : Level) : Code :=
  if i.right == j.right then
    if i.right then invSmall (i.h-j.h) else invSmall (j.h-i.h)
  else
    let a := t * invSeries (i.h+j.h)
    if i.right then a else minus a

end SP03.Merge.Pack
