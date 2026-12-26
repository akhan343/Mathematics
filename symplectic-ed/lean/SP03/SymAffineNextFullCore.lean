module
public import SP03.SymAffineNextDecode

/-! Simultaneous verification of quartic multiplication, including all
affine tails. A pair may contain the homogenizer, evaluated at one. Each
nonzero multiplier carries all 524 distinct right sides. -/
@[expose] public section
namespace SP03.SymAffine.Next.Full
open SymHidden SymmetricCut.Compressed
set_option maxHeartbeats 2000000

abbrev n := 524
abbrev p := 5370
abbrev h := 1854
abbrev N := p+h
abbrev w := 561
abbrev grid := w*w
abbrev slots := N*6
abbrev Keys := ℕ → ℕ
abbrev Cells := List (ℕ × ℕ)
abbrev Coeff := ℕ → Cells

def count4 (i : Fin 11) : ℕ :=
  if i.val < 5 then 0 else if i.val = 5 then 148 else if i.val = 6 then 118
  else if i.val = 7 then 85 else if i.val = 8 then 55 else 28

/-- The product indexed by (10,14) repeats the product indexed by (9,13). -/
def pos (i : Fin 11) (j : ℕ) : ℕ :=
  let d := if i.val = 5 then 0 else if i.val = 6 then 148 else if i.val = 7 then 266
    else if i.val = 8 then 351 else if i.val = 9 then 406 else 434
  if d+j = 448 then 419 else if d+j < 448 then d+j else d+j-1

def signed (pairs tags : Keys) (i : ℕ) :=
  let l := decode 2 (pairs i)
  (tags i == Third.key l) &&
    if i < 528 then
      let a := SymBoundary.pair SymBoundary.Tables.cols (Third.pairIdx i)
      l == [a.1,a.2]
    else if i < 560 then l == [Third.letterNum (i-528)]
    else l == []

def place (i : Var) : List Var → List Var
  | [] => [i]
  | j::xs => if i ≤ j then i::j::xs else j :: place i xs

def order : List Var → List Var
  | [] => []
  | i::xs => place i (order xs)

def inputTest (pivs : Keys) (s : ℕ) :=
  let i : Fin 11 := ⟨s/433%11, by omega⟩
  let j := s%433
  if j < count4 i then
    order (Marked.anchor i :: Third.kept j) == decode 4 (pivs (pos i j))
  else true

def outputTest (pivs : Keys) (a b : ℕ) :=
  (((Words.low.toList.drop (1569+a)).take (b-a)).zip (List.range (b-a))).all
    fun z => decode 5 z.1 == decode 4 (pivs (p+a+z.2))

def joint (tags : Keys) (s : ℕ) := tags (s/w) ^^^ tags (s%w) == 7
def split (rev : Keys) (i d : ℕ) := (rev i >>> (19*d)) % 524288
def raw (pairs : Keys) (m t : ℕ) := decode 2 (pairs m) ++ decode 2 (pairs t)

def direct (pivs pairs tags fwd rev : Keys) (s : ℕ) :=
  if joint tags s then
    let r := fwd s
    decide (r < slots) && (split rev (r/6) (r%6) == s) &&
      order (raw pairs (s/w) (s%w)) == decode 4 (pivs (r/6))
  else true

def backward (tags fwd rev : Keys) (r : ℕ) :=
  let s := split rev (r/6) (r%6)
  if s < grid then joint tags s && fwd s == r else true

def ctest (cs : Keys) (t : ℕ) :=
  all 64 fun r => SymHidden.read (cs t) r == digit (row SymBoundary.Tables.G r) t

def small (xs : Cells) :=
  decide (xs.length ≤ 32) &&
    xs.all fun z => decide (z.1<64) && valid 1023 z.2

def eval (v : ℕ) : Cells → ℕ
  | [] => 0
  | (r,x)::l => SymHidden.read v r * x + eval v l

def term (cs : Keys) (a : Coeff) (s : ℕ) :=
  if s < grid then eval (cs (s%w)) (a (s/w)) else 0

def aggregate (cs rev : Keys) (a : Coeff) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => aggregate cs rev a i d + term cs a (split rev i d)

def extra (out : Keys) (i : ℕ) := if i < p then 0 else out (i-p)

def productTest (cs rev out : Keys) (a : Coeff) (i : ℕ) :=
  let v := extra out i
  valid 1023 v &&
    residual (if i < n then i else count) (aggregate cs rev a i 6 + v)

end SP03.SymAffine.Next.Full
