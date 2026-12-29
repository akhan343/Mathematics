module
public import TR31.OrbitNode
public import TR31.LayerCheck

/-! # Executable arithmetic of mixed exterior orbit trees

Runs keep equal subspaces compressed. Only the small determinant leaves expand
the groups. All mask checks use consecutive comparisons for strict ordering.
-/
@[expose] public section
namespace TR31.Node

def bits : ℕ → ℕ → Bool
  | 0, x => x == 0
  | a+1, x => x != 0 && bits a (x % 2^x.log2)

def bitCheck (a n x : ℕ) : Bool :=
  (x < 2^n) && if a ≤ n-a then bits a x else bits (n-a) (full n ^^^ x)

def increasing : List ℕ → Bool
  | x :: y :: xs => decide (x < y) && increasing (y::xs)
  | _ => true

def valid (u : Node) : Bool :=
  decide (0 < u.a ∧ u.a < u.n) &&
  u.extra.all fun (g,_) => increasing g && g.all (bitCheck u.a u.n)

def largest (u : Node) :=
  u.sizes.foldr (fun (d,k) z => if k = 0 then z else max d z) 0

def above (u : Node) (d : ℕ) :=
  (u.sizes.map (fun (m,k) => (if d ≤ m then m else 0)*k)).sum

def prefixCheck (u : Node) : Bool :=
  let M := Layered.fast u.n u.a
  let D := u.largest
  decide (u.weight ≤ M) && u.sizes.all fun (d,k) =>
    k == 0 || decide (u.above d ≤ d ∨ u.above d-d+(d-1)*D < M)

def without (u : Node) := {u with f := 0}

def numeric (u : Node) : List (List ℕ) :=
  let l := u.without.shapes
  let G := if u.a ≤ u.n-u.a then l
    else l.map fun g => (Binary.complement u.n g).reverse
  G.mergeSort fun g h => decide (g ≤ h)

structure Step where
  i : ℕ
  j : ℕ
  l : ℕ
  x : ℕ
  y : ℕ
  axes : List ℕ
  deriving DecidableEq, Repr

def eraseAxis (j x : ℕ) := (x % 2^j) ||| ((x >>> (j+1)) <<< j)

def part (j : ℕ) (b : Bool) (g : List ℕ) :=
  (g.filter fun x => x.testBit j == b).map (eraseAxis j)

def parts (b : Bool) (axes : List ℕ) (rs : Runs) :=
  axes.zipWith (fun j (g,k) => (part j b g,k)) rs

structure Layer where
  s : ℕ
  b : ℕ
  f : ℕ
  other : Runs
  deriving DecidableEq, Repr

def merge (g : List ℕ) (k : ℕ) : Runs → Runs
  | [] => [(g,k)]
  | (h,m)::rs =>
    if g = h then (g,k+m)::rs else
    if g ≤ h then (g,k)::(h,m)::rs else (h,m)::merge g k rs

def common (n : ℕ) (g : List ℕ) := g.foldr (· &&& ·) (full n)
def combined (g : List ℕ) := g.foldr (· ||| ·) 0

def classify (p n : ℕ) (g : List ℕ) (k : ℕ) (l : Layer) : Layer :=
  if g.isEmpty || k == 0 then l else
  if g.length = 1 then {l with f := l.f+k} else
  if g.length = n-p+1 ∧ bitCheck (p-1) n (common n g) then {l with s := l.s+k} else
  if g.length = p+1 ∧ bitCheck (p+1) n (combined g) then {l with b := l.b+k} else
  {l with other := merge g k l.other}

def canonical (p n : ℕ) (rs : Runs) : Layer :=
  rs.foldr (fun (g,k) l => classify p n g k l) ⟨0,0,0,[]⟩

def addRun (rs : Runs) (g : List ℕ) (k : ℕ) := if k=0 then rs else rs ++ [(g,k)]

def left (u : Node) (c : Step) : Node :=
  let l := canonical u.a (u.n-1) (parts false c.axes u.extra)
  ⟨u.a,u.n-1,u.t-c.i,u.s-c.j+c.i+l.s,u.b-c.l-2*c.y+l.b,c.l+c.x+l.f,
    addRun l.other (copair u.a (u.n-1)) c.y⟩

def right (u : Node) (c : Step) : Node :=
  let l := canonical (u.a-1) (u.n-1) (parts true c.axes u.extra)
  ⟨u.a-1,u.n-1,c.i,c.j-2*c.x+l.s,c.l+(u.t-c.i)+l.b,u.s-c.j+c.y+l.f,
    addRun l.other (pair (u.a-1) (u.n-1)) c.x⟩

def splitCheck (u : Node) (c : Step) : Bool :=
  decide (2 ≤ u.a ∧ u.a+2 ≤ u.n ∧ c.i ≤ u.t ∧ c.j ≤ u.s ∧ c.l ≤ u.b ∧
    2*c.x ≤ c.j ∧ 2*c.y ≤ u.b-c.l ∧ (c.x=0 ∨ 3 ≤ u.a) ∧ (c.y=0 ∨ u.a+3 ≤ u.n) ∧
    c.axes.length = u.extra.length ∧ u.weight ≤ Layered.fast u.n u.a ∧
    (u.left c).weight+(u.right c).weight+u.f = u.weight) &&
    c.axes.all fun j => decide (j < u.n)

end TR31.Node
