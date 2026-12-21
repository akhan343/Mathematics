module
public import SP03.MergeBase

/-! The finite pivot graphs for the two outstanding ranks. A state records the remaining indices and the optional free symmetric block. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


structure Plane where
  w : List ℤ
  z : ℤ
  /-- The sign of the unused index follows the smaller side. -/
  a : ℤ
  common : List ℤ

def plane (w : List ℤ) (unused : ℤ) : Plane :=
  let neg := w.filter (· < 0)
  let pos := w.filter (0 < ·)
  let mixed := neg.flatMap fun i => pos.map fun j => i+j
  if unused == 0 then ⟨w,0,0,mixed⟩
  else if mixed.isEmpty then
    ⟨w,0,0,w.flatMap fun x => [x-unused,x+unused]⟩
  else
    let z := if neg.length == 1 then -unused else unused
    let a := (if neg.length == 1 then neg else pos).headD 0
    ⟨w,z,a,(a-z) :: mixed ++ ((w.erase a).map (· + z))⟩

def signs : List ℤ → List (List ℤ)
  | [] => [[]]
  | a::w => let s := signs w; s.map (a :: ·) ++ s.map ((-a) :: ·)

def axes : List ℤ := [1,4,16,64]
def planes (r : ℕ) :=
  if r == 4 then (signs axes).map fun w => plane w 0
  else axes.reverse.flatMap fun z => (signs (axes.erase z)).map fun w => plane w z

structure State where
  left : List ℤ
  full : Bool
  deriving BEq

def sub : List ℤ → List (List ℤ)
  | [] => [[]]
  | i::is => let s := sub is; s.map (i :: ·) ++ s

def states (p : Plane) : List State :=
  (sub p.w).flatMap fun v =>
    if p.z == 0 then [⟨v,false⟩] else [⟨v,false⟩,⟨v,true⟩]

def live (p : Plane) (s : State) :=
  p.z != 0 && !s.full && s.left.contains p.a && s.left.length > 1

def upper : List ℤ → List (ℤ × ℤ)
  | [] => []
  | i::is => (i::is).map (i,·) ++ upper is

def free (s : State) :=
  (upper s.left).filter fun e => s.full || e.1 * e.2 > 0

def stop (p : Plane) (s : State) : ℕ :=
  let n := (free s).length
  if live p s then
    (radix^(n+1) * ordinary ((s.left.erase p.a).map (· - p.z)))%md
  else radix^n

structure Step where
  pivot : List ℤ
  height : ℤ
  weight : ℕ

def exits (p : Plane) (s : State) : List (State × Step) :=
  let l := free s
  let k := live p s
  let u := p.a + p.z
  let empty : List (State × Step) := if k then [(⟨s.left,true⟩,⟨[],u,1⟩)] else []
  empty ++ l.map fun (i,j) =>
    let h := i+j
    let pivot := if i == j then [i] else [i,j]
    let rem := s.left.filter fun x => !pivot.contains x
    let tang := ((l.erase (i,j)).filter fun (x,y) =>
      pivot.contains x || pivot.contains y).map fun (x,y) => x+y-h
    let more :=
      if k then
        let endU := if pivot.contains p.a || rem.length == 1 then [u-h] else []
        endU ++ ((s.left.erase p.a).filter fun y =>
          pivot.contains y || pivot.contains p.a).map (· - p.z)
      else []
    (⟨rem,s.full⟩,⟨pivot,h,ordinary (tang ++ more)⟩)

structure Move where
  /-- Distance to the source in the already computed part of the table, minus one. -/
  prev : ℕ
  first : Bool
  edge : Step

structure Vertex where
  labels : List ℤ
  idx : ℕ
  terminal : ℕ
  incoming : List Move
  outgoing : List Move

def chart (p : Plane) : List Vertex :=
  let vs := states p
  let all : List (ℕ × List (ℕ × Step)) := vs.zipIdx.map fun z => (z.2,(exits p z.1).map fun e => (vs.idxOf e.1,e.2))
  vs.zipIdx.map fun (s,i) =>
    let inward := all.flatMap fun (j,ts) => ts.filterMap fun (k,e) =>
      if k == i then some (Move.mk (i-j-1) (j==0) e) else none
    let outward := (exits p s).map fun (u,e) => Move.mk (vs.idxOf u-i-1) (i==0) e
    ⟨s.left,i,stop p s,inward,outward⟩

def ordered (p : Plane) : Bool :=
  let vs := states p
  vs.zipIdx.all fun (s,i) => (exits p s).all fun (u,_) =>
    let j := vs.idxOf u
    i < j && j < vs.length

theorem topological : (planes 3 ++ planes 4).all ordered = true := by decide +kernel

end SP03.Merge
