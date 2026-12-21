module
public import SP03.PackBase

/-! The same finite path computation on bounded numerator encodings. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def regular (L : List ℤ) : Code :=
  L.foldl (fun a w => (a*(t+invSmall w))) 1

def endAt (p : Plane) (s : State) : Code :=
  let k := (free s).length
  if live p s then
    (tpow (k+1)*regular ((s.left.erase p.a).map (· - p.z)))
  else tpow k

def interaction (Y S : List ℤ) (x : ℤ) : Code :=
  Y.foldl (fun a y => (a * (if S.contains y then pos (x+y) else neg (x+y)))) 1

def chern (L Y : List ℤ) : Code :=
  L.foldl (fun a x => (a * (Y.foldl (fun b y => (b*invSeries (x+y))) 1))) 1

structure Arc where
  pivot : List ℤ
  height : ℤ
  weight : Code

def routes (p : Plane) (s : State) : List (State × Arc) :=
  let l := free s
  let k := live p s
  let u := p.a + p.z
  let empty : List (State × Arc) := if k then [(⟨s.left,true⟩,⟨[],u,1⟩)] else []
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
    (⟨rem,s.full⟩,⟨pivot,h,regular (tang ++ more)⟩)

structure Edge where
  prev : ℕ
  first : Bool
  edge : Arc

structure Node where
  labels : List ℤ
  idx : ℕ
  terminal : Code
  incoming : List Edge
  outgoing : List Edge

def network (p : Plane) : List Node :=
  let vs := states p
  let all : List (ℕ × List (ℕ × Arc)) := vs.zipIdx.map fun z =>
    (z.2,(routes p z.1).map fun e => (vs.idxOf e.1,e.2))
  vs.zipIdx.map fun (s,i) =>
    let inward := all.flatMap fun (j,ts) => ts.filterMap fun (k,e) =>
      if k == i then some (Edge.mk (i-j-1) (j==0) e) else none
    let outward := (routes p s).map fun (u,e) => Edge.mk (vs.idxOf u-i-1) (i==0) e
    ⟨s.left,i,endAt p s,inward,outward⟩

abbrev Slice := List (Level × Code)
abbrev Matrix := List (List Slice)

def extend (i : Level) (c : Slice) : Code :=
  c.foldl (fun a u => a + u.2 * gap u.1 i) 0

def multiply (v : Code) (Y S p : List ℤ) : Code :=
  p.foldl (fun a x => (a * interaction Y S x)) v

def pushL (Y : List ℤ) (v : Node) (g : Matrix) (s : Edge) : Level × Code :=
  let u := s.edge
  let i := Level.mk false u.height
  let pred := ((g[s.prev]?).getD [])[v.idx]?.getD []
  let t := extend i pred
  let a := if s.first then
    (t + (if v.idx == 0 then 0 else v.terminal))*invSmall u.height else t
  (i,multiply (a*u.weight) Y v.labels u.pivot)

def pushR (v : Node) (acc : List Slice) (k : List Node) (s : Edge) : Level × Code :=
  let u := s.edge
  let i := Level.mk true u.height
  let t := extend i (acc[s.prev]?.getD [])
  let a := if v.idx == 0 then t + ((k[s.prev]?).map Node.terminal).getD 0 else t
  let b := if s.first then a*invSmall u.height else a
  (i,(b*u.weight))

def line (Y : List ℤ) (v : Node) (g : Matrix) : List Node → List Slice
  | [] => []
  | w::k =>
    let acc := line Y v g k
    (v.incoming.map (pushL Y w g) ++ w.outgoing.map (pushR v acc k)) :: acc

def sweep (Y : List ℤ) (bs : List Node) (state : Matrix × Code) (a : Node) : Matrix × Code :=
  let r := line Y a state.1 bs
  let mass := (r.headD []).foldl (fun n e => n + e.2) 0
  let v := if a.idx == 0 then 0 else multiply (mass*a.terminal) Y Y a.labels
  (r :: state.1, state.2 + v)

def grid (x y : Plane) : Code :=
  let v := ((network x).foldl (sweep y.w (network y)) ([],0)).2
  (v * regular x.common * regular y.common * chern x.w y.w)

def pieces (r i j : ℕ) : Code := grid (atPlane r i) (atPlane r j)
def sum (f : ℕ → Code) : ℕ → Code
  | 0 => 0
  | k+1 => sum f k + f k

def side (r i : ℕ) := 2 * sum (pieces r i) i + pieces r i i
def function (r : ℕ) := sum (side r) (planes r).length


end SP03.Merge.Pack
