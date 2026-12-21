module
public import SP03.MergeChart

/-! Path summation in the product of the forward and reverse pivot graphs. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


abbrev Cell := List (Level × ℕ)
abbrev Grid := List (List Cell)

def extendTo (i : Level) (c : Cell) : ℕ :=
  c.foldl (fun a u => a + u.2 * jump u.1 i) 0

def timesCross (v : ℕ) (Y r p : List ℤ) : ℕ :=
  p.foldl (fun a x => (a * interact Y r x)%md) v

def fromLeft (Y : List ℤ) (v : Vertex) (g : Grid) (s : Move) : Level × ℕ :=
  let u := s.edge
  let i := Level.mk false u.height
  let pred := ((g[s.prev]?).getD [])[v.idx]?.getD []
  let t := extendTo i pred
  let a := if s.first then
    (t + (if v.idx == 0 then 0 else v.terminal))*small u.height else t
  (i,timesCross ((a*u.weight)%md) Y v.labels u.pivot)

def fromRight (v : Vertex) (acc : List Cell) (k : List Vertex) (s : Move) : Level × ℕ :=
  let u := s.edge
  let i := Level.mk true u.height
  let t := extendTo i (acc[s.prev]?.getD [])
  let a := if v.idx == 0 then t + ((k[s.prev]?).map Vertex.terminal).getD 0 else t
  let b := if s.first then a*small u.height else a
  (i,(b*u.weight)%md)

def row (Y : List ℤ) (v : Vertex) (g : Grid) : List Vertex → List Cell
  | [] => []
  | w::k =>
    let acc := row Y v g k
    (v.incoming.map (fromLeft Y w g) ++ w.outgoing.map (fromRight v acc k)) :: acc

def advance (Y : List ℤ) (bs : List Vertex) (state : Grid × ℕ) (a : Vertex) : Grid × ℕ :=
  let r := row Y a state.1 bs
  let mass := (r.headD []).foldl (fun n e => n + e.2) 0
  let v := if a.idx == 0 then 0 else timesCross ((mass*a.terminal)%md) Y Y a.labels
  (r :: state.1, state.2 + v)

def pair (x y : Plane) : ℕ :=
  let v := ((chart x).foldl (advance y.w (chart y)) ([],0)).2
  (v * ordinary x.common * ordinary y.common * tensor x.w y.w)%md

def atPlane (r i : ℕ) := (planes r)[i]?.getD (plane [] 0)
def test (r i j : ℕ) := pair (atPlane r i) (atPlane r j)

end SP03.Merge
