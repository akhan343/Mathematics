module
public import SP03.MergeSide

/-! Reduction of the polynomial pivot graphs to their integer evaluations. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
namespace Form

structure Edge where
  prev : ℕ
  first : Bool
  edge : Arc

def Edge.erase (e : Edge) : Move := ⟨e.prev,e.first,e.edge.erase⟩

structure Node where
  labels : List ℤ
  idx : ℕ
  terminal : Form
  incoming : List Edge
  outgoing : List Edge

def Node.erase (v : Node) : Vertex :=
  ⟨v.labels,v.idx,v.terminal.n,v.incoming.map Edge.erase,v.outgoing.map Edge.erase⟩

def network (p : Plane) : List Node :=
  let vs := states p
  let all : List (ℕ × List (ℕ × Arc)) := vs.zipIdx.map fun z =>
    (z.2,(routes p z.1).map fun e => (vs.idxOf e.1,e.2))
  vs.zipIdx.map fun (s,i) =>
    let inward := all.flatMap fun (j,ts) => ts.filterMap fun (k,e) =>
      if k == i then some (Edge.mk (i-j-1) (j==0) e) else none
    let outward := (routes p s).map fun (u,e) => Edge.mk (vs.idxOf u-i-1) (i==0) e
    ⟨s.left,i,endAt p s,inward,outward⟩

theorem network_eq (p : Plane) :
    chart p=(network p).map Node.erase := by
  simp only [chart,network,routes_eq,List.map_map,Function.comp_def]
  apply List.map_congr_left
  rintro ⟨s,i⟩ _
  simp only [Node.erase,endAt_n,List.map_flatMap,List.map_filterMap,List.map_map,
    List.flatMap_map,List.filterMap_map,Function.comp_def,trimRoute,Edge.erase]
  congr 1
  apply congrArg (fun f => (states p).zipIdx.flatMap f)
  funext a
  apply congrArg (fun f => (routes p a.1).filterMap f)
  funext b
  split <;> rfl

abbrev Slice := List (Level × Form)
abbrev Matrix := List (List Slice)

def dropWeight (a : Level × Form) := (a.1,a.2.n)
def dropSlice (s : Slice) := s.map dropWeight
def dropRow (g : List Slice) := g.map dropSlice
def dropGrid (g : Matrix) := g.map dropRow
def dropTable (g : Matrix × Form) := (dropGrid g.1,g.2.n)

def extend (i : Level) (c : Slice) : Form :=
  c.foldl (fun a u => a + u.2 * gap u.1 i) 0

def multiply (v : Form) (Y S p : List ℤ) : Form :=
  p.foldl (fun a x => (a * interaction Y S x).trim) v

@[simp] theorem extend_n (i : Level) (c : Slice) :
    (extend i c).n=extendTo i (dropSlice c) := by
  unfold extend extendTo
  exact fold dropWeight rfl (fun _ _ => by simp [dropWeight,gap_n]) rfl

@[simp] theorem multiply_n (v : Form) (Y S p : List ℤ) :
    (multiply v Y S p).n = timesCross v.n Y S p := by
  unfold multiply timesCross
  exact simpleFold (fun _ _ => by simp) rfl

end Form
end

end SP03.Merge
