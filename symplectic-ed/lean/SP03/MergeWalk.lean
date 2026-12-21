module
public import SP03.MergeGraph

/-! The rational recurrence commutes with reduction, including the first and last heights of each path. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
namespace Form

def pushL (Y : List ℤ) (v : Node) (g : Matrix) (s : Edge) : Level × Form :=
  let u := s.edge
  let i := Level.mk false u.height
  let pred := ((g[s.prev]?).getD [])[v.idx]?.getD []
  let t := extend i pred
  let a := if s.first then
    (t + (if v.idx == 0 then 0 else v.terminal))*invSmall u.height else t
  (i,multiply (a*u.weight).trim Y v.labels u.pivot)

def pushR (v : Node) (acc : List Slice) (k : List Node) (s : Edge) : Level × Form :=
  let u := s.edge
  let i := Level.mk true u.height
  let t := extend i (acc[s.prev]?.getD [])
  let a := if v.idx == 0 then t + ((k[s.prev]?).map Node.terminal).getD 0 else t
  let b := if s.first then a*invSmall u.height else a
  (i,(b*u.weight).trim)

theorem drop_get {α β : Type} (f : α → β) (v : Option α) (a : α) :
    (v.map f).getD (f a) = f (v.getD a) := by cases v <;> rfl

@[simp] theorem look {α β : Type} (f : α → β) (l : List (List α)) (i : ℕ) :
    ((l.map (List.map f))[i]?).getD [] = (l[i]?.getD []).map f := by
  rw [List.getElem?_map]; exact drop_get (List.map f) _ []

theorem row_get (l : List Slice) (i : ℕ) :
    ((dropRow l)[i]?).getD []=dropSlice (l[i]?.getD []) :=
  look dropWeight l i

theorem grid_get (g : Matrix) (i : ℕ) :
    ((dropGrid g)[i]?).getD []=dropRow (g[i]?.getD []) :=
  look dropSlice g i

@[simp] theorem pushL_eq (Y : List ℤ) (v : Node) (g : Matrix) (s : Edge) :
    dropWeight (pushL Y v g s) = fromLeft Y v.erase (dropGrid g) s.erase := by
  simp only [pushL,fromLeft,dropWeight,Node.erase,Edge.erase,Arc.erase,
    grid_get,row_get,multiply_n,trim_n,times_n,apply_ite Form.n,plus_n,n_small,zero_n,extend_n]
  rfl

@[simp] theorem pushR_eq (v : Node) (acc : List Slice) (k : List Node) (s : Edge) :
    dropWeight (pushR v acc k s) =
       fromRight v.erase (dropRow acc) (k.map Node.erase) s.erase := by
  simp only [pushR,fromRight,dropWeight,Node.erase,Edge.erase,Arc.erase,row_get,
    trim_n,times_n,apply_ite Form.n,n_small,plus_n,extend_n]
  rw [List.getElem?_map]
  cases k[s.prev]? <;> rfl

def line (Y : List ℤ) (v : Node) (g : Matrix) : List Node → List Slice
  | [] => []
  | w::k =>
    let acc := line Y v g k
    (v.incoming.map (pushL Y w g) ++ w.outgoing.map (pushR v acc k)) :: acc

theorem line_eq (Y : List ℤ) (v : Node) (g : Matrix) (bs : List Node) :
    dropRow (line Y v g bs) = row Y v.erase (dropGrid g) (bs.map Node.erase) := by
  induction bs with
  | nil => rfl
  | cons b k ih =>
    rw [line,List.map_cons,row,← ih]
    simp only [dropRow,List.map_cons,dropSlice,List.map_append,Node.erase,List.map_map,
      Function.comp_def,pushL_eq,pushR_eq]

end Form
end

end SP03.Merge
