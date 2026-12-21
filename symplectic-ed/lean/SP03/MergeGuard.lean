module
public import SP03.MergeSide

/-! Bounds for all chart characters and consecutive edges. These justify the total inverses in the symbolic evaluation. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


def ordinaryOK (w : ℤ) := decide (w.natAbs ≤ 256 ∧ w ≠ 0)

structure Description where
  dest : State
  pivot : List ℤ
  height : ℤ
  ordinary : List ℤ

def directions (p : Plane) (s : State) : List Description :=
  let l := free s
  let k := live p s
  let u := p.a + p.z
  let empty : List Description := if k then [⟨⟨s.left,true⟩,[],u,[]⟩] else []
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
    ⟨⟨rem,s.full⟩,pivot,h,tang ++ more⟩

noncomputable def Description.arc (e : Description) : State × Form.Arc :=
  (e.dest,⟨e.pivot,e.height,Form.regular e.ordinary⟩)

theorem directions_spec (p : Plane) (s : State) :
    Form.routes p s = (directions p s).map Description.arc := by
  simp only [directions,Form.routes,List.map_append,List.map_map]
  split <;> simp [Function.comp_def,Description.arc,Form.regular]

def ending (p : Plane) (s : State) : List ℤ :=
  if live p s then (s.left.erase p.a).map (· - p.z) else []

def freeCount (p : Plane) (s : State) : ℕ :=
  (free s).length + if live p s then 1 else 0

def slack (p : Plane) (s : State) := freeCount p s + (ending p s).length

def edgeOK (p : Plane) (s : State) (e : Description) :=
  (e.height.natAbs ≤ 128 : Bool) && e.height != 0 && e.ordinary.all ordinaryOK &&
  (slack p s == slack p e.dest + 1 + e.ordinary.length) &&
  ((directions p e.dest).all fun f => ordinaryOK (f.height - e.height))

def soundChart (p : Plane) :=
  p.common.all ordinaryOK && (p.w.all fun x => decide (x.natAbs ≤ 64)) &&
  (p.common.length + slack p ⟨p.w,false⟩ == p.w.length*(8-p.w.length)-p.w.length*(p.w.length-1)/2) &&
  (states p).all fun s => (ending p s).all ordinaryOK && (directions p s).all (edgeOK p s)

theorem charts_checked : (planes 3 ++ planes 4).all soundChart = true := by decide +kernel

theorem charts_ok {p : Plane} (hp : p ∈ planes 3 ++ planes 4) : soundChart p = true :=
  List.all_eq_true.mp charts_checked _ hp

theorem tensor_checked : (List.range 129).all (fun n =>
    decide (signed (n:ℤ)+1 ≤ md ∧ signed (-(n:ℤ))+1 ≤ md)) = true := by decide +kernel

theorem tensor_ok {x y : ℤ} (hx : x.natAbs ≤ 64) (hy : y.natAbs ≤ 64) :
    (Form.neg (x+y)).a = -(1+Polynomial.X*Polynomial.C (x+y)) ∧
    (Form.invSeries (x+y)).b = 1+Polynomial.X*Polynomial.C (x+y) := by
  have u : (x+y).natAbs ≤ 128 := by omega
  have e := of_decide_eq_true (List.all_eq_true.mp tensor_checked _ (List.mem_range.mpr
      (Nat.lt_succ_of_le u)))
  have a : signed (x+y) + 1 ≤ md := by
    rw [Int.natCast_natAbs] at e
    rcases le_total 0 (x+y) with h|h
    · rw [abs_of_nonneg h] at e; exact e.1
    · rw [abs_of_nonpos h,neg_neg] at e; exact e.2
  rw [Form.neg,dite_eq_left a]
  exact ⟨rfl,(Form.series_ok (w:=x+y) (by omega)).2⟩

end SP03.Merge
