module
public import SP03.MergeWalk

/-! The full symbolic numerator and denominator mapping to each modular calculation. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
namespace Form

def sweep (Y : List ℤ) (bs : List Node) (state : Matrix × Form) (a : Node) : Matrix × Form :=
  let r := line Y a state.1 bs
  let mass := (r.headD []).foldl (fun n e => n + e.2) 0
  let v := if a.idx == 0 then 0 else multiply (mass*a.terminal).trim Y Y a.labels
  (r :: state.1, state.2 + v)

theorem mass_n (r : List Slice) :
    ((r.headD []).foldl (fun (n : Form) e => n + e.2) 0).n =
      ((dropRow r).headD []).foldl (fun n e => n + e.2) 0 := by
  apply fold dropWeight _ (fun _ _ => rfl) rfl
  exact List.headD_map (f:=dropSlice) (a:=[]) (l:=r)

theorem sweep_eq (Y : List ℤ) (bs : List Node) (st : Matrix × Form) (a : Node) :
    dropTable (sweep Y bs st a) = advance Y (bs.map Node.erase) (dropTable st) a.erase := by
  simp only [sweep,advance,dropTable,← line_eq,plus_n,apply_ite Form.n,zero_n,
    multiply_n,trim_n,times_n,mass_n]
  rfl

def grid (x y : Plane) : Form :=
  let v := ((network x).foldl (sweep y.w (network y)) ([],0)).2
  (v * regular x.common * regular y.common * chern x.w y.w).trim

theorem grid_n (x y : Plane) : (grid x y).n=pair x y := by
  have h (l : List Node) (s : Matrix × Form) :
      dropTable (l.foldl (sweep y.w (network y)) s) =
      (l.map Node.erase).foldl (advance y.w (chart y)) (dropTable s) := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons,ih,List.map_cons,List.foldl_cons,sweep_eq,network_eq]
  have e := congrArg Prod.snd (h (network x) ([],0))
  simp only [dropTable] at e
  unfold grid pair
  simp only [trim_n,times_n,regular_n,chern_n,e]
  rw [network_eq x]
  rfl

def pieces (r i j : ℕ) : Form := grid (atPlane r i) (atPlane r j)
def sum (f : ℕ → Form) : ℕ → Form
  | 0 => 0
  | k+1 => sum f k + f k

theorem sum_n (f : ℕ → Form) (g : ℕ → ℕ) (h : ∀ i, (f i).n=g i) (k : ℕ) :
    (sum f k).n = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum,sumTo,plus_n,ih,h]

def side (r i : ℕ) := 2 * sum (pieces r i) i + pieces r i i
def function (r : ℕ) := sum (side r) (planes r).length

theorem function_n (r : ℕ) : (function r).n=total r := by
  apply sum_n
  intro i
  have p (j : ℕ) : (pieces r i j).n=test r i j := grid_n _ _
  unfold side column
  rw [plus_n,times_n,sum_n _ _ p,p]
  rfl

theorem polynomial (r : ℕ) :
    IsUnit (ev (function r).b) ∧
      ev (function r).a = (total r : R) * ev (function r).b := by
  exact ⟨(function r).unit,(function r).realizes.trans (by rw [function_n])⟩

end Form
end

end SP03.Merge
