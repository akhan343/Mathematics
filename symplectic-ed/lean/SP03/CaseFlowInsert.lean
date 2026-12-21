module
public import SP03.CaseFlowWalls
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.LinearCombination

/-! One-vertex elimination on an ordered chain of levels. -/
@[expose] public section
namespace SP03.CaseFlow
noncomputable section
variable {K α : Type*} [Field K]
set_option maxHeartbeats 1800000

def insertions (x : α) : List α → List (List α)
  | [] => [[x]]
  | y::l => (x::y::l) :: (insertions x l).map (y :: ·)

theorem insertions_perm {x : α} {l w : List α} (h : w ∈ insertions x l) :
    w.Perm (x::l) := by
  induction l generalizing w with
  | nil => simp [insertions] at h; rw [h]
  | cons y l ih =>
    rw [insertions,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨v,hv,rfl⟩
    · exact .refl _
    exact ((ih hv).cons y).trans (.swap x y l)

variable (z : α → K) (f : α → α → K)

def gap (x : α) : List α → K
  | [] => 1
  | y::_ => (z y - z x)⁻¹

def row (x : α) (l : List α) := (l.map (f x)).prod

def score : List α → K
  | [] => 1
  | a::l => gap z a l * row f a l * score l

def addUp (x : α) (l : List α) := ((insertions x l).map (score z f)).sum

theorem row_cons (x a : α) (l : List α) : row f x (a::l) = f x a * row f x l := by
  simp [row]

theorem row_perm {l w : List α} (x : α) (h : w.Perm l) :
    row f x w = row f x l := (h.map _).prod_eq

theorem gap_step {x a b : α} (h : z x ≠ z a) (i : z b ≠ z a) (j : z b ≠ z x)
    (l : List α) :
    (gap z a (x::b::l) - gap z a (b::l)) * gap z x (b::l) =
    -gap z x (a::b::l) * gap z a (b::l) := by
  simp only [gap]
  have h' := sub_ne_zero.mpr h
  have i' := sub_ne_zero.mpr i
  have j' := sub_ne_zero.mpr j
  rw [show z a - z x = -(z x-z a) by ring]
  field_simp
  ring

theorem addUp_step {x a b : α} (h : z x ≠ z a) (i : z b ≠ z a) (j : z b ≠ z x)
    (l : List α) :
    addUp z f x (a::b::l) =
    ((f x a - f a x) / (z a-z x)) * row f x (b::l) * score z f (a::b::l) +
      (gap z a (b::l) * (f a x * row f a (b::l))) * addUp z f x (b::l) := by
  let m := (insertions x l).map (b :: ·)
  have part : ((m.map (a :: ·)).map (score z f)).sum =
      (gap z a (b::l) * (f a x * row f a (b::l))) * (m.map (score z f)).sum := by
    rw [← List.sum_map_mul_left,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    have e := insertions_perm hu
    have p : (b::u).Perm (x::b::l) := (e.cons b).trans (.swap x b l)
    rw [Function.comp_apply,score,row_perm f a p,row_cons f a x]
    rfl
  have eq := gap_step z h i j l
  unfold addUp
  rw [insertions,insertions]
  simp only [List.map_cons,List.sum_cons]
  rw [part]
  simp only [score.eq_2 z f x,score.eq_2 z f a,row_cons f x a,row_cons f a x,div_eq_mul_inv]
  simp only [gap] at eq ⊢
  linear_combination f a x * row f a (b::l) * row f x (b::l) * score z f (b::l) * eq

end
end SP03.CaseFlow
