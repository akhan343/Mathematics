module
public import SP03.CaseFlowInsert

/-! Contract all walls joining the eliminated vertex to a chosen neighbor. -/
@[expose] public section
namespace SP03.CaseFlow
noncomputable section
variable {K α : Type*} [Field K] [DecidableEq α]
set_option maxHeartbeats 1500000

variable (z : α → K) (f : α → α → K)

theorem row_out {a y : α} (x : α) {l : List α} (h : a ≠ y) (k : y ∉ l) :
    row (join x y f) a l = row f a l := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro b m
  have j : b ≠ y := by rintro rfl; exact k m
  simp [join,h,j]

theorem score_out {y : α} (x : α) {l : List α} (k : y ∉ l) :
    score z (join x y f) l = score z f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons,not_or] at k
    rw [score,score,row_out f x (Ne.symm k.1) k.2,ih k.2]

theorem score_first (x y : α) {l : List α} (k : y ∉ l) :
    score z (join x y f) (y::l) = row f x l * score z f (y::l) := by
  have h : row (join x y f) y l = row f y l * row f x l := by
    induction l with
    | nil => simp [row]
    | cons b l ih =>
      rw [List.mem_cons,not_or] at k
      rw [row_cons,row_cons,row_cons,ih k.2]
      simp only [join,ite_true,ite_eq_right (Ne.symm k.1),mul_one]
      ring
  rw [score,score,h,score_out z f x k]
  ring

theorem score_later {a y : α} (x : α) {l : List α} (h : a ∉ l) (d : l.Nodup) (k : y ∈ l) :
    score z (join x y f) (a::l) =
      (gap z a l * (f a x * row f a l)) * score z (join x y f) l := by
  have j : a ≠ y := by rintro rfl; exact h k
  have p : row (join x y f) a l = f a x * row f a l := by
    clear h
    induction l with
    | nil => simp at k
    | cons b l ih =>
      rw [List.nodup_cons] at d
      rw [row_cons,row_cons]
      rcases List.mem_cons.mp k with rfl|m
      · rw [row_out f x j d.1]
        simp [join,j,mul_left_comm,mul_assoc]
      · have n : b ≠ y := by rintro rfl; exact d.1 m
        rw [ih d.2 m]
        simp [join,j,n,mul_left_comm]
  rw [score,p]

def residue (x y : α) := (f x y - f y x) / (z y - z x)

theorem eliminate (x : α) (l : List α) (n : l ≠ []) (d : (x::l).Nodup)
    (e : Function.Injective z) :
    addUp z f x l =
    (l.map fun y => residue z f x y * score z (join x y f) l).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.nodup_cons,List.nodup_cons] at d
    rw [List.map_cons,List.sum_cons,score_first z f x a d.2.1]
    cases l with
    | nil =>
      simp [addUp,insertions,score,gap,row,residue,div_eq_mul_inv]
      rw [show z x-z a = -(z a-z x) by ring,inv_neg]
      ring
    | cons b l =>
      have j : x ≠ a := by rintro rfl; simp at d
      have k : b ≠ a := by rintro rfl; simp at d
      have m : b ≠ x := by rintro rfl; simp at d
      rw [addUp_step z f (e.ne j) (e.ne k) (e.ne m)]
      have h : (x::b::l).Nodup := List.nodup_cons.mpr
        ⟨fun u => d.1 (List.mem_cons_of_mem a u),d.2.2⟩
      rw [ih (by simp) h,← List.sum_map_mul_left]
      congr 1
      · simp only [residue,mul_assoc]
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      rw [score_later z f x d.2.1 d.2.2 hy]
      ring

end
end SP03.CaseFlow
