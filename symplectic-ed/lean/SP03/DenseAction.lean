module
public import SP03.DensePair

/-! Independent left and right signs. Compare transposed entries in
the first row to recover the input and the symmetry type. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Dense
open Matrix PrimeLift PrimeFiber Matching

def off : Mask := fun _ => false
abbrev move (u v : Mask) (X : ComplexMat 3) := image off u v X
variable {u v w z : Mask} {s t : Bool} {X Y : ComplexMat 3}
theorem top_row (u v : Mask) (X : ComplexMat 3) (j : Fin 2) :
    move u v X first (top j) = X first (top j) * signAt v j.succ := row off u v X (top j)
theorem bot_row (u v : Mask) (X : ComplexMat 3) :
    move u v X first (bot 0) = X first (bot 0) * signAt v 1 := by
  have a : move u v X first (bot 0) = X first (bot 0) * (signAt v 1 * 1) :=
    row off u v X (bot 0)
  rwa [mul_one] at a
theorem top_col (u v : Mask) (X : ComplexMat 3) (j : Fin 2) :
    move u v X (top j) first = signAt u j.succ * X (top j) first := column off u v X (top j)
theorem bot_col (u v : Mask) (X : ComplexMat 3) :
    move u v X (bot 0) first = signAt u 1 * X (bot 0) first := by
  have a : move u v X (bot 0) first = (signAt u 1 * 1) * X (bot 0) first :=
    column off u v X (bot 0)
  rwa [mul_one] at a

theorem topnz (u v : Mask) (h : Pattern t X) (j : Fin 2) : move u v X first (top j)≠0 := by
  rw [top_row]
  exact mul_ne_zero (h.1 j).1 (sign_ne v _)
theorem botnz (u v : Mask) (h : Pattern t X) : move u v X first (bot 0)≠0 := by
  rw [bot_row]
  exact mul_ne_zero h.2.1 (sign_ne v _)
theorem top_ratio (u v : Mask) (h : Pattern t X) (j : Fin 2) :
    move u v X (top j) first = relative u v j.succ * move u v X first (top j) := by
  rw [top_col,top_row,relative,(h.1 j).2,mul_mul_mul_comm,sign_sq,mul_one]
theorem bot_ratio (u v : Mask) (h : Pattern t X) :
    move u v X (bot 0) first =
      relative u v 1 * (if t then -move u v X first (bot 0) else move u v X first (bot 0)) := by
  rw [bot_col,bot_row,relative,h.2.2]
  cases t <;> simp only [Bool.false_eq_true,↓reduceIte,mul_neg,
    mul_mul_mul_comm,sign_sq,mul_one]

theorem same (h : Pattern t X) (g : Pattern s Y)
    (e : move u v X=move w z Y) : relative u v = relative w z ∧ t=s := by
  have a : relative u v = relative w z := by
    funext i
    cases i using Fin.cases with
    | zero => simp [relative,signAt,bit]
    | succ j =>
      have r := top_ratio u v h j
      rw [e,top_ratio w z g] at r
      exact mul_right_cancel₀ (topnz w z g j) r.symm
  refine ⟨a,?_⟩
  have b := bot_ratio u v h
  rw [e,bot_ratio w z g,a] at b
  have l := mul_left_cancel₀ (show relative w z 1 ≠ 0 from mul_ne_zero (sign_ne _ _) (sign_ne _ _)) b
  have n := botnz w z g
  cases s <;> cases t <;> first | rfl | simp only [↓reduceIte,Bool.false_eq_true] at l
  · exact (n (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp l))).elim
  · exact (n (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp l.symm))).elim

variable {d : D} {Z : Bool → ComplexMat 3} {i j : Bool}
theorem unique (a : Pair t d Z) (e : move u v (Z i)=move w z (Z j)) :
    u=w ∧ v=z ∧ i=j := by
  have r := (same (a.2.2 i).2 (a.2.2 j).2 e).1
  have l : v=z := by
    apply sign_inj
    intro k
    have f := congrArg (fun A : ComplexMat 3 => A first (top k)) e
    simp only [top_row,a.2.1 i k,a.2.1 j k] at f
    exact mul_left_cancel₀ ((a.2.2 false).2.1 k).1 f
  subst z
  have q := congrArg (fun A : ComplexMat 3 => A first (bot 0)) e
  simp only [bot_row] at q
  exact ⟨sign_inj fun k => mul_right_cancel₀ (sign_ne v k.succ) (congrFun r _),rfl,
    a.1 (mul_right_cancel₀ (sign_ne v _) q)⟩
end SP03.Triple.Dense
