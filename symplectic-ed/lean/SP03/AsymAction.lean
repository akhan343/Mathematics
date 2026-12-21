module
public import SP03.AsymLift

/-! A free orbit of sixteen solutions, detected by four entries. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Asym
open Matrix PrimeLift PrimeFiber Matching

open SP03.Triple.Dense
def flipped (t : Bool) (X : ComplexMat 3) := if t then Xᵀ else X
def signed (b : Bool) (X : ComplexMat 3) := if b then mirror X else X
def action (t b : Bool) (u : Mask) (X : ComplexMat 3) :=
  move u u (signed b (flipped t X))
variable {X Y : ComplexMat 3} {t s b c : Bool} {u v : Mask}

theorem fixed_datum (u : Mask) (d : D) : request off u u d = d := by
  funext i
  have e : perm off i = i := by
    rcases i with i|i <;> cases i using Fin.cases <;> simp [perm,off,bit]
  rw [request,e,mul_right_comm,coeff_sq,one_mul]

theorem action_good {d : D} (g : Good d X) (t b : Bool) (u : Mask) :
    Good d (action t b u X) := by
  have h : Good d (flipped t X) := by cases t; exact g; exact trans_good g
  have k : Good d (signed b (flipped t X)) := by cases b; exact h; exact mirror_good h
  have e := return_diag off u u d
  rw [fixed_datum] at e
  exact preserve (rot_rigid _ _) (rot_rigid _ _) e k

theorem turned (h : Shape X) (t : Bool) : Shape (flipped t X) := by
  cases t
  · exact h
  · exact ⟨fun i => ((h.1 i).symm),h.2.2.1,h.2.1,h.2.2.2.symm⟩

theorem signed_top (b : Bool) (X : ComplexMat 3) (j : Fin 2) :
    signed b X first (top j)=X first (top j) := by
  cases b <;> simp [signed,mirror,first,top,parity]
theorem signed_col (b : Bool) (X : ComplexMat 3) (j : Fin 2) :
    signed b X (top j) first=X (top j) first := by
  cases b <;> simp [signed,mirror,first,top,parity]
theorem signed_bot (b : Bool) (X : ComplexMat 3) :
    signed b X first (bot 0)=if b then -X first (bot 0) else X first (bot 0) := by
  cases b <;> simp [signed,mirror,first,bot,parity]

theorem center (t b : Bool) (u : Mask) (X : ComplexMat 3) :
    action t b u X first first = X first first := by
  rw [action,Dense.move,centre]
  cases t <;> cases b <;> simp [signed,flipped,mirror,first,parity]

theorem row_sq (t b : Bool) (u : Mask) (X : ComplexMat 3) :
    action t b u X first (top 0)^2 = flipped t X first (top 0)^2 := by
  rw [action,top_row,signed_top,mul_pow,pow_two (signAt _ _),sign_sq,mul_one]

theorem col_sq (t b : Bool) (u : Mask) (X : ComplexMat 3) :
    action t b u X (top 0) first ^ 2 = flipped t X (top 0) first ^ 2 := by
  rw [action,top_col,signed_col,mul_pow,pow_two (signAt _ _),sign_sq,one_mul]

def Marked (X : ComplexMat 3) :=
  Double X ∧ X first (top 0)^2 ≠ X (top 0) first ^ 2

theorem action_shape (h : Shape X) (t b : Bool) (u : Mask) :
    Broad (action t b u X) ∧ Marked (action t b u X) := by
  have k := turned h t
  have nz (j) : action t b u X first (top j) ≠ 0 := by
    rw [action,top_row,signed_top]
    exact mul_ne_zero (k.1 j).1 (sign_ne _ _)
  refine ⟨fun j => Or.inl (nz j),⟨nz 0,?_⟩,?_⟩
  · rw [action,bot_row,signed_bot]
    exact mul_ne_zero (by split; exact neg_ne_zero.mpr k.2.1; exact k.2.1) (sign_ne _ _)
  · rw [row_sq,col_sq]
    exact k.2.2.2

theorem recover (h : Shape X) (e : action t b u X = action s c v X) :
    t=s ∧ b=c ∧ u=v := by
  have a := row_sq t b u X
  rw [e,row_sq] at a
  have f : t=s := by
    cases t <;> cases s
    · rfl
    · exact (h.2.2.2 a.symm).elim
    · exact (h.2.2.2 a).elim
    · rfl
  subst s
  have k := turned h t
  have r : u=v := by
    apply sign_inj
    intro j
    have l := congrArg (fun M => M first (top j)) e
    simp only [action,top_row,signed_top] at l
    exact mul_left_cancel₀ (k.1 j).1 l
  subst v
  have l := congrArg (fun M => M first (bot 0)) e
  simp only [action,bot_row,signed_bot] at l
  have w := mul_right_cancel₀ (sign_ne u _) l
  refine ⟨rfl,?_,rfl⟩
  cases b <;> cases c <;> first | rfl | simp only [↓reduceIte,Bool.false_eq_true] at w
  · exact (k.2.1 (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp w))).elim
  · exact (k.2.1 (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp w.symm))).elim

end SP03.Triple.Asym
