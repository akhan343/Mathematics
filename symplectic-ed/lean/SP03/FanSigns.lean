module
public import SP03.FanAction

/-! Recover the turn and the relative sign at each neighbor of zero
from a pair of transposed entries. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

variable {r : ℕ} {b u v c w z : Mask r} {X Y : ComplexMat (r+1)}

abbrev top (j : Fin r) : Idx (r+1) := .inl j.succ
abbrev bot (j : Fin r) : Idx (r+1) := .inr j.succ

def image (b u v : Mask r) (X : ComplexMat (r+1)) := act (rotation b u) (rotation b v) X

theorem row (b u v : Mask r) (X : ComplexMat (r+1)) (i : Idx (r+1)) :
    image b u v X first (perm b i) = X first i * coeff b v (perm b i) := by
  rw [image,rotated,perm_inv]
  simp [coeff,first,perm,signAt,bit]

theorem column (b u v : Mask r) (X : ComplexMat (r+1)) (i : Idx (r+1)) :
    image b u v X (perm b i) first = coeff b u (perm b i) * X i first := by
  rw [image,rotated,perm_inv]
  simp [coeff,first,perm,signAt,bit]

theorem centre (b u v : Mask r) (X : ComplexMat (r+1)) :
    image b u v X first first = X first first := by
  simpa [first,perm,coeff,signAt,bit] using row b u v X first

theorem active (s : Plain X) (b u v : Mask r) (j : Fin r) :
    image b u v X first (perm b (top j)) ≠ 0 := by
  rw [row]
  exact mul_ne_zero (s j).1 (left_ne_zero_of_mul_eq_one (coeff_sq _ _ _))

theorem hit_all (s : Plain X) (b u v : Mask r) (j : Fin r) :
    hit (image b u v X) 0 j.succ := by
  have a := active s b u v j
  simp only [perm] at a
  split at a
  · exact Or.inr a
  · exact Or.inl a

theorem same_turn (s : Plain X) (t : Plain Y)
    (e : image b u v X = image c w z Y) : b=c := by
  funext j
  by_contra ne
  have a := active s b u v j
  have l : perm b (top j) = perm c (bot j) := by
    cases p : b j <;> cases q : c j <;> simp [perm,bit,p,q] at ne ⊢
  exact a (by rw [e,l,row,show Y first (bot j)=0 from (t j).2.1,zero_mul])

theorem ratio (s : Plain X) (b u v : Mask r) (j : Fin r) :
    image b u v X (perm b (top j)) first =
      signAt u j.succ * signAt v j.succ * image b u v X first (perm b (top j)) := by
  rw [column,row,show X (top j) first=X first (top j) from (s j).2.2.1]
  cases a : b j <;> cases f : u j <;> cases g : v j <;>
    simp [perm,top,coeff,signAt,bit,a,f,g]

def relative (u v : Mask r) (i : Fin (r+1)) := signAt u i * signAt v i

theorem same_ratio (s : Plain X) (t : Plain Y)
    (e : image b u v X = image b w z Y) : relative u v = relative w z := by
  funext i
  cases i using Fin.cases with
  | zero => simp [relative,signAt,bit]
  | succ j =>
    have a := ratio s b u v j
    rw [e,ratio t b w z] at a
    exact mul_right_cancel₀ (active t b w z j) a.symm

theorem relative_coeff (b u v : Mask r) (i : Fin (r+1)) :
    coeff b u (.inr i) * coeff b v (.inr i) = relative u v i := by
  rw [coeff,coeff,mul_mul_mul_comm,sign_sq,mul_one,relative]

theorem same_request (b : Mask r) (d : Data r) (e : relative u v = relative w z) :
    request b u v d=request b w z d := by
  funext i
  have o (k : Idx (r+1)) : coeff b u k * coeff b v k=coeff b w k * coeff b z k := by
    cases k with
    | inl i => exact congrFun e i
    | inr i => rw [relative_coeff,relative_coeff,e]
  unfold request
  rw [mul_right_comm,o,mul_right_comm]

theorem tag_inj (b : Mask r) (j : Fin r)
    (h : coeff b v (perm b (top j)) = coeff b z (perm b (top j))) : v j=z j := by
  cases a : b j <;> cases f : v j <;> cases g : z j <;>
    first | rfl | norm_num [top,perm,coeff,signAt,bit,a,f,g] at h

theorem sign_inj {u w : Mask r} (h : ∀ j : Fin r, signAt u j.succ=signAt w j.succ) : u=w := by
  funext j
  specialize h j
  cases a : u j <;> cases f : w j <;> first | rfl | norm_num [signAt,bit,a,f] at h

theorem same_signs (s : Plain X) (e : image b u v X=image b w z X) : u=w ∧ v=z := by
  have r : v=z := by
    funext j
    apply tag_inj b
    apply mul_left_cancel₀ (show X first (top j) ≠ 0 from (s j).1)
    rw [← row b u,← row b w,e]
  subst z
  refine ⟨sign_inj fun j => ?_,rfl⟩
  exact mul_right_cancel₀ (sign_ne v j.succ) (congrFun (same_ratio s s e) j.succ)

end SP03.Fan
