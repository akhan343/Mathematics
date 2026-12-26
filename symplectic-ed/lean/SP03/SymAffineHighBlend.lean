module
public import SP03.SymAffineHighBlock

/-! Linear combinations of known relations and insertions of empty slot
intervals. The checks use the original rows, so no invertibility argument
is required for a reduction. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F row)
set_option maxHeartbeats 1200000
variable {k m n w q : ℕ} {b : Array ℕ}
variable {A : Type} [CommRing A] [Algebra F A]

def blend (n w : ℕ) (b : Array ℕ) := norm n (contract w b.toList)
def widen (m n q w : ℕ) := glue m (part 0 m w) (glue q 0 (part m n w))

theorem blend_ok (h : rightOK k n b = true) (hs : k ≤ 16000) (w : ℕ) :
    Good n (blend n w b) ∧
      ∀ i<n, (lane (blend n w b) i : F) = dot k w b.toList i := by
  rw [rightOK,Bool.and_eq_true,beq_iff_eq] at h
  have len : b.toList.length = k := by rw [Array.length_toList,h.1]
  rw [blend,contract_ok len h.2]
  exact normalize (dot_bound len h.2 hs w)

def sum10 (k w : ℕ) (y : ℕ → A) :=
  ∑ j : Fin k, (SymHidden.read w j.val : F) • y j.val

theorem eval_blend (h : rightOK k n b = true) (hs : k ≤ 16000) (w : ℕ) (y : ℕ → A) :
    eval n (blend n w b) y = sum10 k w (fun j => eval n (row b j) y) := by
  simp only [eval,sum10,Finset.smul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [(blend_ok h hs w).2 _ j.isLt]
  simp only [dot,index_toList,Nat.cast_sum,Nat.cast_mul,Finset.sum_smul,mul_smul]

theorem blend_zero (h : rightOK k n b = true) (hs : k ≤ 16000) {y : ℕ → A}
    (hz : ∀ i<k, eval n (row b i) y = 0) (w : ℕ) :
    eval n (blend n w b) y = 0 := by
  rw [eval_blend h hs,sum10]
  exact Finset.sum_eq_zero fun i _ => by rw [hz i.val i.isLt,smul_zero]

theorem widen_ok (h : Good (m+n) w) (q : ℕ) : Good (m+(q+n)) (widen m n q w) :=
  (glue_ok (part_ok h (by omega)).1
    (glue_ok (good_zero q) (part_ok h (le_refl _)).1).1).1

theorem eval_widen (h : Good (m+n) w) (q : ℕ) (y : ℕ → A) :
    eval (m+(q+n)) (widen m n q w) y =
      eval (m+n) w (fun i => y (if i < m then i else q+i)) := by
  have a := (part_ok h (start:=0) (n:=m) (by omega)).1
  have b := (part_ok h (start:=m) (n:=n) (le_refl _)).1
  rw [widen,eval_glue a (glue_ok (good_zero q) b).1,eval_glue (good_zero q) b,eval_zero,
    zero_add,prefix_eval h (Nat.le_add_right m n),range_eval h (le_refl _)]
  apply congrArg₂ (·+·)
  · exact eval_congr (fun _ _ => rfl) fun i hi => by rw [ite_eq_left hi]
  exact eval_congr (fun _ _ => rfl) fun i hi => by
    rw [ite_eq_right (by omega : ¬m+i<m),Nat.add_left_comm]

#print axioms blend_zero
#print axioms eval_widen
end SP03.SymAffine.High.Dense
end
