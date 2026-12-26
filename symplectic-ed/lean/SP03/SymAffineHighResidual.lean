module
public import SP03.SymAffineHighCancellation

/-! The first 721 cancellations use commutations alone. The last 82
use only those already established relations and further commutations.
All statements hold in the actual quotient, including lower degrees. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High.Sextic
open _root_.SP03.SymAffine.High.Dense
open SymHidden (row between)
open Quartic (Actions)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {D : Actions} {J W Q : Array ℕ} {w : ℕ}

theorem Correct.pairs_ok (h : Correct D) (g : Good 1767 w) : Balanced (pairs D w) := by
  unfold pairs
  repeat' first | apply Balanced.join | apply h.pair_ok
  all_goals first
    | exact (part_ok g (by decide)).1
    | simp only [Section.Fits]; decide
    | decide

def Vanish (J : Array ℕ) (n : ℕ) := ∀ i<n, eval 4226 (row J i) A5 = 0

theorem add_ok (a : Table 803 4226 J.toList) (h : Vanish J 721)
    (g : Good 4326 w) : Balanced (additional J w) := by
  have t := (slice_table a (by decide : 0+721 ≤ 803)).1
  rw [List.drop_zero] at t
  have ok (i : ℕ) (hi : i<7) : Good 4226 (additional J w i) ∧
      eval 4226 (additional J w i) A5 = 0 := by
    rw [additional]
    split
    · exact ⟨good_zero _,eval_zero _ _⟩
    have u := (part_ok g (by omega : 721*(i-1)+721 ≤ 4326)).1
    refine ⟨(Dense.product_ok t u (by decide)).1,?_⟩
    rw [eval_product t u (by decide)]
    apply Finset.sum_eq_zero
    intro j _
    have l := (slice_table a (by decide : 0+721 ≤ 803)).2 j.val j.isLt
    rw [List.drop_zero,zero_add,index_toList J j.val] at l
    dsimp only
    rw [l,h _ j.isLt,smul_zero]
  refine ⟨fun i hi => (ok _ hi).1,?_⟩
  exact Finset.sum_eq_zero fun i _ => by rw [(ok _ i.isLt).2,mul_zero]

theorem Correct.ordered (h : Correct D) {v : Weights} (b : Balanced v)
    (g : Good 4226 w) (e : (plan D).fold 7 v = glue 3377 0 w) : eval 4226 w A5 = 0 := by
  let slots := (plan D).slots x A5 7
  have a := (h.sound.fold_ok (le_refl _) (v:=v) b.good).2
  rw [size,e] at a
  have z : eval (3377+4226) (glue 3377 0 w) slots = 0 := a.trans b.zero
  rw [eval_glue (good_zero 3377) g,eval_zero,zero_add] at z
  exact (eval_congr (fun _ _ => rfl) fun t ht => (tail D t ht).symm).trans z

structure Bounds (J W Q : Array ℕ) : Prop where
  target : Table 803 4226 J.toList
  coeff : Table 803 1767 W.toList
  extra : Table 82 4326 Q.toList

theorem Correct.vanish (h : Correct D) (a : Bounds J W Q)
    (tests : between 0 803 (test D J W Q)) : Vanish J 803 := by
  have z (i : ℕ) (hi : i<803) (b : Balanced (weights D J W Q i)) :
      eval 4226 (row J i) A5 = 0 :=
    h.ordered b (row_good a.target i hi) (beq_iff_eq.mp (tests i (Nat.zero_le _) hi))
  have first : Vanish J 721 := by
    intro i hi
    apply z i (by omega)
    simp only [weights,ite_eq_left hi]
    exact h.pairs_ok (row_good a.coeff i (by omega))
  intro i hi
  by_cases u : i<721
  · exact first i u
  apply z i hi
  simp only [weights,ite_eq_right u]
  exact (h.pairs_ok (row_good a.coeff i hi)).join
    (add_ok a.target first (row_good a.extra (i-721) (by omega)))

#print axioms Correct.vanish
end SP03.SymAffine.High.Sextic
end
