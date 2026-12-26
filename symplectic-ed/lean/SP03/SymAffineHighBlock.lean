module
public import SP03.SymAffineHighEval

/-! Products and consecutive ranges of a packed linear combination. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F row)
variable {A : Type} [CommRing A] [Algebra F A]
variable {m n k w v r s : ℕ}

theorem mul_eval (a : A) (n w : ℕ) (y : ℕ → A) :
    a * eval n w y = eval n w (fun j => a * y j) := by
  simp only [eval,Finset.mul_sum,mul_smul_comm]

theorem part_eval (g : Good m w) (h : r+n ≤ m) (y : ℕ → A) :
    eval n (part r n w) y = eval n (w >>> (34*r)) y := by
  refine eval_congr (fun j hj => ?_) fun _ _ => rfl
  rw [(part_ok g h).2 _ hj,lane_shift]

theorem prefix_eval (g : Good m w) (h : n ≤ m) (y : ℕ → A) :
    eval n (part 0 n w) y = eval n w y := by
  rw [part_eval g (by omega),mul_zero,Nat.shiftRight_zero]

theorem range_eval (g : Good m w) (h : r+n ≤ m) (y : ℕ → A) :
    eval (r+n) w y =
      eval r w y + eval n (part r n w) (fun j => y (r+j)) := by
  rw [split_eval,part_eval g h]

theorem upper_eval (g : Good (m+n) w) (z : part 0 m w = 0) (y : ℕ → A) :
    eval (m+n) w y = eval n (part m n w) (fun j => y (m+j)) := by
  rw [range_eval g (le_refl _),← prefix_eval g (Nat.le_add_right m n),z,eval_zero,zero_add]

theorem lower_eval (g : Good (m+n) w) (z : part m n w = 0) (y : ℕ → A) :
    eval (m+n) w y = eval m (part 0 m w) y := by
  rw [range_eval g (le_refl _),prefix_eval g (Nat.le_add_right m n),z,eval_zero,add_zero]

theorem action {B : Array ℕ} (ok : Table k m B.toList)
    (a : A) (x y : ℕ → A) (ht : ∀ j<k, a*x j = eval m (row B j) y)
    (hs : k ≤ 16000) (g : Good k w) :
    a * eval k w x = eval m (product m w B.toList) y := by
  rw [mul_eval,eval_product ok g hs]
  exact eval_congr (fun _ _ => rfl) fun j hj => by rw [index_toList,ht _ hj]

theorem row_good {B : Array ℕ} (e : Table k m B.toList) (j : ℕ) (hj : j < k) :
    Good m (row B j) := by rw [← index_toList]; exact e.good _ hj

#print axioms action
end SP03.SymAffine.High.Dense
end
