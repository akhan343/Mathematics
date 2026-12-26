module
public import SP03.SymAffineHighBlock

/-! Fold a linear combination of products into the ordered slots. If the
outer factor has index i and the first inner factor has a smaller index j,
swap them and expand the inner product using the preceding action. The
new outer factor has index j, so processing the indices from largest to
smallest terminates. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F)

structure Plan where
  width : ℕ
  cut : ℕ → ℕ
  block : ℕ → ℕ → List ℕ

namespace Plan
variable (D : Plan)

def len (j : ℕ) := D.cut j - D.cut (j+1)
def size : ℕ → ℕ
  | 0 => 0
  | i+1 => D.cut i + size i

def piece (w j : ℕ) := part (D.cut (j+1)) (D.len j) w

def swap (i : ℕ) (v : ℕ → ℕ) (j : ℕ) :=
  let u := D.piece (v i) j
  if u = 0 then v j
  else mix D.width 1 (v j) (product D.width u (D.block i j))

def fold : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | i+1,v => glue (D.cut i) (part 0 (D.cut i) (v i)) (fold i (D.swap i v))

variable {A : Type} [CommRing A] [Algebra F A]
variable (x y : ℕ → A)

def slots : ℕ → ℕ → A
  | 0,_ => 0
  | i+1,t => if t < D.cut i then x i * y t else slots i (t-D.cut i)

def sum (n : ℕ) (v : ℕ → ℕ) :=
  ∑ i : Fin n, x i.val * eval D.width (v i.val) y

structure Sound (n : ℕ) : Prop where
  first : D.cut 0 = D.width
  small : D.width ≤ 16000
  decreasing : ∀ i<n, D.cut (i+1) ≤ D.cut i
  table : ∀ i<n, ∀ j < i, Table (D.len j) D.width (D.block i j)
  commutes : ∀ i<n, ∀ j < i, ∀ t<D.len j, x i * y (D.cut (j+1)+t) =
    x j * eval D.width (index (D.block i j) t) y

def Ready (n : ℕ) (v : ℕ → ℕ) := ∀ i<n, Good D.width (v i)

variable {D x y} {n i j w : ℕ} {v : ℕ → ℕ}
set_option maxHeartbeats 1500000

theorem Sound.limit (s : D.Sound x y n) (hi : i≤n) : D.cut i ≤ D.width := by
  induction i with
  | zero => exact s.first.le
  | succ i ih => exact (s.decreasing i hi).trans (ih (by omega))

theorem Sound.join (s : D.Sound x y n) (hj : j<n) : D.cut (j+1) + D.len j = D.cut j :=
  Nat.add_sub_of_le (s.decreasing _ hj)

theorem Sound.piece_ok (s : D.Sound x y n) (hj : j<n) (hw : Good D.width w) :
    Good (D.len j) (D.piece w j) :=
  (part_ok hw ((s.join hj).le.trans (s.limit hj.le))).1

theorem Sound.swap_ok (s : D.Sound x y n) (hi : i<n) (hv : D.Ready (i+1) v) (hj : j < i) :
    Good D.width (D.swap i v j) ∧
    x j * eval D.width (D.swap i v j) y =
      x j * eval D.width (v j) y + x i * eval (D.len j) (D.piece (v i) j)
        (fun t => y (D.cut (j+1)+t)) := by
  have g := hv j (by omega)
  have h := s.piece_ok (hj.trans hi) (hv i (by omega))
  have b := s.table i hi j hj
  have small : D.len j ≤ 16000 := (Nat.sub_le _ _).trans
    ((s.limit (hj.trans hi).le).trans s.small)
  unfold swap
  dsimp only
  split
  next e => exact ⟨g,by rw [e,eval_zero,mul_zero,add_zero]⟩
  have prod := (product_ok b h small).1
  refine ⟨(mix_ok g prod (by decide : 1 ≤ 16000)).1,?_⟩
  rw [eval_mix g prod (by decide),Nat.cast_one,one_smul,mul_add,eval_product b h small,
    mul_eval _ (D.len j),mul_eval (x i)]
  exact congrArg (_ + ·) (eval_congr (fun _ _ => rfl) fun t ht => (s.commutes i hi j hj t ht).symm)

theorem Sound.telescope (s : D.Sound x y n) (hi : i≤n) (hw : Good D.width w) :
    eval (D.cut i) w y + (∑ j : Fin i, eval (D.len j.val) (D.piece w j.val)
      (fun t => y (D.cut (j.val+1)+t))) = eval D.width w y := by
  induction i with
  | zero => simp only [s.first,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [add_comm (∑ _ : Fin i, _),← add_assoc]
    have e := range_eval hw ((s.join hi).le.trans (s.limit (by omega))) y
    rw [s.join hi] at e
    rw [show D.piece w i = part (D.cut (i+1)) (D.len i) w from rfl,← e]
    exact ih (by omega)

theorem Sound.combine (s : D.Sound x y n) (hi : i<n) (hv : D.Ready (i+1) v) :
    x i * eval (D.cut i) (v i) y + D.sum x y i (D.swap i v) = D.sum x y (i+1) v := by
  have e (j : Fin i) := (s.swap_ok hi hv j.isLt).2
  rw [sum,sum,Fin.sum_univ_castSucc (n:=i)]
  simp only [e,Fin.val_castSucc,Fin.val_last,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [add_left_comm,← mul_add,s.telescope hi.le (hv _ (by omega))]

theorem Sound.fold_ok (s : D.Sound x y n) (hi : i≤n) (hv : D.Ready i v) :
    Good (D.size i) (D.fold i v) ∧
      eval (D.size i) (D.fold i v) (D.slots x y i) = D.sum x y i v := by
  induction i generalizing v with
  | zero =>
    exact ⟨good_zero _,by rw [fold,eval_zero,sum,Finset.univ_eq_empty,Finset.sum_empty]⟩
  | succ i ih =>
    have a := hv i (by omega)
    have hs := s.limit (i:=i) (by omega)
    have b := (part_ok a (start:=0) (n:=D.cut i) (by omega)).1
    have hp : D.Ready i (D.swap i v) := fun j hj => (s.swap_ok hi hv hj).1
    obtain ⟨c,e⟩ := ih (by omega) hp
    rw [size,fold]
    refine ⟨(glue_ok b c).1,?_⟩
    rw [eval_glue b c,prefix_eval a hs,← s.combine hi hv,← e,mul_eval]
    refine congrArg₂ (·+·) (eval_congr (fun _ _ => rfl) fun t ht => ?_)
      (eval_congr (fun _ _ => rfl) fun t ht => ?_)
    · rw [slots,ite_eq_left ht]
    rw [slots,ite_eq_right (by omega : ¬D.cut i+t<D.cut i),Nat.add_sub_cancel_left]

#print axioms Sound.fold_ok
end Plan
end SP03.SymAffine.High.Dense
end
