module
public import FR11.FanLabel

/-!
# The integral Pascal recurrence

Modulo two the two signed cochains add to a binomial coefficient. On an
even diagonal the product symmetry gives a second factor of two in the
integral count, and forces each separate diagonal count to be even.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X : Type} [AddCommGroup X] {R : X → X → Prop} {m k : ℕ}

theorem parity_cast (i : ℕ) : (↑(parity i) : ZMod 2) = 1 := by
  simp [parity,show (-1 : ZMod 2) = 1 by decide]

namespace Labels
variable (L : Labels R k) (A : Caps R m)

def block (i j : ℕ) := cross (i+j) (parity i) (A.h i) (A.h j)

def p (i j : ℕ) := L.P (i+j) (block A i j)
def q (i j : ℕ) := L.Q (i+j) (block A i j)
def tbl (i j : ℕ) := L.D (i+j) (block A i j)

theorem tbl_eq (i j : ℕ) : L.tbl A i j = L.p A i j + parity (i+j) * L.q A i j :=
  L.D_eq _ _

theorem origin : L.tbl A 0 0 = 1 := by
  have hc := L.compatible (A.fine 0 (Nat.zero_le _)) (A.fine 0 (Nat.zero_le _)) 0 (parity 0)
  unfold tbl D block
  rw [AddMonoidHom.comp_apply,full_zero hc]
  obtain ⟨x,hx⟩ := A.seed
  simp [hx,base,count]

theorem col {i : ℕ} (hi : i < m) :
    L.tbl A (i+1) 0 = L.p A i 0 - parity i * L.q A i 0 := by
  unfold tbl block
  rw [Nat.add_zero, L.step (A.fine _ hi) (A.fine _ (Nat.zero_le _)),A.edge i hi,
    parity_succ,neg_neg,L.P_cycle_left]
  obtain ⟨x,hx⟩ := A.seed
  simp [hx,p,q,block]

theorem row {j : ℕ} (hj : j < m) :
    L.tbl A 0 (j+1) = L.p A 0 j - parity j * L.q A 0 j := by
  unfold tbl block
  rw [Nat.zero_add,L.step (A.fine _ (Nat.zero_le _)) (A.fine _ hj),A.edge j hj,L.P_cycle_right]
  obtain ⟨x,hx⟩ := A.seed
  simp [hx,p,q,block]

theorem interior {i j : ℕ} (hi : i < m) (hj : j < m) :
    L.tbl A (i+1) (j+1) = (L.p A i (j+1) - parity i * L.q A i (j+1)) +
      parity (i+1) * (L.p A (i+1) j - parity j * L.q A (i+1) j) := by
  unfold tbl block
  rw [Nat.add_succ, L.step (A.fine _ hi) (A.fine _ hj),A.edge i hi,A.edge j hj,
    L.P_cycle_left,L.P_cycle_right]
  unfold p q block
  rw [show i+(j+1)=i+1+j by omega, parity_succ, neg_neg]

theorem pascal {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    (↑(L.tbl A i j) : ZMod 2) = ↑((i+j).choose i) := by
  have he (x : ZMod 2) : -x = x := by
    rw [← neg_one_mul,show (-1 : ZMod 2) = 1 by decide,one_mul]
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simp [L.origin]
    | succ j ih =>
      have h := ih (by omega)
      rw [L.row A hj]
      simp only [L.tbl_eq, Int.cast_add, Int.cast_neg, Int.cast_mul, parity_cast,
        one_mul,sub_eq_add_neg,he,Nat.choose_zero_right,Nat.cast_one] at h ⊢
      exact h
  | succ i ih =>
    induction j with
    | zero =>
      have h := ih (by omega) (Nat.zero_le m)
      rw [L.col A hi]
      simp only [L.tbl_eq, Int.cast_add, Int.cast_neg, Int.cast_mul, parity_cast,
        one_mul,sub_eq_add_neg,he,Nat.add_zero,Nat.choose_self,Nat.cast_one] at h ⊢
      exact h
    | succ j ih' =>
      have h₁ := ih (by omega) hj
      have h₂ := ih' (by omega)
      rw [L.interior A hi hj, Nat.add_succ (i+1) j, Nat.choose_succ_succ (i+1+j) i]
      simp only [L.tbl_eq, Int.cast_add, Int.cast_neg, Int.cast_mul, parity_cast,
        one_mul,sub_eq_add_neg,he,Nat.cast_add] at h₁ h₂ ⊢
      rw [h₁,h₂,show i+(j+1)=i+1+j by omega]

theorem offdiag (i : ℕ) (hi : parity (i+1) = 1) :
    block A (i+1) i = push Prod.swap (block A i (i+1)) := by
  unfold block
  have h : parity i = -1 := by rw [parity_succ] at hi; omega
  rw [cross_swap _ _ (parity_sq i),parity_add i (i+1), hi, h,mul_one, neg_mul_neg,one_mul,
      show ((-1 : ℤ)^(i+(i+1)+1)) = 1 by
        change parity (i+(i+1)+1) = 1
        rw [parity_succ,parity_add,hi,h]
        norm_num,one_smul,add_comm i (i+1)]

theorem diagonal (i : ℕ) (hi : parity (i+1) = 1) (hm : i < m) :
    L.tbl A (i+1) (i+1) = 2 * (L.p A i (i+1) + L.q A i (i+1)) := by
  have h : parity i = -1 := by rw [parity_succ] at hi; omega
  rw [L.interior A hm hm,h,hi]
  unfold p q
  rw [offdiag A i hi,L.P_swap,L.Q_swap,add_comm (i+1) i]
  ring

theorem even_diagonal (i : ℕ) (hi : parity (i+1) = 1) :
    2 ∣ L.p A (i+1) (i+1) := by
  unfold p block
  rw [hi,Nat.add_succ]
  exact cross_even _ (by rw [parity_add,hi,parity_succ] at *; simp_all)
    _ (L.P_swap _)

theorem nonzero (i : ℕ) (hi : parity (i+1) = 1) (hm : i < m)
    (hodd : (((i+(i+1)).choose i : ℕ) : ZMod 2) = 1) :
    L.p A (i+1) (i+1) ≠ L.q A (i+1) (i+1) := by
  intro h
  have h₁ := L.diagonal A i hi hm
  rw [L.tbl_eq,parity_add,hi,one_mul,one_mul,← h] at h₁
  have h₂ := L.pascal A (i := i) (j := i+1) (by omega) hm
  rw [hodd,L.tbl_eq] at h₂
  simp only [Int.cast_add,Int.cast_mul,parity_cast,one_mul] at h₂
  have h₃ : L.p A (i+1) (i+1) = L.p A i (i+1) + L.q A i (i+1) := by omega
  obtain ⟨u,hu⟩ := L.even_diagonal A i hi
  rw [← Int.cast_add,← h₃,hu,Int.cast_mul] at h₂
  rw [show ((2 : ℤ) : ZMod 2) = 0 by decide,zero_mul] at h₂
  exact zero_ne_one h₂

end Labels
end FR11.Fan
