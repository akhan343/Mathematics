module
public import AC11.Transfer

/-! Exact evaluation with 3 choices per pair rather than 4. -/
@[expose] public section
namespace AC11.Grouped
open Finset Equiv
variable {r m : ℕ}
abbrev Rect (r m : ℕ) := Fin r → Fin m → ℤ

def drop (A : Rect r (m+1)) : Rect r m := fun i j => A i j.succ
def jump (A : Rect r (m+1)) (v : Fin r → ℤ) (z : ℤ) := fun i => v i + z*A i 0
def probe (A : Rect r m) (v : Fin r → ℤ) :=
  ∑ x : Fin m → Bool, polar x * ∏ i, (v i + ∑ j, A i j * bitSign (x j))

theorem first (A : Rect r (m+1)) (v : Fin r → ℤ) :
    probe A v = probe (drop A) (jump A v 1) - probe (drop A) (jump A v (-1)) := by
  unfold probe
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have hh (a : Bool) : polar (Fin.cons (α := fun _ : Fin (m+1) => Bool) a x)
      = bitSign a * polar x := by rw [polar,Fin.prod_univ_succ]; simp [polar]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,hh,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    jump,drop,show bitSign true = 1 by decide,show bitSign false = -1 by decide,mul_neg_one,
    one_mul,mul_one,← add_assoc,neg_mul,sub_eq_add_neg]

def ok : (k : ℕ) → Rect r (2*k) → Bool
 | 0, _ => true
 | k+1, A => decide (∀ i, A i 0 = A i (Fin.succ 0)) && ok k (drop (drop A))

def run : (k : ℕ) → Rect r (2*k) → (Fin r → ℤ) → ℤ
 | 0, _, v => ∏ i, v i
 | k+1, A, v =>
   let B := drop (drop A)
   run k B (jump A v 2) + run k B (jump A v (-2)) - 2 * run k B v

theorem run_eq (k : ℕ) (A : Rect r (2*k)) (v : Fin r → ℤ) (h : ok k A) :
    probe A v = run k A v := by
  induction k generalizing v with
  | zero =>
    simp [probe,polar,run]
  | succ k ih =>
    rw [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    have hj (a b : ℤ) : jump (drop A) (jump A v a) b = jump A v (a+b) := by
      funext i
      simp [jump,drop,h.1 i,add_mul,add_assoc]
    rw [first A,first (drop A),first (drop A),hj,hj,hj,hj]
    have hz : jump A v 0 = v := by funext i; simp [jump]
    norm_num only [show (1 : ℤ)+1=2 by decide, show (1 : ℤ)+ -1=0 by decide,
      show (-1 : ℤ)+1=0 by decide,show (-1 : ℤ)+ -1= -2 by decide,hz]
    simp only [ih _ _ h.2,run]
    ring

theorem certify (k : ℕ) (A : Mat (2*k+1)) (z : ℤ) (ho : ok k (drop A))
    (hz : run k (drop A) (fun i => A i 0) - run k (drop A) (fun i => -A i 0)
      = 2^(2*k+1)*z) : per A = z := by
  apply mul_left_cancel₀ (pow_ne_zero (2*k+1) (by decide : (2 : ℤ) ≠ 0))
  rw [← glynn]
  have h := first A (fun _ => 0)
  rw [run_eq k _ _ ho,run_eq k _ _ ho] at h
  unfold jump at h
  simp only [probe,zero_add,one_mul,neg_one_mul] at h
  exact h.trans hz

end AC11.Grouped
