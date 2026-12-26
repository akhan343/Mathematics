module
public import SP03.SymPowerBasis

/-! Bound the total at each quartic signature. The expansion of one
pair uses at most thirty products of ten-bit numbers. One cubic term
uses only one. The separate budget test avoids assuming that all ten
possible terms in a signature are pairs. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open SymBoundary Plan

def cost (i : ℕ) := if i < 528 then 30 else 1

def budget (t : Chart) (k : ℕ) :=
  decide (total (fun j => cost (a (t.Q.back k j))) (t.Q.size k) < 256)

theorem noCarry {n : ℕ} (f c : ℕ → ℕ) (small : total c n < 256)
    (b : ∀ i < n, ∀ j < lanes, digit (f i) j ≤ c i*(1024*1024)) (j : ℕ) (hj : j < lanes) :
    digit (total f n) j = ∑ i : Fin n, digit (f i.val) j ∧
      digit (total f n) j ≤ total c n*(1024*1024) := by
  induction n generalizing j with
  | zero => simp [total,digit]
  | succ n ih =>
    rw [total] at small
    have z := ih (by omega) (fun i hi => b _ (by omega))
    have a := add_mul (x:=total f n) (y:=f n) (c:=1) (fun i hi => by
      rw [one_mul]
      have := (z i hi).2
      have := b n (by omega) i hi
      unfold base
      omega) j hj
    rw [one_mul,one_mul] at a
    rw [total,total,a,Fin.sum_univ_castSucc,Nat.add_mul]
    exact ⟨congrArg (· + _) (z j hj).1, Nat.add_le_add (z j hj).2 (b n (by omega) j hj)⟩

namespace Checked
variable {t : Chart} {u : Index} {d : Data} {m : Shift.Maps} {p : Bool}
    (h : Form t u) (e : Checked t u p d m)
include h e

theorem pair_digit (i : Col) (k : ℕ) (w : Fin lanes) :
    let g := t.grade i.val
    let j := t.col g k
    digit (d.pair t i.val k) w.val =
      (∑ r : Fin (t.len g), read (d.left j) r.val *
        digit (Bank.fetch d.weights (d.off i.val+r.val)) w.val) +
      read (d.trace i.val) j * digit d.extra w.val ∧
    digit (d.pair t i.val k) w.val ≤ 30*(1024*1024) := by
  let g := t.grade i.val
  let j := t.col g k
  have hn := h.len_ok (h.col_ok i).1
  have z := Data.comb_ok (d:=d) (w:=d.left j) hn (fun r hr => e.goodW i hr)
  have b (v : ℕ) (hv : v < lanes) :
      read (d.trace i.val) j * digit d.extra v ≤ 1024*1024 :=
    Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0<1024)).le (small_ok e.extra v hv)
  dsimp only
  have lim (v : ℕ) (hv : v < lanes) :
      digit (d.comb (d.off i.val) (d.left j) (t.len g)) v +
      read (d.trace i.val) j * digit d.extra v ≤ 30*(1024*1024) := by
    have lim := (z v hv).2
    have lim' := b v hv
    dsimp only [g]
    omega
  rw [Data.pair,add_mul (fun v hv => (lim v hv).trans_lt (by decide)) w.val w.isLt]
  exact ⟨congrArg (· + _) (z w.val w.isLt).1,lim w.val w.isLt⟩

theorem term_bound (i k : ℕ) (hi : i < t.Q.n) (hk : k < t.Q.width i) :
    ∀ j < lanes, digit (d.term t i k) j ≤ cost i * (1024*1024) := by
  intro j hj
  unfold Data.term cost
  split
  · rename_i lt
    exact (pair_digit h e ⟨i,lt⟩ k ⟨j,hj⟩).2
  · rename_i ge
    change i < 538 at hi
    simp only [Chart.Q,ite_eq_right ge] at hk
    exact (small_ok (e.goodH (i-528) (by omega) k hk) j hj).trans (by decide)

theorem quartic_zero (v : t.Q.Verified) (bgt : between 0 7280 (budget t))
    (k : Fin t.Q.count) (w : Fin lanes) :
    ∑ j : Fin (t.Q.size k.val),
      (digit (d.term t (a (t.Q.back k.val j.val)) (b (t.Q.back k.val j.val))) w.val : F) = 0 := by
  have s := of_decide_eq_true (bgt _ (Nat.zero_le _) k.isLt)
  have q := noCarry (fun j => d.term t (a (t.Q.back k.val j)) (b (t.Q.back k.val j))) _ s
    (fun j hj => term_bound h e _ _ (v.term_ok k ⟨j,hj⟩).1
      (v.term_ok k ⟨j,hj⟩).2.1) w.val w.isLt
  have z := zero_ok (e.reductions _ (Nat.zero_le _) k.isLt) w.val w.isLt
  rw [q.1,Nat.cast_sum] at z
  exact z

#print axioms quartic_zero
end Checked
end SP03.SymPower
end
