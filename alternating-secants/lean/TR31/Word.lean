module

public import TR31.Packed

/-!
# Checking a whole row of a right inverse at once

In base 2^32 every digit of an inverse row is a byte. A digit of a row
of quotients fits in 24 bits. A word equality with carry-free sides then
gives an entire row of modular equations.
-/
@[expose] public section

namespace TR31.Word
open TR31.Small

def lane (x i : ℕ) := x / radix^i % radix

def mask (k m : ℕ) := up (fun _ => 2^k-1) m

def bitTest (w : ℕ → ℕ) (m mask : ℕ) : Bool :=
  allN (fun i => (w i &&& mask) == w i) m

private lemma rb : 0 < radix := by decide

lemma up_lt {a : ℕ → ℕ} {m : ℕ} (ha : ∀ i < m, a i < radix) :
    up a m < radix^m := by
  induction m with
  | zero => simp [up]
  | succ m ih =>
    rw [up,pow_succ,mul_comm (a m)]
    have hl := ih fun i hi => ha i (Nat.lt_succ_of_lt hi)
    calc
      _ < radix^m + radix^m * a m := Nat.add_lt_add_right hl _
      _ = radix^m * (a m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ha m m.lt_succ_self)

lemma lane_up {a : ℕ → ℕ} {m : ℕ} (ha : ∀ i < m, a i < radix) (i : ℕ) (hi : i < m) :
    lane (up a m) i = a i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hb : ∀ j < m, a j < radix := fun j h => ha j (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · rw [lane,up,Nat.add_mul_div_right _ _ (pow_pos rb _),
        Nat.div_eq_of_lt (up_lt hb),zero_add,Nat.mod_eq_of_lt (ha i (by omega))]
    · rw [lane,up,←Nat.mod_mul_right_div_self,←pow_succ]
      have hd : radix^(i+1) ∣ a m * radix^m :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ hl) _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod,
        pow_succ,Nat.mod_mul_right_div_self]
      exact ih hb hl

lemma up_lane (x m : ℕ) : up (lane x) m = x % radix^m := by
  induction m with
  | zero => simp [up,Nat.mod_one]
  | succ m ih =>
    have hp := pow_pos rb m
    rw [up,ih,lane,←Nat.mod_mul_right_div_self,pow_succ,mul_comm _ (radix^m)]
    have hh := Nat.mod_add_div (x % (radix^m * radix)) (radix^m)
    rwa [Nat.mod_mod_of_dvd x (dvd_mul_right _ _)] at hh

lemma lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  unfold lane radix
  rw [←pow_mul, Nat.and_div_two_pow,Nat.and_mod_two_pow]

lemma mask_spec {w : ℕ → ℕ} {m k : ℕ} (hk : 2^k ≤ radix)
    (hw : bitTest w m (mask k m) = true) (i : Fin m) :
    up (lane (w i)) m = w i ∧ ∀ j < m, lane (w i) j < 2^k := by
  have h := (allN_iff _ _).mp hw i
  rw [beq_iff_eq] at h
  have ha : ∀ _j : ℕ, _j < m → 2^k-1 < radix := by have := pow_pos (by decide : 0 < 2) k; omega
  constructor
  · rw [up_lane,Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (h ▸ Nat.and_le_right (n := w i) (m := mask k m))
      (up_lt (a := fun _ => 2^k-1) ha)
  · intro j hj
    have eq := congrArg (fun z => lane z j) h
    rw [lane_and,mask,lane_up (a := fun _ => 2^k-1) ha j hj] at eq
    exact lt_of_le_of_lt (eq ▸ Nat.and_le_right (n := lane (w i) j) (m := 2^k-1))
      (Nat.sub_lt (pow_pos (by decide) _) (by decide))

lemma up_sum (A V : ℕ → ℕ) (n m : ℕ) :
    up (fun i => ∑ t : Fin n, A t * lane (V t) i) m =
      ∑ t : Fin n, A t * up (lane (V t)) m := by
  induction m with
  | zero => simp [up]
  | succ m ih =>
    simp only [up,ih,Finset.sum_mul,Nat.mul_add,Finset.sum_add_distrib,mul_assoc]

lemma up_rhs (i x m : ℕ) :
    up (fun j => (if i = j then 1 else 0) + 251 * lane x j) m =
    (if i < m then radix^i else 0) + 251 * up (lane x) m := by
  induction m with
  | zero => simp [up]
  | succ m ih =>
    rw [up,ih,up]
    by_cases h : i = m
    · subst i; simp; ring
    by_cases hl : i < m
    · rw [ite_eq_right h, ite_eq_left hl, ite_eq_left (by omega : i < m+1)]; ring
    · rw [ite_eq_right h, ite_eq_right hl, ite_eq_right (by omega : ¬ i < m+1)]; ring

/-- The sparse evaluator can be any provably correct sum of packed rows. -/
theorem word_sound (A : Table) (V Q : ℕ → ℕ) {m : ℕ}
    (hm : m < 65536) (ha : ∀ i j : Fin m, A i j < 256)
    (hv : bitTest V m (mask 8 m) = true)
    (hq : bitTest Q m (mask 24 m) = true)
    (hw : ∀ i : Fin m, ∑ t : Fin m, A i t * V t = 2^(32*i.val) + 251*Q i) :
    productTest A (fun i => lane (V i)) m = true := by
  have hV := mask_spec (by decide : 2^8 ≤ radix) hv
  have hQ := mask_spec (by decide : 2^24 ≤ radix) hq
  simp only [productTest,allN_iff,beq_iff_eq]
  intro i j
  let a := fun r : ℕ => ∑ t : Fin m, A i t * lane (V t) r
  let b := fun r : ℕ => (if i.val = r then 1 else 0) + 251 * lane (Q i) r
  have he : up a m = up b m := by
    unfold a b
    rw [up_sum,up_rhs,ite_eq_left i.isLt,(hQ i).1]
    simp_rw [fun t => (hV t).1]
    rw [hw,radix,←pow_mul]
  have ha' (r : ℕ) (hr : r < m) : a r < radix := by
    calc
      _ ≤ ∑ _t : Fin m, 65536 := Finset.sum_le_sum fun t _ =>
        Nat.mul_le_mul (ha i t).le ((hV t).2 r hr).le
      _ = m*65536 := by simp
      _ < _ := by unfold radix; omega
  have hb' (r : ℕ) (hr : r < m) : b r < radix := by
    have := (hQ i).2 r hr
    unfold b radix
    split <;> omega
  have h := congrArg (fun z => lane z j) he
  rw [lane_up ha' _ j.isLt,lane_up hb' _ j.isLt] at h
  rw [sumN_eq]
  change a j % 251 = _
  rw [h]
  unfold b
  rw [Nat.add_mul_mod_self_left]
  split <;> decide

end TR31.Word
