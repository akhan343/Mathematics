module
public import SP03.SymAffineNextPencilCore

/-! Changing the spacing of a packed row, concatenating two rows and
extracting sparse rows of the identity matrix. -/
@[expose] public section
namespace SP03.SymAffine.Next.P6
open High.Dense SymRank
open SymHidden (row between)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def readAt (b x j : ℕ) := (x >>> (b*j)) % (1 <<< b)

theorem readAt_next (b x j : ℕ) :
    readAt b x (j+1) = readAt b (x >>> b) j := by
  rw [readAt,readAt,Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add]

private theorem shift_eq_aux (t : ℕ) : (t <<< 34) = High.Dense.base * t := by
  rw [Nat.shiftLeft_eq,mul_comm]

theorem widen_pack (b n x : ℕ) : widen b n x = pack n (readAt b x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (x % (1 <<< b)) + (widen b n (x >>> b) <<< 34) =
      readAt b x 0 + High.Dense.base * pack n (fun j => readAt b x (j+1))
    rw [ih,← funext (readAt_next b x)]
    have l : readAt b x 0 = x % (1 <<< b) := by simp [readAt]
    rw [l,← shift_eq_aux]

theorem lane_widen {b : ℕ} (hb : b ≤ 34) (x : ℕ) {i n : ℕ} (hi : i<n) :
    lane (widen b n x) i = readAt b x i := by
  rw [widen_pack]
  refine lane_pack (fun j _ => ?_) hi
  unfold readAt
  rw [Nat.shiftLeft_eq,one_mul]
  exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hb)

theorem shift_eq (c x : ℕ) : shift c x = High.Dense.base^c * x := by
  rw [shift,Nat.shiftLeft_eq,pow_mul,mul_comm]

theorem lane_eq (x i : ℕ) : lane x i = (x / High.Dense.base^i) % High.Dense.base := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]

theorem lane_left {i n : ℕ} (hi : i < n) (x y : ℕ) :
    lane (x + shift n y) i = lane x i := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  rw [lane_eq,lane_eq,shift_eq,hj,pow_add,pow_succ,mul_assoc,mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]

theorem lane_right {n x : ℕ} (hx : x < High.Dense.base^n) (y j : ℕ) :
    lane (x + shift n y) (n+j) = lane y j := by
  rw [lane_eq,lane_eq,shift_eq,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]

theorem shift_small {i n c : ℕ} (hi : i<n) (hc : c<High.Dense.base) :
    unitAt c i < High.Dense.base^n := by
  rw [unitAt,shift_eq]
  have r : High.Dense.base^i * c < High.Dense.base^(i+1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hc (by positivity)
  exact r.trans_le (Nat.pow_le_pow_right (by decide) hi)

theorem lane_unit {c : ℕ} (hc : c < High.Dense.base) (i j : ℕ) :
    lane (unitAt c i) j = if j=i then c else 0 := by
  rcases lt_trichotomy j i with h|h|h
  · rw [ite_eq_right h.ne,unitAt,← zero_add (shift i c),lane_left h]
    simp [lane]
  · rw [h,ite_eq_left rfl,unitAt,← zero_add (shift i c)]
    have e := lane_right (n:=i) (x:=0) (by positivity) c 0
    simpa only [Nat.add_zero,lane_eq,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hc] using e
  rw [ite_eq_right h.ne',lane_eq,Nat.div_eq_of_lt (shift_small h hc),Nat.zero_mod]

theorem widen10 (x : ℕ) {i n : ℕ} (hi : i < n) :
    lane (widen 10 n x) i = SymHidden.read x i :=
  lane_widen (by decide) x hi

theorem widen28 (x : ℕ) {i n : ℕ} (hi : i < n) :
    lane (widen 28 n x) i = SymHidden.digit x i :=
  lane_widen (by decide) x hi

#print axioms lane_unit
#print axioms lane_widen
end SP03.SymAffine.Next.P6
