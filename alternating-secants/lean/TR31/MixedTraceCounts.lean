module

public import TR31.Quartic

/-!
# Counts for the square quartic trace schedule

We index forward differences by the lower dimension m. Thus the h-th
difference is taken between m and m+8h. The counts use the Newton expansion
on each residue class modulo eight. Only the first differences need
separate initial values in dimensions below eight.
-/

@[expose] public section
namespace TR31.Mixed

/-- Full and partial free counts on the representatives 8,...,15. The
remaining two entries are the first forward differences at each representative. -/
def traceTable : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0,14,26,28)
  | 1 => (2,14,26,50)
  | 2 => (7,5,43,9)
  | 3 => (10,5,42,39)
  | 4 => (12,11,56,14)
  | 5 => (15,16,54,52)
  | 6 => (22,9,73,11)
  | _ => (25,20,70,57)

/-- First differences used for the seven two-cut seeds of dimensions 17,...,23. -/
def earlyInc : ℕ → ℕ × ℕ
  | 1 => (2,14)
  | 2 => (7,5)
  | 3 => (10,3)
  | 4 => (12,10)
  | 5 => (14,16)
  | 6 => (21,7)
  | 7 => (22,21)
  | _ => (0,0)

def fullSecond (m : ℕ) := 4*m + (if m%2 = 0 then 28 else 20)
def partialSecond (m : ℕ) := 4 + 32*(m%2)
def traceQ (m : ℕ) := m/8 - 1

def fullInc (m : ℕ) :=
  if m < 8 then (earlyInc m).1 else
    let r := m%8
    let q := traceQ m
    (traceTable r).2.2.1 + q * fullSecond (r+8) + q.choose 2 * 32

def partialInc (m : ℕ) :=
  if m < 8 then (earlyInc m).2 else
    let r := m%8
    let q := traceQ m
    (traceTable r).2.2.2 + q * partialSecond (r+8)

/-- The number A(m) of full frames in the square trace, for m ≥ 8. -/
def fullCount (m : ℕ) :=
  let r := m%8
  let q := traceQ m
  (traceTable r).1 + q * (traceTable r).2.2.1 +
    q.choose 2 * fullSecond (r+8) + q.choose 3 * 32

/-- The number C(m) of partial frames in the square trace, for m ≥ 8. -/
def partialCount (m : ℕ) :=
  let r := m%8
  let q := traceQ m
  (traceTable r).2.1 + q * (traceTable r).2.2.2 + q.choose 2 * partialSecond (r+8)

lemma fullSecond_step (m : ℕ) : fullSecond (m+8) = fullSecond m + 32 := by
  unfold fullSecond
  split_ifs <;> omega

lemma partialSecond_step (m : ℕ) : partialSecond (m+8) = partialSecond m := by
  unfold partialSecond
  omega

lemma traceQ_step (m : ℕ) (hm : 8 ≤ m) : traceQ (m+8) = traceQ m + 1 := by
  unfold traceQ
  omega

lemma fullInc_step (m : ℕ) (hm : 1 ≤ m) : fullInc (m+8) = fullInc m + fullSecond m := by
  by_cases h : m < 8
  · interval_cases m <;> decide
  have hf : fullSecond m = fullSecond (m%8+8) + traceQ m * 32 := by
    unfold fullSecond traceQ
    split_ifs <;> omega
  simp only [fullInc,ite_eq_right h,ite_eq_right (show ¬m+8 < 8 by omega),
    traceQ_step m (by omega), Nat.add_mod_right,Nat.choose_succ_succ' (traceQ m) 1,
    Nat.choose_one_right,hf]
  ring

lemma partialInc_step (m : ℕ) (hm : 1 ≤ m) :
    partialInc (m+8) = partialInc m + partialSecond m := by
  by_cases h : m < 8
  · interval_cases m <;> decide
  have hf : partialSecond m = partialSecond (m%8+8) := by unfold partialSecond; omega
  simp only [partialInc,ite_eq_right h,ite_eq_right (show ¬m+8 < 8 by omega),
    traceQ_step m (by omega), Nat.add_mod_right,hf]
  ring

lemma fullCount_step (m : ℕ) (hm : 8 ≤ m) :
    fullCount (m+8) = fullCount m + fullInc m := by
  simp only [fullCount,fullInc,ite_eq_right (Nat.not_lt.mpr hm),traceQ_step m hm,
    Nat.add_mod_right,Nat.choose_succ_succ' (traceQ m) 1,Nat.choose_succ_succ' (traceQ m) 2,
    Nat.choose_one_right]
  ring

lemma partialCount_step (m : ℕ) (hm : 8 ≤ m) :
    partialCount (m+8) = partialCount m + partialInc m := by
  simp only [partialCount,partialInc,ite_eq_right (Nat.not_lt.mpr hm),traceQ_step m hm,
    Nat.add_mod_right,Nat.choose_succ_succ' (traceQ m) 1,Nat.choose_one_right]
  ring

theorem trace_three_square (m : ℕ) :
    512*m + 5376 = 32*(4*m+81) + 24*(4*fullSecond m + partialSecond m) := by
  unfold fullSecond partialSecond
  split <;> omega

theorem trace_two_square (m : ℕ) (hm : 1 ≤ m) :
    Quartic.second m = fullSecond m * (4*m+49) + partialSecond m * (m+13)
      + 16*(4*fullInc m + partialInc m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 9
    · interval_cases m <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    rw [Quartic.second_step,ih k (by omega) (by omega),trace_three_square,
      fullSecond_step,partialSecond_step,fullInc_step k (by omega),partialInc_step k (by omega)]
    ring

theorem trace_one_square (m : ℕ) (hm : 8 ≤ m) :
    Quartic.delta m = fullInc m * (4*m+17) + partialInc m * (m+5)
      + 8*(4*fullCount m + partialCount m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 16
    · interval_cases m <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    rw [Quartic.delta_step,ih k (by omega) (by omega),trace_two_square k (by omega),
      fullInc_step k (by omega),partialInc_step k (by omega),fullCount_step k (by omega),
      partialCount_step k (by omega)]
    ring

/-- The indicated trace uses exactly as many independent conditions as rows. -/
theorem trace_square (m : ℕ) (hm : 8 ≤ m) :
    m.choose 4 = fullCount m * (4*m-15) + partialCount m * (m-3) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 16
    · interval_cases m <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
    rw [Quartic.rows_step,ih k (by omega) (by omega),trace_one_square k (by omega),
      fullCount_step k (by omega),partialCount_step k (by omega),
      show 4*(k+8)-15 = 4*k+17 by omega,show k+8-3 = k+5 by omega,
      show 4*k+17 = (4*k-15)+32 by omega,show k+5 = (k-3)+8 by omega]
    ring

/-! The next identities relate the count tables to the rational expressions
P and Z used in the independent Python inventory. All denominators are
cleared so these equalities need only natural-number arithmetic. -/

def traceOffset : ℕ → ℕ
  | 0 => 1197
  | 1 => 969
  | 2 => 261
  | 3 => 225
  | 4 => 477
  | 5 => 633
  | 6 => 309
  | _ => 657

def traceSlope (r : ℕ) := 32*(3+24*(r%2))

def traceZ512 (m : ℕ) := traceSlope m * traceQ m + traceOffset (m%8)

lemma trace_offset_id (r : ℕ) (hr : r < 8) :
    1536*(traceTable r).2.1 = (4*r+17)*traceOffset r + 1155 ∧
    1536*(traceTable r).2.2.2 =
      (4*r+17)*traceSlope r + 32*traceOffset r + 32*traceSlope r ∧
    1536*partialSecond (r+8) = 64*traceSlope r := by
  interval_cases r <;> decide

private lemma square_choose_two (q : ℕ) : q*q = 2*q.choose 2 + q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.choose_succ_succ q 1,Nat.choose_one_right]
    nlinarith

/-- The identity C = ((4m-15)Z)/3 + 385/512, with denominators cleared. -/
theorem trace_partial_formula (m : ℕ) (hm : 8 ≤ m) :
    1536 * partialCount m = (4*m-15) * traceZ512 m + 1155 := by
  let r := m%8
  let q := traceQ m
  obtain ⟨h0,h1,h2⟩ := trace_offset_id r (Nat.mod_lt _ (by decide))
  have hd : 4*m-15 = 4*r+17+32*q := by unfold r q traceQ; omega
  have hz : traceZ512 m = traceSlope r*q+traceOffset r := by
    unfold traceZ512 traceSlope r q
    rw [show m%8%2 = m%2 by omega]
  calc
    _ = 1536*(traceTable r).2.1 + q*(1536*(traceTable r).2.2.2) +
        q.choose 2*(1536*partialSecond (r+8)) := by
      unfold partialCount r q
      ring
    _ = (4*r+17)*traceOffset r + 1155 +
        q*((4*r+17)*traceSlope r + 32*traceOffset r) + 32*traceSlope r*(q*q) := by
      rw [h0,h1,h2,square_choose_two]
      ring
    _ = _ := by rw [hd,hz]; ring

/-- Integer expression for 2048 P(m). -/
def traceP2048 (m : ℕ) := 2048*fullCount m + 512*partialCount m + traceZ512 m

theorem trace_counts_scaled (m : ℕ) (hm : 8 ≤ m) :
    2048 * m.choose 4 = (4*m-15) * traceP2048 m + 1155 := by
  calc
    _ = 2048*(fullCount m*(4*m-15)) +
        ((4*m-15)*512+1536)*partialCount m := by
      rw [trace_square m hm, show (4*m-15)*512+1536 = 2048*(m-3) by omega]
      ring
    _ = _ := by
      rw [add_mul _ 1536,trace_partial_formula m hm]
      unfold traceP2048
      ring

/-- The formula for A in terms of P and Z, multiplied by 6144. Together
with the definition of traceP2048 this also recovers C = 4P - Z - 4A. -/
theorem trace_full_formula (m : ℕ) (hm : 8 ≤ m) :
    3*traceP2048 m = 6144*fullCount m + 4*(m-3)*traceZ512 m + 1155 := by
  unfold traceP2048
  rw [show 4*(m-3) = (4*m-15)+3 by omega,add_mul]
  have := trace_partial_formula m hm
  omega

theorem traceP2048_odd (m : ℕ) : traceP2048 m % 2 = 1 := by
  have h : traceOffset (m%8) % 2 = 1 := by
    generalize hr : m%8 = r
    have : r < 8 := by omega
    interval_cases r <;> decide
  unfold traceP2048 traceZ512 traceSlope
  rw [mul_assoc 32]
  omega

end TR31.Mixed
