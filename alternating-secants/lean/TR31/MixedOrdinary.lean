module

public import TR31.MixedPlan
public import TR31.MixedTrace

/-!
# The two ordinary ranks for mixed quartic interpolation

The lower and upper ranks bracket the dimension threshold, and differ by
at most one. Both ranks accommodate all full and partial trace frames.
-/

@[expose] public section
namespace TR31.Mixed

/-- Choice of adjacent ordinary ranks in the inventory. -/
def ordinary (n : ℕ) (hi : Bool) :=
  if n < 32 then (n.choose 4 + hi.toNat*(4*n-16))/(4*n-15)
  else traceP2048 n / 2048 + hi.toNat

theorem ordinary_adjacent (n : ℕ) (hn : 16 ≤ n) :
    ordinary n true ≤ ordinary n false + 1 := by
  by_cases h : n < 32
  · interval_cases n <;> decide
  simp [ordinary,h]

theorem ordinary_low (n : ℕ) (hn : 16 ≤ n) :
    ordinary n false * (4*n-15) ≤ n.choose 4 := by
  by_cases h : n < 32
  · interval_cases n <;> decide
  simp only [ordinary,ite_eq_right h,Bool.toNat_false,add_zero]
  have hq := Nat.mul_le_mul_left (4*n-15) (show 2048*(traceP2048 n / 2048) ≤ traceP2048 n by omega)
  rw [show (4*n-15)*(2048*(traceP2048 n / 2048)) =
    2048*(traceP2048 n / 2048 * (4*n-15)) by ring] at hq
  have := trace_counts_scaled n (by omega)
  omega

theorem ordinary_high (n : ℕ) (hn : 16 ≤ n) :
    n.choose 4 ≤ ordinary n true * (4*n-15) := by
  by_cases h : n < 32
  · interval_cases n <;> decide
  simp only [ordinary,ite_eq_right h,Bool.toNat_true]
  have hq := Nat.mul_le_mul_left (4*n-15)
    (show traceP2048 n ≤ 2048*(traceP2048 n / 2048 + 1) by omega)
  rw [show (4*n-15)*(2048*(traceP2048 n / 2048 + 1)) =
    2048*((traceP2048 n / 2048 + 1)*(4*n-15)) by ring] at hq
  have := trace_counts_scaled n (by omega)
  omega

private lemma coefficient_bounds (r : ℕ) (hr : r < 8) :
    3*(traceTable r).2.1 ≤ 4*(traceTable r).2.2.1 + (traceTable r).2.2.2 ∧
    3*(traceTable r).2.2.2 ≤ 4*fullSecond (r+8) + partialSecond (r+8) ∧
    3*partialSecond (r+8) ≤ 128 := by
  interval_cases r <;> decide

theorem inc_ge_partial (m : ℕ) (hm : 8 ≤ m) :
    3*partialCount m ≤ 4*fullInc m + partialInc m := by
  let r := m%8
  let q := traceQ m
  obtain ⟨h0,h1,h2⟩ := coefficient_bounds r (Nat.mod_lt _ (by decide))
  calc
    _ = 3*(traceTable r).2.1 + q*(3*(traceTable r).2.2.2) +
        q.choose 2*(3*partialSecond (r+8)) := by
      unfold partialCount r q
      ring
    _ ≤ 4*(traceTable r).2.2.1 + (traceTable r).2.2.2 +
        q*(4*fullSecond (r+8)+partialSecond (r+8)) + q.choose 2*128 :=
      Nat.add_le_add (Nat.add_le_add h0 (Nat.mul_le_mul_left q h1))
        (Nat.mul_le_mul_left _ h2)
    _ = _ := by
      simp only [fullInc,partialInc,ite_eq_right (Nat.not_lt.mpr hm),r,q]
      ring

theorem ordinary_trace_le (m : ℕ) (hm : 8 ≤ m) (hi : Bool) :
    fullCount m + partialCount m ≤ ordinary (m+8) hi := by
  by_cases h : m+8 < 32
  · have : m < 24 := by omega
    interval_cases m <;> cases hi <;> decide
  simp only [ordinary,ite_eq_right h,traceP2048,fullCount_step m hm,partialCount_step m hm]
  have := inc_ge_partial m hm
  omega

/-- The mixed trace has dimension m. The ordinary target has dimension m+8. -/
def points (m : ℕ) (hi : Bool) := ordinary (m+8) hi

def remainderCount (m : ℕ) (hi : Bool) :=
  points m hi - fullCount m - partialCount m

theorem points_eq (m : ℕ) (hm : 8 ≤ m) (hi : Bool) :
    fullCount m + partialCount m + remainderCount m hi = points m hi := by
  have h := ordinary_trace_le m hm hi
  unfold remainderCount points
  omega

def remainderOrder (m : ℕ) (hi : Bool) :=
  (if hi then (m+8).choose 4 else points m hi * (4*(m+8)-15)) - m.choose 4

def remainderCols (m : ℕ) (hi : Bool) :=
  remainderCount m hi * (4*(m+8)-15) + partialCount m * (3*(m+8)-4) + 32*fullCount m

theorem remainderCols_eq (m : ℕ) (hm : 8 ≤ m) (hi : Bool) :
    points m hi * (4*(m+8)-15) = m.choose 4 + remainderCols m hi := by
  rw [← points_eq m hm hi,trace_square m hm]
  unfold remainderCols
  rw [show 4*(m+8)-15 = (4*m-15)+32 by omega,show 3*(m+8)-4 = 3*m+20 by omega]
  have hd : 4*m-15+32 = (m-3)+(3*m+20) := by omega
  rw [add_mul,add_mul,mul_add (fullCount m),hd]
  ring

theorem remainderOrder_low (m : ℕ) (hm : 8 ≤ m) :
    remainderOrder m false = remainderCols m false := by
  simp [remainderOrder,remainderCols_eq m hm]

theorem remainderOrder_high (m : ℕ) :
    remainderOrder m true = Quartic.delta m := by
  simp [remainderOrder,Quartic.rows_step]

/-- The requested residual order is precisely the smaller of its row and
column counts on either branch of the ordinary target. -/
theorem remainderOrder_min (m : ℕ) (hm : 8 ≤ m) (hi : Bool) :
    remainderOrder m hi = min (Quartic.delta m) (remainderCols m hi) := by
  have hr := Quartic.rows_step m
  have he := remainderCols_eq m hm hi
  cases hi
  · rw [remainderOrder_low m hm]
    have hl : points m false * (4*(m+8)-15) ≤ (m+8).choose 4 :=
      ordinary_low _ (by omega)
    omega
  · rw [remainderOrder_high]
    have hh : (m+8).choose 4 ≤ points m true * (4*(m+8)-15) :=
      ordinary_high _ (by omega)
    omega

/-- The auxiliary square branch is supplied independently. The two
ordinary branches are prescribed by the trace counts and target ranks. -/
def standardOne (aux : ℕ → Node) (n : ℕ) (i : Fin 3) : Node :=
  if i = 0 then aux n else
    let m := n-8
    let hi := i == 2
    ⟨residualCounts (fullCount m) (partialCount m) (remainderCount m hi), remainderOrder m hi⟩

def standardSchedule (aux : ℕ → Node) (two three : ℕ → Fin 4 → Node) : Schedule :=
  ⟨fullCount,partialCount,remainderCount,standardOne aux,two,three⟩

variable (aux : ℕ → Node) (two three : ℕ → Fin 4 → Node)

theorem standard_points (m : ℕ) (hm : 8 ≤ m) (hi : Bool) :
    (standardSchedule aux two three).points m hi = points m hi :=
  points_eq m hm hi

theorem standard_bottom (m : ℕ) (_hm : 8 ≤ m) (hi : Bool) :
    ((standardSchedule aux two three).one (m+8) (side hi)).counts =
      residualCounts ((standardSchedule aux two three).f m)
        ((standardSchedule aux two three).c m) ((standardSchedule aux two three).x m hi) := by
  cases hi <;> simp [standardSchedule,standardOne,side]

theorem standard_adjacent (m : ℕ) (hm : 8 ≤ m) :
    (standardSchedule aux two three).points m true ≤
      (standardSchedule aux two three).points m false + 1 := by
  rw [standard_points _ _ _ m hm,standard_points _ _ _ m hm]
  exact ordinary_adjacent _ (by omega)

theorem standard_low (m : ℕ) (hm : 8 ≤ m) :
    (standardSchedule aux two three).points m false * (4*(m+8-4)+1) ≤
      m.choose 4 + ((standardSchedule aux two three).one (m+8) (side false)).order := by
  rw [standard_points _ _ _ m hm,show 4*(m+8-4)+1 = 4*(m+8)-15 by omega]
  simpa [standardSchedule,standardOne,side,remainderOrder_low m hm] using
    (remainderCols_eq m hm false).le

theorem standard_high (m : ℕ) (_hm : 8 ≤ m) :
    (m+8).choose 4 ≤
      m.choose 4 + ((standardSchedule aux two three).one (m+8) (side true)).order := by
  simp [standardSchedule,standardOne,side,remainderOrder_high,Quartic.rows_step]

/-- Only the two join checks and the three-cut derivation remain. -/
theorem standard_count_check {P : Pool}
    (first : ∀ n, 16 ≤ n → ∀ i, Join 1 (aux n) (two (n+8) i.castSucc)
      (standardOne aux (n+8) i))
    (second : ∀ n, 24 ≤ n → ∀ i, Join 2 (two n 3) (three (n+8) i) (two (n+8) i))
    (third : ∀ n, 32 ≤ n → ∀ i, Derive P n (three n i)) :
    (standardSchedule aux two three).CountCheck P :=
  ⟨standard_bottom aux two three, standard_adjacent aux two three,
    standard_low aux two three, standard_high aux two three, first, second, third⟩

end TR31.Mixed
