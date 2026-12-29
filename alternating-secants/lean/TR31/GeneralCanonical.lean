module

public import TR31.GeneralCounts

/-!
# An explicit finite sufficient test for each fixed exterior degree

The parameter d is p(m-p)+1, with m the vector-space dimension. Put
D = p^p p! and k = p^(p-1) p!, so increasing m by k increases d by D.
The product of the p factors d + pj - 1 for 1 ≤ j ≤ p is D times the
binomial coefficient. Removing the constant term and dividing by d
gives a polynomial with nonnegative coefficients. Its forward differences
in steps of D have the recurrence below. All positive-order differences
are multiples of D, so the floor only affects the original sequence.

The conclusion is conditional on explicit finite minors. The theorem
does not assert that any of these minors are attainable.
-/

@[expose] public section
namespace TR31.Split.Canonical

def width (p : ℕ) := p ^ (p-1) * p.factorial
def scale (p : ℕ) := p ^ p * p.factorial
def dim (p m : ℕ) := p * (m-p) + 1
def offset (p t : ℕ) := p * (t+1) - 1

/-- The constant term of the product of its first t factors. -/
def rest (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => offset p t * rest p t

/-- At t factors this is the i-th forward difference, with step D, of the
polynomial quotient after removing the constant term. -/
def table (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, 0, d => (d + offset p t) * table p t 0 d + rest p t
  | t+1, i+1, d =>
      (d + (i+1) * scale p + offset p t) * table p t (i+1) d +
        (i+1) * scale p * table p t i d

def counts (p i m : ℕ) := table p p i (dim p m) / scale p

variable {p m m₀ : ℕ}

theorem width_pos (hp : 0 < p) : 0 < width p := Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos p)

theorem scale_pos (hp : 0 < p) : 0 < scale p := Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos p)

theorem width_mul (hp : 0 < p) : p * width p = scale p := by
  unfold width scale
  rw [← Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hp]

theorem table_step (p t i d : ℕ) :
    table p t i (d + scale p) = table p t i d + table p t (i+1) d := by
  induction t generalizing i with
  | zero => simp [table]
  | succ t ih =>
    cases i <;> simp only [table, ih] <;> ring

theorem scale_dvd_table (p t i d : ℕ) : scale p ∣ table p t (i+1) d := by
  induction t with
  | zero => simp [table]
  | succ t ih =>
    rw [table]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem table_vanish (p t i d : ℕ) (hti : t ≤ i) : table p t i d = 0 := by
  induction t generalizing i with
  | zero => simp [table]
  | succ t ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    simp [table, ih j (by omega), ih (j+1) (by omega)]

theorem table_diag (p t d : ℕ) :
    table p (t+1) t d = scale p ^ t * t.factorial := by
  induction t with
  | zero => simp [table, rest]
  | succ t ih =>
    rw [table, table_vanish _ _ _ _ le_rfl, ih, pow_succ, Nat.factorial_succ]
    ring

theorem counts_step (hp : 0 < p) (hm : p ≤ m) (i : ℕ) :
    counts p i (m + width p) = counts p i m + counts p (i+1) m := by
  have hd : dim p (m + width p) = dim p m + scale p := by
    unfold dim
    rw [show m + width p - p = m - p + width p by omega, Nat.mul_add, width_mul hp]
    omega
  unfold counts
  rw [hd, table_step, Nat.add_comm (table p p i _),
    Nat.add_div_of_dvd_right (scale_dvd_table p p i (dim p m)), Nat.add_comm]

theorem counts_zero (p m : ℕ) : counts p p m = 0 := by
  simp [counts, table_vanish _ _ _ _ le_rfl]

theorem counts_tagged (hp : 0 < p) (m : ℕ) :
    counts p (p-1) m = scale p ^ (p-1) * (p-1).factorial / scale p := by
  have h := table_diag p (p-1) (dim p m)
  rw [Nat.sub_add_cancel hp] at h
  rw [counts, h]

theorem count_rule (hp : 0 < p) (hp₀ : p ≤ m₀) :
    CountRule p (width p) m₀ (counts p) :=
  ⟨fun i _ _ hm ↦ counts_step hp (hp₀.trans hm) i, fun m _ ↦ counts_zero p m,
    fun _ _ ↦ by rw [counts_tagged hp, counts_tagged hp]⟩

theorem lower_top (hp : 2 ≤ p) (m : ℕ) :
    lowerOrder p (width p) (counts p) p m = width p ^ p := by
  have hp' : 0 < p := by omega
  have hpow : scale p ∣ scale p ^ (p-1) := dvd_pow_self _ (by omega)
  rw [lowerOrder, counts_zero, zero_mul, zero_add, counts_tagged hp', width_mul hp',
    Nat.mul_assoc, Nat.mul_div_cancel' (dvd_mul_of_dvd_left hpow _), ← width_mul hp',
    mul_pow]
  calc
    _ = width p ^ (p-1) * (p ^ (p-1) * (p * (p-1).factorial)) := by ring
    _ = width p ^ (p-1) * width p := by
      have hf := Nat.factorial_succ (p - 1)
      rw [Nat.sub_add_cancel hp'] at hf
      rw [← hf]
      rfl
    _ = width p ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp']

/-- The two top tests coincide exactly, including their group sizes. -/
theorem top_iff (hp : 2 ≤ p) (m : ℕ) :
    Level p (width p) (counts p) (lowerOrder p (width p) (counts p)) p m ↔
    Level p (width p) (higher (counts p)) (rowOrder p (width p)) p m := by
  have h : groupCounts (higher (counts p)) p m = groupCounts (counts p) p m := by
    funext t
    simp [groupCounts, higher, show p ≠ 0 by omega, show p-1 ≠ 0 by omega]
  rw [Level, Level, h, rowOrder_top, lower_top hp]

/-- The concrete list consists of two tests per position in a p by k strip,
then one shared order k^p test at the top. -/
structure Tests (p m₀ : ℕ) : Prop where
  lower : ∀ i, i < p → ∀ m, m₀ ≤ m → m < m₀ + width p →
    Level p (width p) (counts p) (lowerOrder p (width p) (counts p)) i m
  upper : ∀ i, i < p → ∀ m, m₀ ≤ m → m < m₀ + width p →
    Level p (width p) (higher (counts p)) (rowOrder p (width p)) i m
  top : Level p (width p) (counts p) (lowerOrder p (width p) (counts p)) p m₀

/-- A finite sufficient criterion at every fixed p, with no sequence or
recurrence assumptions. Its conclusion is the Krull dimension of the original
Zariski closure for every m ≥ m₀ and every rank s. -/
theorem finite_reduction (hp : 2 ≤ p) (hp₀ : p ≤ m₀)
    (tests : Tests p m₀) (hm : m₀ ≤ m) (s : ℕ) :
    secantDim p m s = expectedDim p m s := by
  have hp' : 0 < p := by omega
  exact of_count_rule hp' hp₀ (width_pos hp') (count_rule hp' hp₀)
    ⟨tests.lower, tests.top⟩ ⟨tests.upper, (top_iff hp _).mp tests.top⟩ hm s

section Endpoints

/-- The defining product identity, before specializing the number of factors. -/
theorem product_identity (hp : 0 < p) (m t : ℕ) :
    dim p m * table p t 0 (dim p m) + rest p t =
      p ^ t * (m-p+1).ascFactorial t := by
  induction t with
  | zero => simp [table, rest]
  | succ t ih =>
    have he : dim p m + offset p t = p * (m-p+1+t) := by
      unfold dim offset
      rw [show m-p+1+t = m-p+(t+1) by omega, Nat.mul_add p (m-p)]
      have hpos : 0 < p * (t+1) := Nat.mul_pos hp (by omega)
      omega
    rw [table, rest, Nat.ascFactorial_succ, pow_succ]
    calc
      _ = (dim p m + offset p t) * (dim p m * table p t 0 (dim p m) + rest p t) := by ring
      _ = _ := by rw [ih, he]; ring

/-- Exact Euclidean decomposition of the scaled binomial coefficient. -/
theorem choose_identity (hp : 0 < p) (hm : p ≤ m) :
    scale p * m.choose p = dim p m * table p p 0 (dim p m) + rest p p := by
  rw [product_identity hp, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hm, scale, Nat.mul_assoc]

theorem rest_pos (hp : 2 ≤ p) (t : ℕ) : 0 < rest p t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    apply Nat.mul_pos _ ih
    unfold offset
    have := Nat.mul_le_mul_right (t+1) hp
    omega

/-- Once the remainder is smaller than d the two ordinary ranks straddle the
ratio strictly. This condition is unnecessary for the sufficient implication. -/
theorem strict_bounds (hp : 2 ≤ p) (hm : p ≤ m) (hr : rest p p < dim p m) :
    counts p 0 m * dim p m < m.choose p ∧ m.choose p < (counts p 0 m + 1) * dim p m := by
  have hp' : 0 < p := by omega
  let A := table p p 0 (dim p m)
  have hlo : scale p * counts p 0 m ≤ A := Nat.mul_div_le A (scale p)
  have hhi : A + 1 ≤ (counts p 0 m + 1) * scale p :=
    (Nat.div_lt_iff_lt_mul (scale_pos hp')).mp (Nat.lt_succ_self (A / scale p))
  have hchoose : scale p * m.choose p = dim p m * A + rest p p := choose_identity hp' hm
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := scale p)
    rw [hchoose]
    calc
      _ = dim p m * (scale p * counts p 0 m) := by ring
      _ ≤ dim p m * A := Nat.mul_le_mul_left _ hlo
      _ < _ := Nat.lt_add_of_pos_right (rest_pos hp _)
  · apply Nat.lt_of_mul_lt_mul_left (a := scale p)
    rw [hchoose]
    calc
      _ < dim p m * (A + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ dim p m * ((counts p 0 m + 1) * scale p) := Nat.mul_le_mul_left _ hhi
      _ = _ := by ring

/-- The canonical test counts are the two actual critical ranks in this range. -/
theorem critical_eq (hp : 2 ≤ p) (hm : p ≤ m) (hr : rest p p < dim p m) :
    criticalLow p m = counts p 0 m ∧ criticalHigh p m = higher (counts p) 0 m := by
  obtain ⟨hl, hu⟩ := strict_bounds hp hm hr
  refine ⟨Nat.div_eq_of_lt_le hl.le hu, ?_⟩
  change (m.choose p + p * (m-p)) / dim p m = counts p 0 m + 1
  apply Nat.div_eq_of_lt_le
  · rw [Nat.succ_mul]
    unfold dim at *
    omega
  · rw [Nat.succ_mul (counts p 0 m + 1)]
    unfold dim at *
    omega

theorem eventual_critical_eq (hp : 2 ≤ p) (hm : p + rest p p ≤ m) :
    criticalLow p m = counts p 0 m ∧ criticalHigh p m = higher (counts p) 0 m := by
  apply critical_eq hp (by omega)
  have h := Nat.mul_le_mul_right (m-p) (show 1 ≤ p by omega)
  unfold dim
  omega

end Endpoints
end TR31.Split.Canonical
