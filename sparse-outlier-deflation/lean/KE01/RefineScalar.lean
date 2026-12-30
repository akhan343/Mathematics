import KE01.Switch

/-! # Chebyshev scalar accuracy and integer degree selection

The denominator is estimated via the hyperbolic formula for T, as in
the CG analysis of the accompanying ATLAS file. Here the bound is explicit
for the integer schedule of the sparse chain. -/

noncomputable section
open Polynomial
namespace KE01.Refine
variable {a b t : ℝ} {m L : ℕ}

def w (a b t : ℝ) := (b+a-2*t)/(b-a)
def value (a b : ℝ) (m : ℕ) (t : ℝ) := (Chebyshev.T ℝ (m:ℤ)).eval (w a b t)
def den (a b : ℝ) (m : ℕ) := value a b m 0

@[simp] theorem value_zero (a b t : ℝ) : value a b 0 t = 1 := by simp [value]
@[simp] theorem value_one (a b t : ℝ) : value a b 1 t = w a b t := by simp [value]

theorem value_step (a b t : ℝ) (m : ℕ) :
    value a b (m+2) t = 2 * w a b t * value a b (m+1) t - value a b m t := by
  simp only [value, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.T_add_two, eval_sub,
    eval_mul, eval_X, eval_ofNat]

theorem den_pos (ha : 0 < a) (hab : a < b) (m : ℕ) : 0 < den a b m := by
  have he : 1 ≤ w a b 0 := by
    rw [w, le_div_iff₀ (by linarith)]
    linarith
  exact zero_lt_one.trans_le (Chebyshev.one_le_eval_T_real _ he)

theorem value_le_one (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) (m : ℕ) :
    |value a b m t| ≤ 1 := by
  apply Chebyshev.abs_eval_T_real_le_one
  rw [w, abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

/-- A direct bound on the normalizing denominator for the chosen degree. -/
theorem den_lower (ha : 0 < a) (hab : a < b) (hL : 1 ≤ L)
    (hm : 200*(L:ℝ)*Real.sqrt (b/a) ≤ m) : (2:ℝ)^(200*L) ≤ den a b m := by
  let r := Real.sqrt (b/a)
  have hr : 1 < r := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
    rw [one_pow, lt_div_iff₀ ha]
    simpa using hab
  have hr' : 0 < r := by linarith
  have hr₁ : 0 < r-1 := by linarith
  have hr₂ : 0 < r+1 := by linarith
  have hb : 0 < b := ha.trans hab
  have he : r^2*a = b := by
    unfold r
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ha.ne']
  let v := (r+1)/(r-1)
  have hv : 0 < v := by unfold v; positivity
  have hw : Real.cosh (Real.log v) = w a b 0 := by
    rw [Real.cosh_log hv, w]
    unfold v
    have hba : 0 < b-a := by linarith
    field_simp
    rw [← he]
    ring
  have hlog : 1/r ≤ Real.log v := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hv)
    unfold v
    field_simp
    linarith
  have he₁ : 200*(L:ℝ) ≤ m * Real.log v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hr']
    exact hm
  have he₂ : ((200*L+1:ℕ):ℝ) * Real.log 2 ≤ m*Real.log v := by
    refine le_trans ?_ he₁
    have hℓ : (1:ℝ) ≤ L := by exact_mod_cast hL
    have h₂ : Real.log 2 ≤ 5/6 := by
      rw [show (2:ℝ) = (3/2)*(4/3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]
    push_cast
    linarith only [hℓ,mul_le_mul_of_nonneg_left h₂
      (by positivity : (0:ℝ) ≤ 200*L+1)]
  have he₃ := Real.exp_le_exp.mpr he₂
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num), pow_succ] at he₃
  rw [den, value, ← hw, Chebyshev.T_real_cosh, Int.cast_natCast, Real.cosh_eq]
  linarith only [he₃, Real.exp_pos (-((m:ℝ) * Real.log v))]

theorem residual_le (ha : 0 < a) (hab : a < b) (hat : a ≤ t) (htb : t ≤ b)
    (hL : 1 ≤ L) (hm : 200*(L:ℝ)*Real.sqrt (b/a) ≤ m) :
    |(den a b m)⁻¹ * value a b m t| ≤ 1 / 2^(200*L) := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr (den_pos ha hab m)), ← one_div]
  refine le_trans (mul_le_of_le_one_right (one_div_pos.mpr (den_pos ha hab m)).le (value_le_one hab hat htb m)) ?_
  exact one_div_le_one_div_of_le (by positivity) (den_lower ha hab hL hm)

/-- Number of doublings of the square-root estimate. -/
def rounds (a b : ℝ) := ⌈Real.log (b/a) / Real.log 4⌉₊

def degree (a b : ℝ) (L : ℕ) := 200*L*2^rounds a b

theorem rounds_le (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    rounds a b ≤ j ↔ b ≤ (4:ℝ)^j * a := by
  have hb := ha.trans_le hab
  rw [rounds, Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<4)),
    ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ ha]

theorem degree_bounds (ha : 0 < a) (hab : a ≤ b) (L : ℕ) :
    200*(L:ℝ)*Real.sqrt (b/a) ≤ degree a b L ∧
    (degree a b L : ℝ) ≤ 400*L*Real.sqrt (b/a) := by
  have hb := ha.trans_le hab
  have hp (j : ℕ) : rounds a b ≤ j ↔ Real.sqrt (b/a) ≤ 2^j := by
    rw [rounds_le ha hab, Real.sqrt_le_iff, and_iff_right (by positivity : (0:ℝ) ≤ 2^j),
      ← pow_mul, Nat.mul_comm j 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num, div_le_iff₀ ha]
  have h₁ := (hp _).mp le_rfl
  have h₂ : (2:ℝ)^rounds a b ≤ 2 * Real.sqrt (b/a) := by
    cases he : rounds a b with
    | zero =>
      have h := Real.one_le_sqrt.mpr ((le_div_iff₀ ha).mpr (by simpa using hab))
      rw [pow_zero]
      linarith
    | succ j =>
      have h := lt_of_not_ge (mt (hp j).mpr (by omega))
      rw [pow_succ]
      linarith
  unfold degree
  push_cast
  refine ⟨mul_le_mul_of_nonneg_left h₁ (by positivity), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) L)]

end KE01.Refine
