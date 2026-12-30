import KE01.BaselineProof

/-! # Residual-stopped sparse CGLS

This is Holden's baseline for arbitrary nonsingular real matrices.
The stopping test is performed on the original residual. Each CG step
uses one sparse forward and one sparse transpose product. No spectral
quantity, condition bound, integer logarithm, or iteration prediction
is evaluated. The proof invokes ATLAS Krylov optimality through
KE01.BaselineProof.
-/

noncomputable section
open Matrix
open MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
namespace KE01.Baseline

variable {n k j t : ℕ} {A : Mat n} {κ ε : ℝ}

/-- One step uses two sparse products, three inner products, three
scaled vector updates and two guarded quotients. Each quotient reserves
a zero test and a division, even when its denominator vanishes. -/
def advance (A : Mat n) (s : State n) : Work (State n) :=
  let v := mv A s.d
  let w := mv Aᵀ v.val
  let q := len2 s.r
  let α := quotient q (s.d ⬝ᵥ w.val)
  let r := s.r - α • w.val
  let β := quotient (len2 r) q
  ⟨⟨s.x + α • s.d, r, r + β • s.d⟩, v.ops + w.ops + 12*n + 4⟩

/-- Testing the physical residual uses one sparse product, vector
subtraction, two inner products, two multiplications and one comparison. -/
def test (A : Mat n) (b : Vec n) (ε : ℝ) (x : Vec n) : Work Bool :=
  let y := mv A x
  ⟨decide (len2 (y.val - b) ≤ ε^2 * len2 b), y.ops + 5*n + 3⟩

/-- At most n steps are needed. On exhausting the counter, simply
return the current iterate, which is then an exact solution. -/
def run (A : Mat n) (b : Vec n) (ε : ℝ) (s : State n) : ℕ → Work (Vec n)
  | 0 => ⟨s.x,0⟩
  | t+1 =>
    let h := test A b ε s.x
    if h.val then ⟨s.x,h.ops⟩
    else
      let y := advance A s
      let z := run A b ε y.val t
      ⟨z.val,h.ops+y.ops+z.ops⟩

/-- The only initialization product is the pullback of b. -/
def solve (A : Mat n) (b : Vec n) (ε : ℝ) : Work (Vec n) :=
  let c := mv Aᵀ b
  let z := run A b ε ⟨0,c.val,c.val⟩ n
  ⟨z.val,c.ops+z.ops⟩

theorem advance_spec (A : Mat n) (s : State n) :
    (advance A s).val = step (Aᵀ*A) s ∧
    (advance A s).ops = 4*nnz A + 12*n + 4 := by
  constructor
  · simp only [advance, mv_val, quotient_div, step, len2, ← mulVec_mulVec]
  · simp only [advance, mv_ops, nnz_trans]
    omega

theorem test_spec (A : Mat n) (b : Vec n) (ε : ℝ) (x : Vec n) :
    (test A b ε x).val = true ↔ len2 (A *ᵥ x - b) ≤ ε^2 * len2 b := by
  simp [test]

theorem test_cost (A : Mat n) (b x : Vec n) (ε : ℝ) :
    (test A b ε x).ops = 2*nnz A + 5*n + 3 := by simp [test]

/-- Any successful index of the uninterrupted CG iteration is an
upper bound on the number of steps of the sparse stopped implementation. -/
theorem run_spec (b : Vec n) (s : State n) (hjt : j ≤ t)
    (hend : len2 (A *ᵥ ((step (Aᵀ*A))^[j] s).x - b) ≤ ε^2 * len2 b) :
    len2 (A *ᵥ (run A b ε s t).val - b) ≤ ε^2 * len2 b ∧
      (run A b ε s t).ops ≤ (j+1)*(6*nnz A + 17*n + 7) := by
  induction t generalizing j s with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact ⟨hend,Nat.zero_le _⟩
  | succ t ih =>
    rw [run]
    dsimp only
    split
    next hy =>
      refine ⟨(test_spec _ _ _ _).mp hy,?_⟩
      dsimp only
      rw [test_cost, Nat.succ_mul j]
      omega
    next hy =>
      cases j with
      | zero => exact False.elim (hy ((test_spec _ _ _ _).mpr hend))
      | succ j =>
        rw [Function.iterate_succ_apply, ← (advance_spec A s).1] at hend
        obtain ⟨h₁,h₂⟩ := ih (advance A s).val (by omega : j ≤ t) hend
        refine ⟨h₁,?_⟩
        dsimp only
        rw [test_cost, (advance_spec A s).2, Nat.succ_mul (j+1)]
        omega

theorem solve_spec (A : Mat n) (b : Vec n) (ε : ℝ) (hj : j ≤ n)
    (hend : len2 (A *ᵥ (iterate (Aᵀ*A) (Aᵀ *ᵥ b) 0 j).x - b) ≤ ε^2 * len2 b) :
    len2 (A *ᵥ (solve A b ε).val - b) ≤ ε^2 * len2 b ∧
      (solve A b ε).ops ≤ 2*nnz A + (j+1)*(6*nnz A + 17*n + 7) := by
  simp only [iterate,init,mulVec_zero,sub_zero] at hend
  obtain ⟨h₁,h₂⟩ := run_spec b _ hj hend
  simp only [solve,mv_val,mv_ops,nnz_trans]
  exact ⟨h₁,Nat.add_le_add_left h₂ _⟩

/-- Exact termination by the dimension bound is independent of k,
the tail ratio and the presence of spectral ties. -/
theorem dimension (hn : 0 < n) (hA : IsUnit A.det) (he : 0 ≤ ε) (b : Vec n) :
    len2 (A *ᵥ (solve A b ε).val - b) ≤ ε^2 * len2 b ∧
      (solve A b ε).ops ≤ 2*nnz A + (n+1)*(6*nnz A + 17*n + 7) :=
  solve_spec A b ε le_rfl (n_residual hn hA he b)

private theorem work_bound (hn : 0 < n) (hnN : n ≤ nnz A) (hj : 1 ≤ j) :
    2*nnz A + (j+1)*(6*nnz A + 17*n + 7) ≤ 64 * nnz A * j := by
  have hN : 1 ≤ nnz A := hn.trans_le hnN
  calc
    _ ≤ 2*nnz A + 2*j*(30*nnz A) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    _ = 2*nnz A + 60 * (nnz A * j) := by ring
    _ ≤ 64 * nnz A * j := by
      rw [Nat.mul_assoc 64]
      have : nnz A ≤ nnz A * j := Nat.le_mul_of_pos_right _ hj
      omega

theorem holden (hkn : k < n) (hA : IsUnit A.det) (hκ : 1 ≤ κ)
    (ht : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) (b : Vec n) :
    len2 (A *ᵥ (solve A b ε).val - b) ≤ ε^2 * len2 b ∧
    (solve A b ε).ops ≤ 64 * nnz A * min n (steps k κ ε) := by
  have hn : 0 < n := by omega
  let j := min n (steps k κ ε)
  have hp : 1 ≤ j := by
    have hk : 0 < κ := zero_lt_one.trans_le hκ
    have hl : 0 < Power.budget 1 0 ε := (Power.budget_spec zero_lt_one 0 he he').1
    have hc : 0 < ⌈κ⌉₊ := Nat.ceil_pos.mpr hk
    show 0 < j
    unfold j steps
    positivity
  have hr : len2 (A *ᵥ (iterate (Aᵀ*A) (Aᵀ *ᵥ b) 0 j).x - b) ≤ ε^2 * len2 b := by
    rcases le_total n (steps k κ ε) with h|h
    · rw [show j = n from min_eq_left h]
      exact n_residual hn hA he.le b
    · rw [show j = steps k κ ε from min_eq_right h]
      exact steps_residual hkn hA hκ ht he he' b
  obtain ⟨h₁,h₂⟩ := solve_spec A b ε (min_le_left _ _) hr
  exact ⟨h₁,h₂.trans (work_bound hn (Cubic.dim_le_nnz hA) hp)⟩

theorem steps_bound (k : ℕ) (hκ : 1 ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    (steps k κ ε : ℝ) ≤ k + 8800*κ*(1 + Real.log (1/ε)) := by
  have hκ' : 0 ≤ κ := zero_le_one.trans hκ
  have hlog : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  obtain ⟨_,_,_,hl⟩ := Power.budget_spec (n := 1) zero_lt_one 0 he he'
  push_cast at hl
  have h₁ : (Power.budget 1 0 ε : ℝ) ≤ 11*(1 + Real.log (1/ε)) := by
    linarith only [hl,hlog]
  have h₂ : (⌈κ⌉₊ : ℝ) ≤ 2*κ := (Nat.ceil_lt_add_one hκ').le.trans (by linarith)
  unfold steps
  push_cast
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  linarith only [h₃]

/-- Holden's full baseline in input variables. The logarithm involves
only the requested residual tolerance. -/
theorem holden_uniform (hkn : k < n) (hA : IsUnit A.det) (hκ : 1 ≤ κ)
    (ht : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) (b : Vec n) :
    len2 (A *ᵥ (solve A b ε).val - b) ≤ ε^2 * len2 b ∧
    ((solve A b ε).ops:ℝ) ≤ 64 * nnz A *
      min (n:ℝ) (k + 8800*κ*(1 + Real.log (1/ε))) := by
  obtain ⟨h₁,h₂⟩ := holden hkn hA hκ ht he he' b
  refine ⟨h₁,(Nat.cast_le.mpr h₂).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_min, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (steps_bound k hκ he he')) (by positivity)

/-- The target in the range κ ≥ k, including k = 0. Neither parameter
is required by the implementation. The bound is deterministic. -/
theorem fallback (hkn : k < n) (hA : IsUnit A.det) (hκ : 1 ≤ κ) (small : (k:ℝ) ≤ κ)
    (ht : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) (b : Vec n) :
    len2 (A *ᵥ (solve A b ε).val - b) ≤ ε^2 * len2 b ∧
    ((solve A b ε).ops:ℝ) ≤ 10^6 * (1 + Real.log (n/ε)) * ((nnz A:ℝ) * κ) := by
  obtain ⟨h₁,h₂⟩ := holden_uniform hkn hA hκ ht he he' b
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk : 0 ≤ κ := zero_le_one.trans hκ
  have hl : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  have hc : Real.log (1/ε) ≤ Real.log (n/ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn he.le)
  have h₃ : min (n:ℝ) (k + 8800*κ*(1 + Real.log (1/ε))) ≤
      8801*κ*(1 + Real.log (n/ε)) := by
    refine (min_le_right _ _).trans ?_
    linarith only [small, mul_nonneg hk hl, mul_le_mul_of_nonneg_left hc hk]
  refine ⟨h₁,h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_)⟩
  have hℓ : 0 ≤ 1 + Real.log (n/ε) := by linarith
  rw [show 64 * (nnz A:ℝ) * (8801*κ*(1 + Real.log (n/ε))) =
    (64*8801)*(1 + Real.log (n/ε))*((nnz A:ℝ)*κ) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hℓ) (by positivity)

#print axioms holden_uniform
#print axioms fallback

end KE01.Baseline
