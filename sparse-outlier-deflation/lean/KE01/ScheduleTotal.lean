import KE01.ScheduleWork

/-!
Summing all interior probe and output calls over a reached sequence
of completed ladders. Setup remains an explicit additive input, including
the initial terminal descent. No spectral correctness or expected-cost
premise is used for the application counts.
-/

noncomputable section
open Finset KE01.Recursive KE01.Power
namespace KE01.Schedule

variable {n k j J : ℕ} {A : Mat n} {ε κ η ω X Y : ℝ} {p : Ladder n}

def Ready (A : Mat n) (p : Ladder n) (k j : ℕ) (ε : ℝ) : Prop :=
  let L := budget n j ε
  let B := base 2000000 L
  let R := rounded n (nnz A) k
  let T := depth B R
  SparseRows A p T ∧ Caps B R T L (nnz A) k (p.width T)

def trialCalls (A : Mat n) (p : Ladder n) (k j : ℕ) (κ ε : ℝ) (b : Vec n) :=
  let L := budget n j ε
  let B := base 2000000 L
  let R := rounded n (nnz A) k
  let T := depth B R
  calls A p B R T L (scale n j) κ b

/-- Either the uniform estimate or an admissible exponent in the restricted regime. -/
def Fits (N k : ℕ) (κ η Y : ℝ) : Prop :=
  κ * ((N:ℝ) + (k:ℝ)^(7/3+η)) ≤ Y ∨
    ∃ ω : ℝ, κ ≤ (k:ℝ)^(ω-7/3-η) ∧ (N:ℝ)*κ + (k:ℝ)^ω ≤ Y

theorem Fits.sparse {N : ℕ} (h : Fits N k κ η Y) (hκ : 1 ≤ κ) :
    (N:ℝ)*κ ≤ Y := by
  rcases h with h|⟨ω,_,h⟩
  · rw [mul_add, mul_comm κ] at h
    exact (le_add_of_nonneg_right (by positivity)).trans h
  · exact (le_add_of_nonneg_right (by positivity)).trans h

def workCoefficient (δ : ℝ) : ℝ :=
  10^12 * (4 * (2000000:ℝ)^2)^2 * (coefficient 2000000 δ + 1)

theorem workCoefficient_nonneg (δ : ℝ) : 0 ≤ workCoefficient δ := by
  have := coefficient_nonneg 2000000 δ
  unfold workCoefficient
  positivity

/-- All raw suffix applications are paid through the actual Ladder.edges
theorem. No arbitrary edge or terminal work inequality remains. -/
theorem trial_call_bound (b : Vec n) (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (hy : Fits (nnz A) k κ η Y) (hx : (budget n j ε:ℝ) ≤ X)
    (hp : Ready A p k j ε) :
    (trialCalls A p k j κ ε b:ℝ) ≤ workCoefficient (ChainCost.delta η) *
      X^(logPower (ChainCost.delta η)+7) * Y := by
  let L := budget n j ε
  let B := base 2000000 L
  let R := rounded n (nnz A) k
  let T := depth B R
  let u := baseShift (scale n j) κ
  let δ := ChainCost.delta η
  let c := coefficient 2000000 δ
  let q := logPower δ
  let H := (c+1)*X^q*Y
  have hn : 1 ≤ n := by omega
  have hN := Cubic.dim_le_nnz hA
  obtain ⟨hl,hd,_⟩ := budget_spec hn j he he'
  have hc : 2 ≤ 2000000 := by decide
  obtain ⟨h4,hb,hb'⟩ := base_spec hc hl
  have hr : 1 ≤ R := (rounded_gt_one hk hkn hN).le
  have ht : T ≤ L := depth_le h4 (rounded_le hk hd)
  have hs := scale_pos hn j
  have hu : 0 < u := hs.trans_le (le_baseShift hs hκ)
  obtain ⟨hsp, hcap⟩ := hp
  have hB : 1 < B := lt_of_lt_of_le (by decide) h4
  have hedge := p.edges hB hr hu hl hb T
  have hκ' : 0 ≤ κ := by linarith
  have hx' : (1:ℝ) ≤ X := (show (1:ℝ) ≤ L by exact_mod_cast hl).trans hx
  have hx₀ : 0 ≤ X := by linarith
  have hc₀ : 0 ≤ c := coefficient_nonneg 2000000 δ
  have hy₀ : 0 ≤ Y := (mul_nonneg (Nat.cast_nonneg _) hκ').trans (hy.sparse hκ)
  have hY : Y ≤ H := le_mul_of_one_le_left hy₀
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hx'))
  have hH : 0 ≤ H := hy₀.trans hY
  have hh : c*(L:ℝ)^q*Y ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
      (pow_le_pow_left₀ (by positivity) hx _) (by positivity) (by positivity)) hy₀
  have bound (i : ℕ) (hi : i ≤ T) :
      κ * ((p.time B R T L u i:ℝ) + p.width T i) ≤ H := by
    refine le_trans ?_ hh
    rcases hy with hy|⟨ω,hreg,hy⟩
    · refine (scheduled_uniform hk hkn hN hc hl hd hκ' hη rfl rfl rfl
        hcap hedge hi).trans ?_
      exact mul_le_mul_of_nonneg_left hy (mul_nonneg hc₀ (by positivity))
    · refine (scheduled_regime hk hkn hN hc hl hd hκ' hη hreg rfl rfl rfl
        hcap hedge hi).trans ?_
      exact mul_le_mul_of_nonneg_left hy (mul_nonneg hc₀ (by positivity))
  have hbase : (B:ℝ) ≤ 4*(2000000*X)^2 := by
    have h0 : (B:ℝ) ≤ 4*(2000000*(L:ℝ))^2 := by exact_mod_cast hb'.le
    exact h0.trans (by gcongr)
  refine (calls_charge b hsp hn hN hl hb hB.le hr hs hκ ht
      ((hy.sparse hκ).trans hY) bound).trans ?_
  calc
    _ ≤ 10^12 * X^3 * (4*(2000000*X)^2)^2 * H := by gcongr
    _ = _ := by
      change _ = workCoefficient δ * X^(q+7) * Y
      unfold workCoefficient H c
      rw [pow_add X q]
      ring

def totalCalls (A : Mat n) (p : ℕ → Ladder n) (setup : ℕ → ℕ)
    (k J : ℕ) (κ ε : ℝ) (b : Vec n) :=
  ∑ j ∈ range (J+1), (setup j + trialCalls A (p j) k j κ ε b)

/-- Every reached trial, with all prescribed interior probes, all power
starts and a final solve. Uncounted setup is retained on both sides. -/
theorem total_calls_bound (p : ℕ → Ladder n) (setup : ℕ → ℕ) (b : Vec n)
    (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det) (h : Normalized A)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (htail : sv A k ≤ κ * sv A (n-1)) (hJ : Reached A J)
    (hy : Fits (nnz A) k κ η Y) (hp : ∀ j ≤ J, Ready A (p j) k j ε) :
    (totalCalls A p setup k J κ ε b:ℝ) ≤ (∑ j ∈ range (J+1), (setup j:ℝ)) +
      workCoefficient (ChainCost.delta η) *
        (13*logScale A ε)^(logPower (ChainCost.delta η)+8) * Y := by
  let X := 13*logScale A ε
  let q := logPower (ChainCost.delta η)
  let c := workCoefficient (ChainCost.delta η)
  have hx (j) (hj : j ≤ J) : (budget n j ε:ℝ) ≤ X :=
    budget_log hkn hA h htail (fun i hi => hJ i (lt_of_lt_of_le hi hj)) he he'
  have hX : ((J+1:ℕ):ℝ) ≤ X := (Nat.cast_le.mpr
    (show J+1 ≤ budget n J ε by unfold budget; omega)).trans (hx J le_rfl)
  have hx₀ : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  have hc : 0 ≤ c := workCoefficient_nonneg _
  have hy₀ : 0 ≤ Y := (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ κ)).trans (hy.sparse hκ)
  have hb (j) (hj : j ∈ range (J+1)) :
      (trialCalls A (p j) k j κ ε b:ℝ) ≤ c * X^(q+7) * Y := by
    have hl : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
    exact trial_call_bound b hk hkn hA he he' hκ hη hy (hx j hl) (hp j hl)
  unfold totalCalls
  rw [sum_add_distrib, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  apply add_le_add le_rfl
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans ?_
  change X * (c * X^(q+7) * Y) ≤ c * X^(q+8) * Y
  rw [show q+8 = (q+7)+1 by omega, pow_succ X (q+7)]
  exact le_of_eq (by ring)

/-- Normalize any input and apply the full trial sum in the KE-01 regime.
This theorem concerns arithmetic charged by totalCalls, without sampling
or solution-correctness claims. -/
theorem input_calls (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (he : 0 < ε) (he' : ε < 1/2) (hκ : 1 ≤ κ) (hη : 0 < η)
    (htail : sv A k ≤ κ * sv A (n-1)) (hreg : κ ≤ (k:ℝ)^(ω-7/3-η)) :
    ∃ a b, let c := |A a b|⁻¹
           0 < c ∧ Normalized (c • A) ∧ nnz (c • A) = nnz A ∧
           ∀ (p : ℕ → Ladder n) (setup : ℕ → ℕ) (y : Vec n) (J : ℕ),
             Reached (c • A) J → (∀ j ≤ J, Ready (c • A) (p j) k j ε) →
             (totalCalls (c • A) p setup k J κ ε (c • y):ℝ) ≤
               (∑ j ∈ range (J+1), (setup j:ℝ)) +
               workCoefficient (ChainCost.delta η) *
                 (13*logScale A ε)^(logPower (ChainCost.delta η)+8) *
                   ((nnz A:ℝ)*κ + (k:ℝ)^ω) := by
  obtain ⟨a,b,hc,hn,hdet,hsize,hsv,hcond⟩ := normalize hkn hA htail
  refine ⟨a,b,hc,hn,hsize,?_⟩
  intro p setup y J hj hready
  have h := total_calls_bound p setup (|A a b|⁻¹ • y) hk hkn hdet hn he he' hκ hη hsv hj
    (Or.inr ⟨ω, hreg, le_rfl⟩) hready
  unfold logScale at h
  rw [hsize, hcond] at h
  exact h

end KE01.Schedule
