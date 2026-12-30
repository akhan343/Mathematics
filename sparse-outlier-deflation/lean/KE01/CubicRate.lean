import KE01.Filtered

/-! # Input-parameter form with one absolute constant and one absolute exponent -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Stack
variable {n k : ℕ} {A : Mat n} {κ ε ω : ℝ}

def cubicExponent := Schedule.logPower (ChainCost.delta (1/3)) + 11 + 200

def cubicConstant :=
  (64 + 4 * Schedule.ceilingCoefficient (1/3) * (10^2000 + 1) + 10^6) *
    13^cubicExponent

theorem cubicConstant_pos : 0 < cubicConstant := by
  have := Schedule.coefficient_nonneg 2000000 (ChainCost.delta (1/3))
  unfold cubicConstant Schedule.ceilingCoefficient
  positivity

private theorem phase_sum {c X H d m : ℝ} {q : ℕ} (hc : 0 ≤ c) (hx : 1 ≤ X)
    (hm : 0 ≤ m) (hd : d ≤ m) (_hh : 0 ≤ H) :
    2 * (2 * c * X^q * (H * X^200 * m + d)) ≤
      4 * c * (H+1) * X^(q+200) * m := by
  have hn := zero_le_one.trans hx
  have he : d ≤ X^200*m := hd.trans (le_mul_of_one_le_left hm (one_le_pow₀ hx))
  calc
    _ ≤ 2 * (2 * c * X^q * (H * X^200 * m + X^200*m)) := by gcongr
    _ = _ := by rw [pow_add]; ring

theorem hybrid_budget (hn : 0 < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    hybridBudget A k κ ε ≤ cubicConstant * (Schedule.logScale A ε)^cubicExponent *
      ((nnz A:ℝ)*κ + (k:ℝ)^3) := by
  let Z := Schedule.logScale A ε
  let X := 13*Z
  let M := (nnz A:ℝ)*κ + (k:ℝ)^3
  let c := Schedule.ceilingCoefficient (1/3)
  let D := 4*c*(10^2000+1)
  have hc : 0 ≤ c := by
    have := Schedule.coefficient_nonneg 2000000 (ChainCost.delta (1/3))
    unfold c Schedule.ceilingCoefficient
    positivity
  have hκ' : 0 ≤ κ := zero_le_one.trans hκ
  have h0 : 0 ≤ M := by unfold M; positivity
  have h1 : 1 ≤ sv A 0 / sv A (n-1) :=
    (one_le_div (sv_pos hn hA)).mpr (sv_mono A (Nat.zero_le _))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ (n:ℝ)/ε := (le_div_iff₀ he).mpr (by linarith)
  have hg : 1 + Real.log (n/ε) ≤ Z := by
    apply add_le_add le_rfl
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) h1) he.le)
  have hℓ := Real.log_nonneg ht
  have hz : 1 ≤ Z := (le_add_of_nonneg_right hℓ).trans hg
  have hz' : Z ≤ X := le_mul_of_one_le_left (zero_le_one.trans hz) (by norm_num)
  have hx := hz.trans hz'
  have hq : X ≤ X^cubicExponent := by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ cubicExponent by unfold cubicExponent; omega)
  have hq' := hx.trans hq
  have hm : (nnz A:ℝ)*κ ≤ M := le_add_of_nonneg_right (by positivity)
  have hN : (nnz A:ℝ) ≤ M := (le_mul_of_one_le_right (by positivity) hκ).trans hm
  have hb : 64*(nnz A:ℝ) ≤ 64*X^cubicExponent*M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hN.trans (le_mul_of_one_le_left h0 hq')) (by norm_num)
  have he₁ : 10^6*(1 + Real.log (n/ε))*((nnz A:ℝ)*κ) ≤ 10^6*X^cubicExponent*M :=
    mul_le_mul (mul_le_mul_of_nonneg_left ((hg.trans hz').trans hq) (by positivity)) hm
      (by positivity) (mul_nonneg (by positivity) (zero_le_one.trans hq'))
  have he₂ : 2*Schedule.globalWork X (1/3) (cubicFund X (nnz A) k κ) k ≤ D*X^cubicExponent*M :=
    phase_sum hc hx h0 (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (add_le_add (add_le_add hb he₂) he₁).trans_eq ?_
  rw [← add_mul,← add_mul,← add_mul,← add_mul]
  change (64 + D + 10^6) * (13*Z)^cubicExponent * M =
    ((64 + D + 10^6) * 13^cubicExponent) * Z^cubicExponent * M
  rw [mul_pow,← mul_assoc]

/-- At every fixed exponent at least three the bound holds without
an additional promise. No multiplication algorithm is needed as a parameter. -/
theorem sparse_filtered (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2)
    (hω : 3 ≤ ω) :
    let r := hybrid b hkn hA hκ htail he he'
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (cubicConstant * (Schedule.logScale A ε)^cubicExponent *
        ((nnz A:ℝ)*κ + (k:ℝ)^ω)) := by
  obtain ⟨ha,hb,hc⟩ := hybrid_checked b hkn hA hκ htail he he'
  refine ⟨ha,hb,hc.mono ((hybrid_budget (by omega) hA hκ he he').trans ?_)⟩
  have h1 : 1 ≤ sv A 0 / sv A (n-1) :=
    (one_le_div (sv_pos (by omega) hA)).mpr (sv_mono A (Nat.zero_le _))
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : 0 ≤ Schedule.logScale A ε :=
    add_nonneg zero_le_one (Real.log_nonneg ((le_div_iff₀ he).mpr
      ((by linarith : 1*ε ≤ 1).trans (one_le_mul_of_one_le_of_one_le hn h1))))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg cubicConstant_pos.le (pow_nonneg h2 _))
  apply add_le_add le_rfl
  by_cases h : k = 0
  · subst k
    simp only [Nat.cast_zero,zero_pow (by decide : 3 ≠ 0)]
    positivity
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    (by simpa using hω)

#print axioms sparse_filtered
end KE01.TracePower
