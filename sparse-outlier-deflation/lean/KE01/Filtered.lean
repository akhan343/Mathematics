import KE01.EarlyCharge
import KE01.EarlyOuter
import KE01.Baseline

/-! # Uniform worst-case bound for the filtered solver -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower
open Power Stack
variable {n j k : ℕ} {A : Mat n} {κ ε : ℝ}

namespace Early.Params
variable (p : Params n)
theorem finish (z : p.Draw) (hw : p.bank.clear z.1) :
    ((p.check z).ops:ℝ) ≤ p.fee := by
  have hv := p.solve_correct.2.1 z.1
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (Schedule.output_spec p.A hv
    (scale n p.l) p.κ p.d.ε p.d.b z.2).2
  have hn := p.H_nn
  have hb : (1:ℝ) ≤ p.B := by exact_mod_cast p.Bgt.le
  have hs : (nnz p.A:ℝ)*p.κ ≤ p.B * p.H := p.H_sparse.trans (le_mul_of_one_le_left hn hb)
  refine hp.trans ((Schedule.output_charge hv p.d.b (scale n p.l) p.positive
    p.hN p.hl p.d.bound hs ?_).trans ?_)
  · rw [← mul_assoc]
    have hu := p.shift 0
    rw [p.start] at hu
    exact (p.raw_work p.T le_rfl z.1 hw hu).trans
      (mul_le_mul_of_nonneg_left p.H_limit (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    change 5 * 10^11 * (p.L:ℝ)^3 * (p.B * p.H) ≤ 10^13*(p.L:ℝ)^3*(p.B:ℝ)^3*p.H
    rw [← mul_assoc]
    have hB : (p.B:ℝ) ≤ (p.B:ℝ)^3 := by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)
    gcongr; norm_num

theorem charge_bound (z : p.Draw) :
    (p.charge z:ℝ) ≤ 2 * Schedule.ceilingWork p.d.X (1/3) p.d.fund p.k := by
  have h : 3*(p.L:ℝ) * p.fee ≤ Schedule.ceilingWork p.d.X (1/3) p.d.fund p.k :=
    Schedule.phase_ceiling (B:=p.B) rfl p.hl (p.d.budget_le p.reached) p.d.fund_nn
  have ht : (p.D.J:ℝ)+1+p.D.T+1+1+p.T+1 ≤ 2*(3*(p.L:ℝ)) := by
    have hj : p.D.J ≤ p.L := p.D.hJ
    have hd : p.D.T ≤ p.L := p.D.Tle
    have hl := p.hL
    have hT := p.Tle
    exact_mod_cast (show p.D.J+1+p.D.T+1+1+p.T+1 ≤ 2*(3*p.L) by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht p.fee_nn)
  rw [charge,Nat.cast_add,add_mul,one_mul]
  refine add_le_add (p.ops_bound p.T le_rfl z.1) ?_
  split
  next hz => exact p.finish z hz
  next => simpa using p.fee_nn
end Early.Params

namespace Input
variable (d : Input n)

theorem filtered_paths (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) :
    (d.filteredLoop hs j hj).Within
      ((⌈d.X⌉₊-(j:ℝ))*(2 * Schedule.ceilingWork d.X (1/3) d.fund d.k)) := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  let C := 2 * Schedule.ceilingWork d.X (1/3) d.fund d.k
  have hc : 0 ≤ C := mul_nonneg (by norm_num)
    (Schedule.ceilingWork_nonneg (zero_le_one.trans d.X_one) d.fund_nn)
  have hstep : (j:ℝ)+1 ≤ ⌈d.X⌉₊ := by
    refine le_trans ?_ ((d.budget_le hj).trans (Nat.le_ceil _))
    exact_mod_cast (show j+1 ≤ budget n j d.ε by unfold budget; omega)
  rw [filteredLoop,Metered.Within]
  intro z
  have ht : (p.charge z:ℝ) ≤ C := p.charge_bound z
  have he : ((⌈d.X⌉₊:ℝ) - ((j+1:ℕ):ℝ))*C ≤ (⌈d.X⌉₊-(j:ℝ))*C - p.charge z := by
    push_cast
    linarith only [ht]
  split
  next h => exact (filtered_paths hs (j+1) (p.proceed z h)).mono he
  next =>
    rw [Metered.Within]
    exact (mul_nonneg (sub_nonneg.mpr (by push_cast; exact hstep)) hc).trans he
termination_by d.limit - j
decreasing_by have hidx : j+1 ≤ d.limit := d.bounded (p.proceed z (by assumption)); omega

theorem filtered_cost (hs : d.κ ≤ d.k) : (d.filteredSolver hs).Within
    (2 * Schedule.globalWork d.X (1/3) d.fund d.k) := by
  have h := d.filtered_paths hs 0 (reached_zero d.A)
  rw [Nat.cast_zero,sub_zero,mul_left_comm] at h
  exact h.mono (mul_le_mul_of_nonneg_left (Schedule.envelope_total d.X_one d.fund_nn)
    (by norm_num))

end Input


/-- A deterministic prefix, represented by a single equally weighted outcome. -/
def pay (m : ℕ) (r : Metered n) : Metered n :=
  .draw Trial.seed.law (by simp [totalMass,History.avg,Trial.seed]) (fun _ => m) (fun _ => r)

theorem pay_safe (m : ℕ) {r : Metered n} {P : Vec n → Prop} (h : r.erase.Safe P) :
    (pay m r).erase.Safe P := fun _ => h

theorem pay_mass (m : ℕ) (r : Metered n) (P : Option (Vec n) → Prop) :
    (pay m r).erase.mass P = r.erase.mass P := by
  simp only [pay,Metered.erase,Run.mass,Run.mean,History.avg,Trial.seed]
  simp

theorem pay_within {s : ℝ} (m : ℕ) {r : Metered n} (h : r.Within s) :
    (pay m r).Within (m+s) := by
  rw [pay,Metered.Within]
  intro z
  rwa [add_sub_cancel_left]

/-- For the iterative branch, even the stopping rule uses just the
physical residual. The second branch pays for the normalizing scan and scales. -/
def hybrid (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    Metered n :=
  if h : (k:ℝ) ≤ κ then
    let y := Baseline.solve A b ε
    pay y.ops (.stop (some y.val))
  else
    let hk : 1 ≤ k := by exact_mod_cast hκ.trans (not_le.mp h).le
    let d := prepare b hk hkn hA hκ htail he he'
    pay (64*nnz A) (d.filteredSolver (not_le.mp h).le)

def hybridBudget (A : Mat n) (k : ℕ) (κ ε : ℝ) :=
  let X := 13 * Schedule.logScale A ε
  (64 * (nnz A:ℝ) + 2 * Schedule.globalWork X (1/3) (cubicFund X (nnz A) k κ) k) +
    10^6 * (1 + Real.log (n/ε)) * ((nnz A:ℝ) * κ)

theorem hybrid_checked (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    let r := hybrid b hkn hA hκ htail he he'
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (hybridBudget A k κ ε) := by
  intro r P
  have hκ' : 0 ≤ κ := zero_le_one.trans hκ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log (n/ε) := Real.log_nonneg
    ((le_div_iff₀ he).mpr (by linarith))
  unfold r hybrid
  split
  next h =>
    obtain ⟨ha,hb⟩ := Baseline.fallback hkn hA hκ h htail he he' b
    let y := Baseline.solve A b ε
    have hc : (Metered.stop (some y.val)).erase.Safe P := by
      intro x hx
      rw [← Option.some.inj hx]
      exact ha
    refine ⟨pay_safe _ hc,?_,?_⟩
    · rw [pay_mass,Run.correct_mass hc]
      norm_num [Metered.erase,Run.mass,Run.mean,Input.flag]
    have hh : (Metered.stop (some y.val)).Within 0 := le_rfl
    refine (pay_within y.ops hh).mono ?_
    rw [add_zero]
    refine hb.trans (le_add_of_nonneg_left ?_)
    have := Schedule.coefficient_nonneg 2000000 (ChainCost.delta (1/3))
    unfold Schedule.globalWork Schedule.ceilingCoefficient cubicFund
    have h1 : 1 ≤ sv A 0 / sv A (n-1) :=
      (one_le_div (sv_pos (by omega) hA)).mpr (sv_mono A (Nat.zero_le _))
    have h2 : 0 ≤ Schedule.logScale A ε := by
      refine add_nonneg zero_le_one (Real.log_nonneg ((le_div_iff₀ he).mpr ?_))
      exact (by linarith : 1*ε ≤ 1).trans (one_le_mul_of_one_le_of_one_le hn' h1)
    positivity
  next h =>
    have hk : 1 ≤ k := by exact_mod_cast hκ.trans (not_le.mp h).le
    let d := prepare b hk hkn hA hκ htail he he'
    have hs : d.κ ≤ d.k := (not_le.mp h).le
    have hn := normalizer_spec hkn hA htail
    have heq : d.Correct = P := funext fun x => propext (scaled_residual A b x hn.1 ε)
    have hN : nnz d.A = nnz A := hn.2.2.2.1
    have hc : sv d.A 0 / sv d.A (n-1) = sv A 0 / sv A (n-1) := hn.2.2.2.2.2
    have hx : d.X = 13 * Schedule.logScale A ε := by
      rw [Input.X, Schedule.logScale, hc]
      rfl
    rw [← heq]
    have hh := d.filtered_success hs
    refine ⟨pay_safe _ hh.1,?_,(pay_within _ (d.filtered_cost hs)).mono ?_⟩
    · rw [pay_mass]
      exact hh.2
    rw [Input.fund,hx,hN,Nat.cast_mul,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (by positivity)

end KE01.TracePower

