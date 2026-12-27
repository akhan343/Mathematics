module
public import RA18.AngleAtom
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

/-! The logarithmic potential for balancing a weighted list on the
circle by a disk automorphism. -/
noncomputable section
open Finset Complex Filter Topology
namespace RA18.Angle.Circle

theorem separate {a z : ℂ} (ha : normSq a < 1) (hz : normSq z = 1) :
    normSq (z-a) ≠ 0 := by
  rw [Ne,normSq_eq_zero,sub_eq_zero]
  exact fun h => ha.ne (h ▸ hz)

theorem log_lower {a b : ℂ} (ha : normSq a = 1) (hb : normSq b < 1) :
    2*Real.log (1-normSq b) ≤ Real.log 4 + Real.log (normSq (a-b)) := by
  have he : ‖a‖ = 1 := by
    rw [normSq_eq_norm_sq] at ha
    nlinarith only [ha,norm_nonneg a]
  have hh : 1 - normSq b ≤ 2*‖a-b‖ := by
    rw [normSq_eq_norm_sq]
    nlinarith only [norm_sub_norm_le a b,he,sq_nonneg (1-‖b‖)]
  have hu : 0 < 1 - normSq b := sub_pos.mpr hb
  have hs : (1-normSq b)^2 ≤ 4 * normSq (a-b) := by
    rw [normSq_eq_norm_sq (a-b)]
    linarith only [pow_le_pow_left₀ hu.le hh 2]
  have h := Real.log_le_log (pow_pos hu 2) hs
  rw [Real.log_pow,Real.log_mul (by norm_num) (separate hb ha)] at h
  simpa using h

variable {ι : Type*} [Fintype ι]

def cost (g : ι → ℝ) (z : ι → ℂ) (a : ℂ) :=
  ∑ i, g i * Real.log (normSq (z i-a)) - (∑ i, g i)*Real.log (1-normSq a)

theorem cost_cont (g : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, normSq (z i) = 1)
    (a : ℂ) (ha : normSq a < 1) : ContinuousAt (cost g z) a := by
  apply ContinuousAt.sub
  · refine tendsto_finsetSum _ fun i _ => ?_
    have h : ContinuousAt (fun b => normSq (z i-b)) a :=
      continuous_normSq.continuousAt.comp (continuousAt_const.sub continuousAt_id)
    exact (continuousAt_const.mul (h.log (separate ha (hz i)))).tendsto
  exact continuousAt_const.mul ((continuousAt_const.sub continuous_normSq.continuousAt).log
    (sub_pos.mpr ha).ne')

theorem boundary (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (z : ι → ℂ) (a : ℂ)
    (ha : normSq a = 1) (hm : 2*mass g z a < ∑ i, g i) :
    ∀ᶠ b in 𝓝 a, normSq b < 1 → 0 < cost g z b := by
  let m := mass g z a
  let G := ∑ i, g i
  have hp : 0 < G - 2*m := sub_pos.mpr hm
  have hn : 0 ≤ m := sum_nonneg fun i _ => by split; exact hg i; exact le_rfl
  let L := fun b : ℂ => ∑ i, if z i = a then 0 else g i * Real.log (normSq (z i-b))
  have he (b : ℂ) : cost g z b =
      L b + m * Real.log (normSq (a-b)) - G * Real.log (1-normSq b) := by
    simp only [cost,L,m,mass,G,Finset.sum_mul,← Finset.sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : z i = a <;> simp [h]
  have hc : ContinuousAt L a := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases h : z i = a
    · simp only [ite_eq_left h]; exact tendsto_const_nhds
    simp only [ite_eq_right h]
    have hh : ContinuousAt (fun b => normSq (z i-b)) a :=
      continuous_normSq.continuousAt.comp (continuousAt_const.sub continuousAt_id)
    have hv : normSq (z i-a) ≠ 0 := by simpa [sub_eq_zero] using h
    exact (continuousAt_const.mul (hh.log hv)).tendsto
  let t := (L a - 1 - m * Real.log 4)/(G-2*m)
  have hv : ContinuousAt (fun b => 1-normSq b) a :=
    continuousAt_const.sub continuous_normSq.continuousAt
  filter_upwards [hc.tendsto.eventually_const_lt (show L a - 1 < L a by linarith),
    hv.tendsto.eventually_lt_const (show 1-normSq a < Real.exp t by
      rw [ha,sub_self]; exact Real.exp_pos _)] with b hL ht
  intro hb
  have hlog := (Real.log_lt_iff_lt_exp (sub_pos.mpr hb)).mpr ht
  unfold t at hlog
  rw [lt_div_iff₀ hp] at hlog
  rw [he]
  linarith only [hL,hlog,mul_le_mul_of_nonneg_left (log_lower ha hb) hn]

#print axioms boundary
end RA18.Angle.Circle
