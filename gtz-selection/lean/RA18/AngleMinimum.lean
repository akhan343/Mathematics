module
public import RA18.AngleCost
@[expose] public section

/-! Compactness of a nonempty sublevel and identities for the
Möbius transform at an interior point. -/
noncomputable section
open Finset Complex Filter Topology
open scoped ComplexConjugate
namespace RA18.Angle.Circle

theorem cost_min {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (z : ι → ℂ) (hz : ∀ i, normSq (z i) = 1)
    (hm : ∀ a : ℂ, normSq a = 1 → 2*mass g z a < ∑ i, g i) :
    ∃ a : ℂ, normSq a < 1 ∧ ∀ b : ℂ, normSq b < 1 → cost g z a ≤ cost g z b := by
  let K := {a : ℂ | normSq a < 1 ∧ cost g z a ≤ 0}
  have hclosed : IsClosed K := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro a ha
    change ¬ (normSq a < 1 ∧ cost g z a ≤ 0) at ha
    rcases lt_trichotomy (normSq a) 1 with hh|hh|hh
    · have hc := (cost_cont g z hz a hh).tendsto
      have ht : 0 < cost g z a := lt_of_not_ge (fun he => ha ⟨hh,he⟩)
      filter_upwards [hc.eventually_const_lt ht] with b hb
      exact fun he => hb.not_ge he.2
    · filter_upwards [boundary g hg z a hh (hm a hh)] with b hb
      exact fun he => (hb he.1).not_ge he.2
    filter_upwards [continuous_normSq.continuousAt.tendsto.eventually_const_lt hh] with b hb
    exact fun he => hb.not_ge he.1.le
  have hcompact : IsCompact K := by
    apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset hclosed
    intro a ha
    have h := ha.1
    rw [normSq_eq_norm_sq] at h
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith only [h]
  have hn : K.Nonempty := ⟨0,by simp [K,cost,hz]⟩
  obtain ⟨a,ha,hmin⟩ := hcompact.exists_isMinOn hn
    (show ContinuousOn (cost g z) K from fun b hb =>
      (cost_cont g z hz b hb.1).continuousWithinAt)
  refine ⟨a,ha.1,fun b hb => ?_⟩
  by_cases h : cost g z b ≤ 0
  · exact hmin ⟨hb,h⟩
  exact ha.2.trans (le_of_not_ge h)

def transform (a z : ℂ) := (z-a)/(1-conj a*z)

theorem mob_denom {z : ℂ} (hz : normSq z = 1) (a : ℂ) :
    1-conj a*z = z * conj (z-a) := by
  rw [map_sub,mul_sub,mul_conj,hz,ofReal_one,mul_comm z]

theorem mob_ne {a z : ℂ} (ha : normSq a < 1) (hz : normSq z = 1) :
    1-conj a*z ≠ 0 := by
  have h : normSq (1-conj a*z) ≠ 0 := by
    rw [mob_denom hz,map_mul,normSq_conj,hz,one_mul]
    exact separate ha hz
  exact fun he => h (by rw [he,map_zero])

theorem transform_unit {a z : ℂ} (ha : normSq a < 1) (hz : normSq z = 1) :
    normSq (transform a z) = 1 := by
  rw [transform,map_div₀,mob_denom hz,map_mul,hz,one_mul,normSq_conj,
    div_self (separate ha hz)]

theorem transform_mob {a z : ℂ} (ha : normSq a < 1) (hz : normSq z = 1) :
    Mob a z (transform a z) := by
  unfold Mob transform
  have hn := mob_ne ha hz
  linear_combination div_mul_cancel₀ (z-a) hn

theorem transform_eq {a z : ℂ} (ha : normSq a < 1) (hz : normSq z = 1) :
    transform a z + a = (((1-normSq a)/normSq (z-a):ℝ):ℂ)*(z-a) := by
  have hn := mob_ne ha hz
  have h' : (normSq (z-a):ℂ) ≠ 0 := ofReal_ne_zero.mpr (separate ha hz)
  rw [transform,ofReal_div,ofReal_sub,ofReal_one]
  rw [div_mul_eq_mul_div,eq_div_iff h']
  apply mul_right_cancel₀ hn
  rw [mul_right_comm,add_mul,div_mul_cancel₀ _ hn,mob_denom hz,← mul_conj,← mul_conj]
  have he : z*conj z = 1 := by rw [mul_conj,hz,ofReal_one]
  simp only [map_sub]
  linear_combination a*(z-a)*(conj z-conj a)*he

#print axioms cost_min
#print axioms transform_eq
end RA18.Angle.Circle
