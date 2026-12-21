module
public import SP03.MergeDegree
public import Mathlib.Topology.Algebra.Polynomial

/-! An analytic characterization of the formal divisibility over the integers. Every constructed denominator is a unit at the origin over the complex numbers. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
open Polynomial Filter Topology

def atC (z : ℂ) := eval₂RingHom (Int.castRingHom ℂ) z
@[simp] theorem atC_X (z : ℂ) : atC z X=z := by simp [atC]
@[simp] theorem atC_C (z : ℂ) (b : ℤ) : atC z (C b)=b := by simp [atC]

theorem continuous_atC (p : ℤ[X]) : Continuous fun z => atC z p :=
  p.continuous_eval₂ _

theorem at_zero {p : ℤ[X]} (a : atC 0 p=0) : X ∣ p := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  simpa [atC,eval₂_at_zero,coeff_zero_eq_eval_zero] using a

theorem denom (f : Form) : atC 0 f.b ≠ 0 := by
  intro h
  obtain ⟨p,e⟩ := at_zero h
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp f.unit
  rw [e,map_mul,ev_X,mul_assoc] at hv
  let : NeZero radix := ⟨by decide⟩
  let : Nontrivial (ZMod radix) := ZMod.nontrivial_iff.mpr (by decide)
  let ρ := ZMod.castHom (show radix ∣ md from dvd_pow_self _ (by decide : 26≠0)) (ZMod radix)
  have g := congrArg ρ hv
  rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul,map_one] at g
  exact zero_ne_one g

def along (p : ℤ[X]) (k : ℕ) (z : ℂ) := atC z p/z^k

theorem vanishing (p : ℤ[X]) (k : ℕ) :
    Tendsto (along p k) (𝓝[≠] 0) (𝓝 0) ↔ X^(k+1) ∣ p := by
  constructor
  · intro h
    induction k generalizing p with
    | zero =>
      rw [zero_add,pow_one]
      apply at_zero
      have u : along p 0=(fun z => atC z p) := by ext; simp [along]
      rw [u] at h
      exact tendsto_nhds_unique ((continuous_atC p).continuousAt.continuousWithinAt) h
    | succ k ih =>
      have c : Tendsto (fun z : ℂ => z^(k+1)) (𝓝[≠] 0) (𝓝 (0^(k+1))) :=
        (continuous_id.pow _).continuousAt.continuousWithinAt
      have d := h.mul c
      rw [zero_mul] at d
      have u : atC 0 p = 0 := by
        apply tendsto_nhds_unique ((continuous_atC p).continuousAt.continuousWithinAt
          (s:={0}ᶜ))
        apply d.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact div_mul_cancel₀ _ (pow_ne_zero _ (show z≠0 from hz))
      obtain ⟨q,rfl⟩ := at_zero u
      rw [pow_succ']
      apply mul_dvd_mul_left
      apply ih
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [along,map_mul,atC_X,pow_succ']
      exact mul_div_mul_left _ _ (show z≠0 from hz)
  · rintro ⟨q,rfl⟩
    have h : Tendsto (fun z : ℂ => z * atC z q) (𝓝[≠] 0) (𝓝 0) := by
      have t : Tendsto (fun z : ℂ => z * atC z q) (𝓝[≠] 0) (𝓝 (0*atC 0 q)) :=
        (continuous_id.mul (continuous_atC q)).continuousAt.continuousWithinAt
      rwa [zero_mul] at t
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [along,map_mul,map_pow,atC_X,pow_succ,mul_assoc]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (show z≠0 from hz))).symm

def unscaled (f : Form) (k : ℕ) (z : ℂ) := atC z f.a / z^k / atC z f.b

theorem leading_iff (f : Form) (k : ℕ) (b : ℤ) :
    Leading f k b ↔ Tendsto (unscaled f k) (𝓝[≠] 0) (𝓝 (b:ℂ)) := by
  rw [Leading,← vanishing]
  have hb : Tendsto (fun z => atC z f.b) (𝓝[≠] 0) (𝓝 (atC 0 f.b)) :=
    (continuous_atC f.b).continuousAt.continuousWithinAt
  have c : along (f.a - C b * X^k * f.b) k =ᶠ[𝓝[≠] 0]
      fun z => (unscaled f k z - b) * atC z f.b := by
    filter_upwards [self_mem_nhdsWithin,hb.eventually_ne (denom f)] with z hz e
    have h : z≠0 := hz
    change atC z f.b ≠ 0 at e
    simp only [along,unscaled,map_sub,map_mul,map_pow,atC_X,atC_C]
    field_simp
  rw [tendsto_congr' c]
  constructor
  · intro h
    have t := (h.div hb (denom f)).add_const (b:ℂ)
    rw [zero_div,zero_add] at t
    apply t.congr'
    filter_upwards [hb.eventually_ne (denom f)] with z hz
    exact (congrArg (· + (b:ℂ)) (mul_div_cancel_right₀ _ hz)).trans (sub_add_cancel _ _)
  · intro h
    simpa using (h.sub_const (b:ℂ)).mul hb

end
end SP03.Merge
