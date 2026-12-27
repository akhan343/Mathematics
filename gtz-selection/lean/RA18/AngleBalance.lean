module
public import RA18.AngleMinimum
@[expose] public section

/-! Directional derivatives of the logarithmic potential give a
balanced transform when every atom is light. -/
noncomputable section
open Finset Complex Filter Topology
open scoped ComplexConjugate
namespace RA18.Angle.Circle

theorem dsq (z h : ℂ) :
    HasDerivAt (fun t : ℝ => normSq (z + t*h)) (2*dp z h) 0 := by
  have hu (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t*b) b 0 := by
    simpa using (((hasDerivAt_id' (x := (0:ℝ))).mul_const b).const_add a)
  have hr := hu z.re h.re
  have hi := hu z.im h.im
  have ht := (hr.mul hr).add (hi.mul hi)
  simp only [zero_mul,add_zero] at ht
  rw [show 2*dp z h = h.re*z.re+z.re*h.re+(h.im*z.im+z.im*h.im) by unfold dp; ring]
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
    zero_mul,sub_zero,add_zero]
  exact ht

theorem dp_transform (a z h : ℂ) (ha : normSq a < 1) (hz : normSq z = 1) :
    dp (transform a z) h =
      (1-normSq a)/normSq (z-a) * dp (z-a) h - dp a h := by
  rw [eq_sub_iff_add_eq]
  have he := congrArg (fun v => dp v h) (transform_eq ha hz)
  simp only [dp,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im] at he ⊢
  linear_combination he

theorem dlog (a z h : ℂ) (ha : normSq a < 1) (hz : normSq z = 1) :
    HasDerivAt (fun t : ℝ => Real.log (normSq (z-(a+t*h))) -
      Real.log (1-normSq (a+t*h))) ((-2/(1-normSq a))*dp (transform a z) h) 0 := by
  have he : HasDerivAt (fun t : ℝ => normSq (z-(a+t*h))) (-2*dp (z-a) h) 0 := by
    have he' (t : ℝ) : z-(a+t*h) = z-a+t*(-h) := by ring
    simp_rw [he']
    rw [show -2*dp (z-a) h = 2*dp (z-a) (-h) by simp [dp]; ring]
    exact dsq _ _
  have h₁ := he.log (by simpa using separate ha hz)
  have h₂ := ((dsq a h).const_sub 1).log (by simpa using (sub_pos.mpr ha).ne')
  have hh := h₁.sub h₂
  simp only [ofReal_zero,zero_mul,add_zero] at hh
  rw [dp_transform _ _ _ ha hz]
  have hd := separate ha hz
  have hd' := (sub_pos.mpr ha).ne'
  convert hh using 1
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

theorem cost_deriv (g : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, normSq (z i) = 1) (a h : ℂ)
    (ha : normSq a < 1) :
    HasDerivAt (fun t : ℝ => cost g z (a+t*h))
      ((-2/(1-normSq a)) * dp (mean g (fun i => transform a (z i))) h) 0 := by
  have hc (t : ℝ) : cost g z (a+t*h) =
      ∑ i, g i * (Real.log (normSq (z i-(a+t*h))) -
        Real.log (1-normSq (a+t*h))) := by
    simp only [cost,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  have he : (-2/(1-normSq a)) * dp (mean g (fun i => transform a (z i))) h =
      ∑ i, g i * ((-2/(1-normSq a)) * dp (transform a (z i)) h) := by
    simp only [mean,dp,re_sum,im_sum,mul_re,mul_im,ofReal_re,ofReal_im,
      Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [hc]
  rw [he]
  exact HasDerivAt.fun_sum fun i _ => (dlog a (z i) h ha (hz i)).const_mul (g i)

theorem balance (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (z : ι → ℂ) (hz : ∀ i, normSq (z i) = 1)
    (hm : ∀ a : ℂ, normSq a = 1 → 2*mass g z a < ∑ i, g i) :
    ∃ a : ℂ, normSq a < 1 ∧ mean g (fun i => transform a (z i)) = 0 := by
  obtain ⟨a,ha,hmin⟩ := cost_min g hg z hz hm
  let h := mean g (fun i => transform a (z i))
  have ht : ContinuousAt (fun t : ℝ => normSq (a+t*h)) 0 := by fun_prop
  have hu : IsLocalMin (fun t : ℝ => cost g z (a+t*h)) 0 := by
    filter_upwards [ht.tendsto.eventually_lt_const
      (show normSq (a+((0:ℝ):ℂ)*h) < 1 by simpa)] with b hb
    simpa only [ofReal_zero,zero_mul,add_zero] using hmin _ hb
  have he : (-2/(1-normSq a)) * dp h h = 0 :=
    hu.hasDerivAt_eq_zero (cost_deriv g z hz a h ha)
  rw [dp_self] at he
  exact ⟨a,ha,normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (div_ne_zero (by norm_num) (sub_pos.mpr ha).ne'))⟩

#print axioms balance
end RA18.Angle.Circle
