module
public import SP03.PlaneRoots
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! An integral Hahn expansion of a rational function removes its apparent pole at zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


open Polynomial Filter Topology
open scoped NNReal
attribute [local instance 2000] HahnSeries.instAlgebra

theorem eval_over (a : Polynomial ℂ) :
    ∃ x : integral, x.val=aeval parameter a ∧ reduction x=a.eval 0 := by
  have k : parameter ∈ integral := by
    apply (band_iff (k:=0)).mpr
    intro q h
    apply band_iff.mp p_mem
    norm_num at h ⊢
    exact h.trans zero_lt_one
  let t : integral := ⟨parameter,k⟩
  have b : reduction t=0 := by
    change (HahnSeries.single (1:ℚ) (1:ℂ)).coeff 0=0
    simp
  induction a using Polynomial.induction_on with
  | C c =>
    refine ⟨constants c,?_,?_⟩
    · rw [aeval_C]
      have h : (algebraMap ℂ (HahnSeries ℚ ℂ)) c = HahnSeries.single 0 c := by rfl
      exact h.symm
    change (HahnSeries.single (0:ℚ) c).coeff 0=_
    simp
  | add p q hp hq =>
    obtain ⟨x,r,s⟩ := hp
    obtain ⟨y,u,v⟩ := hq
    exact ⟨x+y,by simp [r,u],by simp [s,v]⟩
  | monomial n c ih =>
    obtain ⟨x,r,s⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨x*t,?_,?_⟩
    · rw [Subring.coe_mul,r,map_mul _ _ X,aeval_X]
    rw [map_mul,b,eval_mul,eval_X,mul_zero,mul_zero]

theorem cancel_Hahn {x : F} (hx : x∈integral) (a b : Polynomial ℂ) (ne : b≠0)
    (h : aeval parameter a=x*aeval parameter b) :
    ∃ p q : Polynomial ℂ, q.eval 0≠0 ∧
      ∀ t : ℂ, b.eval t≠0 → a.eval t/b.eval t=p.eval t/q.eval t := by
  by_cases t : b.eval 0=0
  · have z : a.eval 0=0 := by
      obtain ⟨u,r,s⟩ := eval_over a
      obtain ⟨v,l,w⟩ := eval_over b
      have e : u=⟨x,hx⟩*v := Subtype.ext (r.trans (h.trans (by rw [Subring.coe_mul,l])))
      rw [← s,e,map_mul,w,t,mul_zero]
    obtain ⟨p,r⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero a).trans z)
    obtain ⟨q,s⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero b).trans t)
    have m : q≠0 := fun e => ne (by rw [s,e,mul_zero])
    rw [r,s,map_mul,map_mul,aeval_X,mul_left_comm x] at h
    obtain ⟨c,d,u,v⟩ := cancel_Hahn hx p q m (mul_left_cancel₀ nonzero h)
    refine ⟨c,d,u,fun t l => ?_⟩
    rw [s,eval_mul,eval_X] at l
    obtain ⟨l,w⟩ := mul_ne_zero_iff.mp l
    rw [r,s,eval_mul,eval_mul,eval_X,mul_div_mul_left _ _ l,v t w]
  exact ⟨a,b,t,fun _ _ => rfl⟩
termination_by b.natDegree
decreasing_by rw [s,natDegree_X_mul m]; omega

theorem local_bound {x : F} (hx : x∈integral) (a b : Polynomial ℂ) (ne : b≠0)
    (h : aeval parameter a=x*aeval parameter b) :
    ∃ M : ℝ≥0, ∀ᶠ t in 𝓝 (0:ℂ), b.eval t≠0 → ‖a.eval t/b.eval t‖₊≤M := by
  obtain ⟨p,q,k,e⟩ := cancel_Hahn hx a b ne h
  have c : ContinuousAt (fun t => ‖p.eval t/q.eval t‖₊) (0:ℂ) :=
    (p.continuous.continuousAt.div q.continuous.continuousAt k).nnNorm
  refine ⟨‖p.eval 0/q.eval 0‖₊+1,?_⟩
  filter_upwards [c.eventually (gt_mem_nhds (lt_add_one _))] with t r l
  rw [e t l]
  exact le_of_lt r

end Pole

end SP03.Series.Gauge.Plane
end

