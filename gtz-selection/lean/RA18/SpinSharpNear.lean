module
public import RA18.SpinSharpMoment
public import RA18.SpinBarrier
@[expose] public section
/-! In the near-isotropic range the icosahedral polynomial is minimal. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
open Blend (loss tilt delta)
open Icosa (f)
set_option maxHeartbeats 3000000

private lemma gradient (x u L s : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 3/100) (hl : 0 ≤ L)
    (hs : 9/10 ≤ s) (hs' : s ≤ 911/1000) :
    1/10 ≤ grad s (7/2) 2 x (u/6) L := by
  have h₁ : 0 ≤ s := by linarith
  have h₂ : s ≤ 1 := by linarith
  have h₃ : 0 ≤ s*u := mul_nonneg h₁ hu
  have h₄ : s*u ≤ 3/100 := by nlinarith only [hu',mul_le_mul_of_nonneg_right h₂ hu]
  have h₅ : s^2*u*x ≤ 3/100 := by
    calc
      _ ≤ 1^2*u*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₂ 2) hu)
          hx' hx (by positivity)
      _ ≤ _ := by simpa
  have h₆ : s*x ≤ 911/1000 := by nlinarith only [hs',mul_le_mul_of_nonneg_left hx' h₁]
  have h₇ : remQ s (7/2) 0 x (u/6) L ≤ 3 := by
    unfold remQ
    linarith only [mul_nonneg h₃ hl,h₄,h₅,pow_le_pow_left₀ h₃ h₄ 2]
  unfold grad slope c0
  linarith only [h₇,h₃,h₄,h₆]

private def alpha (m r s : ℝ) := m*r^2/3 - 9*r*m/5 + 17*m^2*s/20 +
  19*m*s^2/20 - 3*m*s - 72*m/25 + 3*s^2 - 18*s + 108/5

private def beta (m s : ℝ) :=
  s*(9-3*s + (3-39*s/20)*m-(9*s/40+3/4)*m^2)

private def zeta (m s : ℝ) :=
  s^2*(1+m+m^2/4-m^3/54)

private lemma alpha_lower (m L s : ℝ) (hm : 0 ≤ m) (hl : m ≤ L)
    (hs : 9/10 ≤ s) (hs' : s ≤ 911/1000) :
    3/2 ≤ alpha m (L-6/5) s + 10*(L-6/5)^2 := by
  let r := L-6/5
  have hl₀ := hm.trans hl
  have h₁ : 0 ≤ 3+9*r/5-(3/4)*(L+m) := by unfold r; linarith only [hl₀,hl]
  have h₃ : (9/10:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by norm_num) hs 2
  have h₄ : 15/2-49*m/10+3*m^2/4-9*r*m/5 ≤ alpha m r s := by
    unfold alpha
    linarith only [hs',h₃,hm,mul_nonneg hm (sq_nonneg r),
      mul_le_mul_of_nonneg_right hs (sq_nonneg m),sq_nonneg m,
      mul_le_mul_of_nonneg_left h₃ hm,mul_le_mul_of_nonneg_left hs' hm]
  have h₅ : 15/2-49*L/10+3*L^2/4-9*r*L/5 ≤ 15/2-49*m/10+3*m^2/4-9*r*m/5 := by
    linarith only [hl,mul_nonneg h₁ (sub_nonneg.mpr hl)]
  have h₆ : 3/2 ≤ 15/2-49*L/10+3*L^2/4-9*r*L/5 + 10*r^2 := by
    unfold r
    linarith only [sq_nonneg (895*L-1337)]
  change 3/2 ≤ alpha m r s + 10*r^2
  linarith only [h₄,h₅,h₆]

private lemma beta_nonneg (m s : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 3)
    (hs : 9/10 ≤ s) (hs' : s ≤ 911/1000) :
    0 ≤ beta m s ∧ 0 ≤ zeta m s := by
  have h : 0 ≤ s := by linarith
  constructor
  · apply mul_nonneg h
    nlinarith only [hm,hm',hs',mul_le_mul_of_nonneg_left hs' hm,
      mul_le_mul_of_nonneg_left hs' (sq_nonneg m),mul_le_mul_of_nonneg_left hm' hm]
  · apply mul_nonneg (sq_nonneg s)
    linarith only [hm,sq_nonneg m,mul_le_mul_of_nonneg_left hm' (sq_nonneg m)]

private lemma near_expansion (m L s t : ℝ) :
    let x := 1-t
    let y := m*t/6
    base s (7/2) 0 x y m L (L^2) - loss s x y m * (3/40) =
      f s + s*t*(alpha m (L-6/5) s + t*beta m s + t^2*zeta m s) := by
  simp only [base,loA,loss,tilt,delta,f,alpha,beta,zeta,c0]
  ring

private lemma near_scalar (m L N s t V : ℝ) (hm : 0 ≤ m) (hl : m ≤ L) (hl' : L ≤ 3)
    (hn : L^2 ≤ N) (hs : 9/10 ≤ s) (hs' : s ≤ 911/1000)
    (ht : 0 ≤ t) (ht' : t ≤ 1/100) (hv : 0 ≤ V)
    (hv' : 0 < m*t → (L-6/5)^2 ≤ V) :
    let x := 1-t
    let y := m*t/6
    f s + s*t + (1/10-10*s*t)*V ≤ lower s (7/2) 0 2 V x y m L N - loss s x y m * (3/40) := by
  have hm' := hl.trans hl'
  have hs₀ : 0 ≤ s := by linarith
  have hst := mul_nonneg hs₀ ht
  have h₀ : m*t ≤ 3/100 := by
    linarith only [mul_le_mul hm' ht' ht (by norm_num : (0:ℝ) ≤ 3)]
  have h₁ := gradient (1-t) (m*t) L s (by linarith) (by linarith)
    (mul_nonneg hm ht) h₀ (hm.trans hl) hs hs'
  have h₂ := alpha_lower m L s hm hl hs hs'
  have h₃ := beta_nonneg m s hm hm' hs hs'
  have h₄ := near_expansion m L s t
  have h₅ : base s (7/2) 0 (1-t) (m*t/6) m L (L^2) ≤
      base s (7/2) 0 (1-t) (m*t/6) m L N := by
    unfold base loA
    linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg hs₀ (mul_nonneg hm ht))]
  have h₆ : s*t + (1/10-10*s*t)*V ≤ s*t*alpha m (L-6/5) s + V/10 := by
    rcases (mul_nonneg hm ht).eq_or_lt with h|h
    · rcases mul_eq_zero.mp h.symm with hm0|ht0
      · have he : 1 ≤ alpha m (L-6/5) s := by
          rw [hm0]
          unfold alpha
          linarith only [hs',sq_nonneg s]
        linarith only [hv,mul_nonneg hst hv,mul_le_mul_of_nonneg_left he hst]
      rw [ht0]
      linarith only [hv]
    linarith only [hst,mul_le_mul_of_nonneg_left h₂ hst,
      mul_le_mul_of_nonneg_left (hv' h) hst]
  dsimp only [lower]
  linarith only [h₄,h₅,h₆,mul_le_mul_of_nonneg_left h₁ hv,
    mul_nonneg hst (mul_nonneg ht h₃.1),mul_nonneg hst (mul_nonneg (sq_nonneg t) h₃.2)]

private lemma near_corr (C : Mat) (hc : C.IsSymm) (hx : xx C ≤ 1)
    (hu : usq C ≤ 3/100) : corr C ≤ 3/40 := by
  rcases (usq_nn C).eq_or_lt with h|h
  · rw [corr,← h,div_zero]
    norm_num
  have ha : (corr C)^2 ≤ xx C * usq C / 6 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
    rw [← mul_pow,corr_eq,mul_pow]
    unfold xx
    linarith only [mul_le_mul_of_nonneg_left (cubic_sq C hc) (sq_nonneg (mean C))]
  nlinarith only [ha,hu,mul_le_mul_of_nonneg_right hx h.le]

theorem near_tight (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s : ℝ) (hs : 9/10 ≤ s) (hs' : s ≤ 911/1000)
    (hxx : 99/100 ≤ xx C) (hV : var X ≤ 2) :
    f s + s*(1-xx C) + (1/10-10*s*(1-xx C))*var X ≤ objective X C s := by
  have ht := sub_nonneg.mpr hb.xhi
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have h₁ := harmonic X C s (7/2) 0 2 hs₀ hx hc hb hV
  have h₂ := near_scalar _ _ _ _ _ _ hb.mlo hb.mle hb.lhi hb.nlo hs hs' ht
    (by linarith only [hxx]) (var_nonneg _ hx)
    (by rw [hb.ident]; exact Blend.var_lower X C hx hc)
  have hu := usq_nn C
  have hu' : usq C ≤ 3/100 := by
    linarith only [hb.ident,mul_le_mul_of_nonneg_right (hb.mle.trans hb.lhi) ht,hxx]
  have h₃ : 0 ≤ loss s (xx C) (usq C/6) (mm C) := by
    have a : 0 ≤ xx C - 3*(usq C/6) := by linarith only [hxx,hu']
    have b := hb.mlo
    unfold loss tilt
    positivity
  have h₄ := mul_le_mul_of_nonneg_left (near_corr C hc hb.xhi hu') h₃
  simp only [hb.ident,sub_sub_cancel,linear,gradMixed] at h₁ h₂
  linarith only [h₁,h₂,h₄]

theorem near (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s : ℝ) (hs : 9/10 ≤ s) (hs' : s ≤ 911/1000)
    (hxx : 99/100 ≤ xx C) (hV : var X ≤ 2) :
    f s + s*(1-xx C) + var X/200 ≤ objective X C s := by
  have h := near_tight X C hx hc hb s hs hs' hxx hV
  have he : 10*s*(1-xx C) ≤ 19/200 := by
    linarith only [mul_le_mul hs' (show 1-xx C ≤ 1/100 by linarith only [hxx])
      (sub_nonneg.mpr hb.xhi) (by norm_num : (0:ℝ) ≤ 911/1000)]
  linarith only [h,mul_le_mul_of_nonneg_right he (var_nonneg _ hx)]

#print axioms near_tight
#print axioms near
end RA18.Fourth.Spin.Sharp
