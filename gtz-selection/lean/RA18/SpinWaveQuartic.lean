module
public import RA18.Spectral
@[expose] public section
/-! A symmetric quartic on three absolute cosines. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave
set_option maxHeartbeats 2000000

private lemma schur {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ p*(p-q)*(p-r)+q*(q-p)*(q-r)+r*(r-p)*(r-q) := by
  have aux {x y z : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) (hy : z ≤ y) :
      0 ≤ (x-y)^2*(x+y-z)+z*(x-z)*(y-z) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy))
  rcases le_total r p with a|a
  · rcases le_total r q with b|b
    · linarith only [aux hr a b]
    linarith only [aux hq b (b.trans a)]
  rcases le_total p q with b|b
  · linarith only [aux hp a b]
  linarith only [aux hq b (b.trans a)]

private lemma amgm {p q r t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p+q+r ≤ 3*t) : p*q*r ≤ t^3 := by
  have h : 0 ≤ p+q+r := by positivity
  linarith only [pow_le_pow_left₀ h hs 3,
    mul_nonneg h (sq_nonneg (p-q)),mul_nonneg h (sq_nonneg (q-r)),
    mul_nonneg h (sq_nonneg (r-p)),mul_nonneg hp (sq_nonneg (q-r)),
    mul_nonneg hq (sq_nonneg (r-p)),mul_nonneg hr (sq_nonneg (p-q))]

private lemma pos_quad (a b c x : ℝ) (hc : 0 < c) (h : b^2 < 4*c*a) :
    0 < a + b*x + c*x^2 := by
  apply pos_of_mul_pos_right (a := c) _ hc.le
  linarith only [h,sq_nonneg (b+2*c*x)]

private lemma quartic_pos {A B C D u : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (h₁ : B^2 < 2*C*A)
    (h₂ : (3*B+3*D*u/2)^2 < 12*C*(A-D*u^3/2))
    (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 < A + B*(p^2+q^2+r^2) + C*(p^4+q^4+r^4) + D*(p*q*r) := by
  let S := p^2+q^2+r^2
  let t := Real.sqrt (S/3)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t^2 = S/3 := Real.sq_sqrt (by unfold S; positivity)
  have hsv : S = 3*t^2 := by linarith only [ht₂]
  have he : p+q+r ≤ 3*t := by
    unfold S at hsv
    nlinarith only [ht,hsv,sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (r-p)]
  have h : S^2-3*t*(p*q*r) ≤ 2*(p^4+q^4+r^4) := by
    unfold S
    linarith only [mul_nonneg (show 0 ≤ p+q+r by positivity) (schur hp hq hr),
      mul_le_mul_of_nonneg_right he (show 0 ≤ p*q*r by positivity)]
  have h₃ : 0 < A + B*S + C/2*S^2 + (D-3*C*t/2)*(p*q*r) := by
    rcases le_total 0 (D-3*C*t/2) with h₄|h₄
    · exact add_pos_of_pos_of_nonneg
        (pos_quad A B (C/2) S (by positivity) (by linarith only [h₁]))
        (mul_nonneg h₄ (by positivity))
    rw [hsv]
    have h₅ := mul_le_mul_of_nonpos_left (amgm hp hq hr he) h₄
    have h₆ := pos_quad (A-D*u^3/2) (3*B+3*D*u/2) (3*C) (t^2)
      (by positivity) (by linarith only [h₂])
    linarith only [h₅,h₆,mul_nonneg hD
      (mul_nonneg (sq_nonneg (t-u)) (show 0 ≤ t+u/2 by positivity))]
  change 0 < A + B*S + C*(p^4+q^4+r^4) + D*(p*q*r)
  linarith only [h₃,mul_le_mul_of_nonneg_left h hC.le]

theorem quartic {A B C D u : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (h₁ : B^2 < 2*C*A)
    (h₂ : (3*B+3*D*u/2)^2 < 12*C*(A-D*u^3/2))
    (p q r : ℝ) :
    0 < A + B*(p^2+q^2+r^2) + C*(p^4+q^4+r^4) + D*|p*q*r| := by
  simpa only [sq_abs,show (4:ℕ) = 2*2 by rfl,pow_mul,abs_mul] using
    quartic_pos hC hD hu h₁ h₂ |p| |q| |r| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

end RA18.Fourth.Spin.Wave
