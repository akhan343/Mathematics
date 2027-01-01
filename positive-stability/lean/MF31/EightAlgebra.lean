module
public import MF31.Phase

/-! Scalar obstruction to a positive-real-axis crossing in degree eight. -/
@[expose] public section
namespace MF31.Conditional.Octave
noncomputable section
variable {a b c d e f g h k : ℝ}

private theorem local_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk : 0 < k) (h1 : 2*b*k < a^2) (h2 : 2*a*c < b^2+2*d*k)
    (h3 : 2*a*d ≤ b*c) : 3*c*k < a*b ∧ 6*d*k < b^2 := by
  have h : 3*c*k < a*b := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [mul_lt_mul_of_pos_right h1 hc,mul_lt_mul_of_pos_left h2 ha,
      mul_le_mul_of_nonneg_right h3 hk.le]
  refine ⟨h,?_⟩
  apply (mul_lt_mul_iff_right₀ ha).mp
  linarith only [mul_lt_mul_of_pos_left h hb,mul_le_mul_of_nonneg_right h3 hk.le]

private theorem small (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hd : 0 < d) (hh : 0 < h)
    (_hk : 0 < k) (hg : 0 < g) (hag : a ≤ g)
    (hd1 : 2*a*d ≤ b*c) (hd2 : 2*g*d ≤ f*e)
    (hc : c ≤ 2*a+g) (he : e ≤ a+2*g)
    (hk' : b+f < d+k) (hh' : b+f < d+h)
    (hd' : 6*d*k < b^2) : 2*d < h ∧ 2*d < k ∧ 2*b*f < h*k := by
  have h₁ : 2*a*d ≤ b*(2*a+g) := hd1.trans (mul_le_mul_of_nonneg_left hc hb.le)
  have h₂ : 2*g*d ≤ f*(a+2*g) := hd2.trans (mul_le_mul_of_nonneg_left he hf.le)
  have h₃ : 2*d ≤ b+2*f := by
    apply (mul_le_mul_iff_right₀ (show 0 < a+2*g by positivity)).mp
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hag hb.le]
  have h₄ : 3*d < b := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [hd',mul_lt_mul_of_pos_left hk' hd,mul_le_mul_of_nonneg_left h₃ hd.le]
  have h₅ : 2*b+3*f < 3*h := by linarith
  have h₆ : 2*b+3*f < 3*k := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  have hm := mul_lt_mul_of_pos_right h₅ (show 0 < 2*b+3*f by positivity)
  have hm' := mul_lt_mul_of_pos_left h₆ hh
  linarith only [hm,hm',sq_nonneg (2*b-3*f),mul_pos hb hf]

private theorem across (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hd : 0 < d) (hh : 0 < h) (_hk : 0 < k)
    (hd' : 2*b*d+2*f*k < c^2+2*a*e)
    (he : 3*e*h < g*f) (hag : a*g < 2*h*k) (hf : 0 < f) :
    2*f*k < 3*c^2 := by
  have hm : 3*a*e < 2*f*k := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    linarith only [mul_lt_mul_of_pos_left he ha,mul_lt_mul_of_pos_right hag hf]
  linarith only [hm,hd',mul_pos hb hd]

theorem impossible (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hk : 0 < k)
    (h1 : 2*b*k < a^2) (h2 : 2*a*c < b^2+2*d*k)
    (h3 : 2*b*d+2*f*k < c^2+2*a*e)
    (h4 : 2*c*e+2*a*g < d^2+2*b*f+2*h*k)
    (h5 : 2*f*d+2*b*h < e^2+2*g*c)
    (h6 : 2*g*e < f^2+2*d*h) (h7 : 2*f*h < g^2)
    (hd1 : 2*a*d ≤ b*c) (hd2 : 2*g*d ≤ f*e)
    (hc' : c ≤ 2*a+g) (he' : e ≤ a+2*g)
    (hk' : b+f < d+k) (hh' : b+f < d+h) : False := by
  obtain ⟨h₁,h₁'⟩ := local_bound ha hb hc hk h1 h2 hd1
  obtain ⟨h₂,h₂'⟩ := local_bound hg hf he hh h7 h6 hd2
  have hs : 2*d < h ∧ 2*d < k ∧ 2*b*f < h*k := by
    rcases le_total a g with hl|hl
    · exact small ha hb hf hd hh hk hg hl hd1 hd2 hc' he' hk' hh' h₁'
    obtain ⟨s₁,s₂,s₃⟩ := small hg hf hb hd hk hh ha hl hd2 hd1 (by linarith) (by linarith)
      (by linarith) (by linarith) h₂'
    exact ⟨s₂,s₁,by linarith⟩
  have hag : a*g < 2*h*k := by
    linarith only [h4,hs.2.2,mul_pos hc he,mul_pos hh hk,
      mul_lt_mul_of_pos_left hs.1 hd,mul_lt_mul_of_pos_right hs.2.1 hh]
  have h₃ := across ha hb hc hd hh hk h3 h₂ hag hf
  have h₄ := across hg hf he hd hk hh h5 h₁ (by linarith) hb
  have h₅ : 9*c*e < 2*b*f := by
    apply (mul_lt_mul_iff_right₀ (mul_pos hh hk)).mp
    linarith only [mul_lt_mul_of_pos_left h₂ (show 0 < 3*c*k by positivity),
      mul_lt_mul_of_pos_right h₁ (mul_pos hf hg),mul_lt_mul_of_pos_left hag (mul_pos hb hf)]
  have h₆ := mul_lt_mul_of_pos_left h₃ (show 0 < 2*b*h by positivity)
  have h₇ := mul_lt_mul_of_pos_right h₄ (show 0 < 3*c^2 by positivity)
  have h₈ := mul_lt_mul_of_pos_left h₅ (mul_pos hc he)
  have h₉ := mul_lt_mul_of_pos_right h₅ (mul_pos hb hf)
  linarith only [h₆,h₇,h₈,h₉,mul_lt_mul_of_pos_left hs.2.2 (mul_pos hb hf),
    mul_pos (mul_pos hb hf) (mul_pos hh hk)]

end
end MF31.Conditional.Octave
#print axioms MF31.Conditional.Octave.impossible
