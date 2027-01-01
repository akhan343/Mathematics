module
public import MF31.ArcIntegral

/-! # Circle moments for a balanced family -/
@[expose] public section
namespace MF31.Arc
open Real
noncomputable section

def Envelope (s B : ℝ) : Prop :=
  ∃ L K M N P Q : ℝ, L ≤ 0 ∧ M ≤ 0 ∧ N ≤ 0 ∧ P ≤ 0 ∧ 0 ≤ Q ∧
   ∀ x v : ℝ, -1 ≤ x → x ≤ 1 → v ≤ 1 → (x ≤ v ∨ x = 1) →
    (v-x)*max (s - arccos x / (2*π)) 0 ≤
      B*(v-x) + L*x + K*(v*x) + M*(x^2-1/2) + N*x^3 + P*(x^4-3/4*x^2) + Q*(v-1)

private theorem fourier {s B : ℝ} (h : Envelope s B) :
    ∃ k m₁ m₂ m₃ m₄ : ℝ, m₁ ≤ 0 ∧ m₂ ≤ 0 ∧ m₃ ≤ 0 ∧ m₄ ≤ 0 ∧
    ∀ t v : ℝ, v ≤ 1 → (cos t ≤ v ∨ cos t = 1) →
    max (s - arccos (cos t)/(2*π)) 0 * (v-cos t) ≤
      B*(v-cos t) + k*(v*cos t) + m₁*cos t + m₂*cos (2*t) +
        m₃*cos (3*t) + m₄*cos (4*t) := by
  obtain ⟨l,k,m,n,p,q,hl,hm,hn,hp,hq,g⟩ := h
  refine ⟨k, l+3*n/4, m/2+p/8, n/4, p/8, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro t v hv htv
  specialize g (cos t) v (neg_one_le_cos _) (cos_le_one _) hv htv
  rw [show (4:ℝ)*t = 2*(2*t) by ring, cos_two_mul (2*t), cos_two_mul, cos_three_mul]
  linarith only [g, mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr hv)]

variable {ι : Type} [Fintype ι]

private theorem harmonic (m : ℝ) (hm : m ≤ 0) (k : ℝ) (θ p : ι → ℝ) :
    (∑ i, ∑ j, m * (p i * p j * cos (k * (θ i - θ j)))) ≤ 0 := by
  let c := fun i => p i * cos (k*θ i)
  let d := fun i => p i * sin (k*θ i)
  have e : (∑ i, ∑ j, m * (p i * p j * cos (k * (θ i - θ j)))) =
      m * ((∑ i, c i)^2 + (∑ i, d i)^2) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold c d
    rw [mul_sub, cos_sub]
    ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg hm (by positivity)

private theorem dot_polar (x y : ℂ) : dot x y = ‖x‖ * ‖y‖ * cos (x.arg - y.arg) := by
  by_cases hx : x = 0
  · simp [hx,dot]
  by_cases hy : y = 0
  · simp [hy,dot]
  rw [Real.cos_sub, Complex.cos_arg hx, Complex.cos_arg hy, Complex.sin_arg, Complex.sin_arg]
  unfold dot
  field_simp

private theorem dot_le (x y : ℂ) : dot x y ≤ ‖x‖ * ‖y‖ := by
  rw [dot_polar]
  exact mul_le_of_le_one_right (by positivity) (cos_le_one _)

private theorem inner {s B k m₁ m₂ m₃ m₄ : ℝ}
    (f : ∀ t v : ℝ, v ≤ 1 → (cos t ≤ v ∨ cos t = 1) →
      max (s - arccos (cos t)/(2*π)) 0 * (v-cos t) ≤
        B*(v-cos t) + k*(v*cos t) + m₁*cos t + m₂*cos (2*t) +
          m₃*cos (3*t) + m₄*cos (4*t))
    (x y u w : ℂ) (hx : ‖x‖ ≤ ‖u‖) (hy : ‖y‖ ≤ ‖w‖)
    (h : dot u w ≤ dot x y ∨ u = w) :
    let t := u.arg - w.arg
    let g := dot x y - dot u w
    let p := ‖u‖ * ‖w‖
    max (s-arccos (cos t)/(2*π)) 0 * g ≤ B*g +
      k*(dot x y * dot u w / p) + m₁*(p*cos (1*t)) + m₂*(p*cos (2*t)) +
      m₃*(p*cos (3*t)) + m₄*(p*cos (4*t)) := by
  by_cases hu : u = 0
  · have ex : x = 0 := norm_le_zero_iff.mp (by simpa [hu] using hx)
    simp [hu,ex,dot]
  by_cases hw : w = 0
  · have ey : y = 0 := norm_le_zero_iff.mp (by simpa [hw] using hy)
    simp [hw,ey,dot]
  let p := ‖u‖ * ‖w‖
  have hp : 0 < p := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hw)
  let v := dot x y / p
  have hv : v ≤ 1 := (div_le_one hp).mpr ((dot_le x y).trans
    (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _)))
  have htv : cos (u.arg - w.arg) ≤ v ∨ cos (u.arg - w.arg) = 1 := by
    rcases h with he|he
    · left; apply (le_div_iff₀ hp).mpr
      rw [dot_polar u w] at he
      exact (mul_comm _ _).trans_le he
    · right; simp [he]
  have hh := mul_le_mul_of_nonneg_left (f _ _ hv htv) hp.le
  change _ * (dot x y - dot u w) ≤ B*(dot x y - dot u w) + k*(dot x y * dot u w / p) +
    m₁*(p*cos (1*(u.arg-w.arg))) + m₂*(p*cos (2*(u.arg-w.arg))) +
    m₃*(p*cos (3*(u.arg-w.arg))) + m₄*(p*cos (4*(u.arg-w.arg)))
  rw [dot_polar u w]
  have dxy : dot x y = p*v := (mul_div_cancel₀ _ hp.ne').symm
  rw [dxy, show ‖u‖*‖w‖ = p from rfl,
    show p*v*(p*cos (u.arg-w.arg)) / p = p*v*cos (u.arg-w.arg) by field_simp]
  rw [one_mul]
  linarith only [hh]

theorem moments (u w : ι → ℂ)
    (hz : ∀ i, gram u w i i ≤ 0) (hn : ∀ i j, i ≠ j → 0 ≤ gram u w i j)
    (ht : ∑ i, ∑ j, gram u w i j = 1)
    (hb : ∑ i, ∑ j, dot (u i) (u j) * dot (w i) (w j) / (‖w i‖ * ‖w j‖) = 0)
    {s B : ℝ} (he : Envelope s B) :
    (∑ i, ∑ j, max (s-arccos (cos ((w i).arg - (w j).arg))/(2*π)) 0 * gram u w i j) ≤ B := by
  obtain ⟨k,m₁,m₂,m₃,m₄,h₁,h₂,h₃,h₄,f⟩ := fourier he
  have hnorm (i : ι) : ‖u i‖ ≤ ‖w i‖ := by
    have h := hz i
    rw [gram, dot_polar, dot_polar, sub_self, sub_self, cos_zero, mul_one, mul_one] at h
    exact le_of_sq_le_sq (by simpa only [sq] using sub_nonpos.mp h) (norm_nonneg _)
  have hg (i j : ι) : dot (w i) (w j) ≤ dot (u i) (u j) ∨ w i = w j := by
    by_cases h : i = j
    · exact Or.inr (congrArg w h)
    · exact Or.inl (sub_nonneg.mp (hn i j h))
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      inner f _ _ _ _ (hnorm i) (hnorm j) (hg i j)
  refine le_trans bound ?_
  let θ := fun i => (w i).arg
  let p := fun i => ‖w i‖
  simp only [Finset.sum_add_distrib]
  have hG := congrArg (B * ·) ht
  have hK := congrArg (k * ·) hb
  simp only [gram, Finset.mul_sum, mul_zero, mul_one] at hG hK
  linarith only [hG,hK,harmonic _ h₁ 1 θ p,harmonic _ h₂ 2 θ p,
    harmonic _ h₃ 3 θ p,harmonic _ h₄ 4 θ p]

end
end MF31.Arc
