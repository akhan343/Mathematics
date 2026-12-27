module
public import RA18.Spectral
@[expose] public section
/-! Weighted row selection in a neighborhood of the six icosahedral lines. -/
open Matrix Finset
noncomputable section
namespace RA18.Spin.Six
set_option maxHeartbeats 1500000

structure Parameters (a c δ t : ℝ) : Prop where
  lower : 0 < c-δ
  radius : 0 ≤ δ
  mass : 0 < t
  flat : t/4 ≤ a-c
  one : 2*c^2 ≤ (a-t/3)*(a+c)

private lemma interpolate (t w u v Q x y z : ℝ) (ht : 0 < t)
    (_hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ w) (hv' : v ≤ w) (hm : 3*w+u+v ≤ t)
    (h₁ : t/4*(x^2+y^2+z^2) ≤ Q) (h₂ : t/3*x^2 ≤ Q) :
    w*x^2 + u*y^2 + v*z^2 ≤ Q := by
  rcases le_total w (t/4) with h|h
  · linarith only [h₁,mul_le_mul_of_nonneg_right h (sq_nonneg x),
      mul_le_mul_of_nonneg_right (hu'.trans h) (sq_nonneg y),
      mul_le_mul_of_nonneg_right (hv'.trans h) (sq_nonneg z)]
  have he : 0 ≤ t-3*w := by linarith only [hu,hv,hm]
  have hf : 0 ≤ 12*w-3*t := by linarith only [h]
  have hg : w*x^2 + (t-3*w)*(y^2+z^2) ≤ Q := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left h₁ he,
      mul_le_mul_of_nonneg_left h₂ hf]
  linarith only [hg,
    mul_le_mul_of_nonneg_right (show u ≤ t-3*w by linarith only [hm,hv]) (sq_nonneg y),
    mul_le_mul_of_nonneg_right (show v ≤ t-3*w by linarith only [hm,hu]) (sq_nonneg z)]

private lemma ideal (a c δ t w u v x y z : ℝ) (h : Parameters a c δ t)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ w) (hv' : v ≤ w) (hm : 3*w+u+v ≤ t) :
    w*x^2 + u*y^2 + v*z^2 ≤
      a*(x^2+y^2+z^2) + 2*c*(x*y+x*z+y*z) := by
  have hc : 0 < c := by linarith only [h.radius,h.lower]
  have ha : 0 < a-c := by linarith only [h.mass,h.flat]
  have hp : 0 < a+c := by linarith only [hc,ha]
  apply interpolate t _ _ _ _ _ _ _ h.mass hw hu hv hu' hv' hm
  · linarith only [mul_nonneg hc.le (sq_nonneg (x+y+z)),
      mul_le_mul_of_nonneg_right h.flat (show 0 ≤ x^2+y^2+z^2 by positivity)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mul_nonneg (mul_nonneg ha.le hp.le) (sq_nonneg (y-z)),
      sq_nonneg ((a+c)*(y+z)+2*c*x),mul_le_mul_of_nonneg_right h.one (sq_nonneg x)]

private lemma edge (p c δ x y : ℝ) (hl : c-δ ≤ p) (hu : p ≤ c+δ) (hδ : 0 ≤ δ) :
    2*c*x*y ≤ 2*p*x*y + δ*(x^2+y^2) := by
  rcases le_total 0 (x*y) with h|h
  · linarith only [mul_le_mul_of_nonneg_right hl h,mul_nonneg hδ (sq_nonneg (x-y))]
  linarith only [mul_le_mul_of_nonpos_right hu h,mul_nonneg hδ (sq_nonneg (x+y))]

theorem tolerance (a c δ t w u v A B C p q r x y z : ℝ) (h : Parameters a c δ t)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ w) (hv' : v ≤ w) (hm : 3*w+u+v ≤ t)
    (ha : a+2*δ ≤ A) (hb : a+2*δ ≤ B) (hc : a+2*δ ≤ C)
    (hp : c-δ ≤ p ∧ p ≤ c+δ) (hq : c-δ ≤ q ∧ q ≤ c+δ)
    (hr : c-δ ≤ r ∧ r ≤ c+δ) :
    w*x^2+u*y^2+v*z^2 ≤ A*x^2+B*y^2+C*z^2+2*p*x*y+2*q*x*z+2*r*y*z := by
  linarith only [ideal a c δ t w u v x y z h hw hu hv hu' hv' hm,
    edge p c δ x y hp.1 hp.2 h.radius,edge q c δ x z hq.1 hq.2 h.radius,
    edge r c δ y z hr.1 hr.2 h.radius,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y),mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

variable {ι : Type} [Fintype ι]

theorem four_light (h6 : Fintype.card ι = 6) (w : ι → ℝ) (t : ℝ) (hn : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ t) :
    ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      w j ≤ w i ∧ w k ≤ w i ∧ w l ≤ w i ∧
      3*w i+w j+w k ≤ t ∧ 3*w i+w j+w l ≤ t ∧ 3*w i+w k+w l ≤ t := by
  classical
  obtain ⟨a,ha,ha'⟩ := exists_max_image univ w
    (card_pos.mp (by rw [card_univ,h6]; decide))
  have h₁ : #(univ.erase a) = 5 := by rw [card_erase_of_mem ha,card_univ,h6]
  obtain ⟨b,hb,hb'⟩ := exists_max_image (univ.erase a) w (card_pos.mp (by rw [h₁]; decide))
  have h₂ : #((univ.erase a).erase b) = 4 := by rw [card_erase_of_mem hb,h₁]
  obtain ⟨i,hi,hi'⟩ := exists_max_image ((univ.erase a).erase b) w
    (card_pos.mp (by rw [h₂]; decide))
  let S := ((univ.erase a).erase b).erase i
  have h₃ : #S = 3 := by unfold S; rw [card_erase_of_mem hi,h₂]
  obtain ⟨j,k,l,hjk,hjl,hkl,he⟩ := card_eq_three.mp h₃
  have hj : j ∈ S := by rw [he]; simp
  have hk : k ∈ S := by rw [he]; simp
  have hl : l ∈ S := by rw [he]; simp
  have hx : ∑ q ∈ S, w q = (∑ q, w q) - w a - w b - w i := by
    unfold S
    rw [sum_erase_eq_sub hi,sum_erase_eq_sub hb,sum_erase_eq_sub ha]
  rw [he,sum_insert (by simp [hjk,hjl]),sum_insert (by simp [hkl]),sum_singleton] at hx
  have hy : 3*w i+w j+w k+w l ≤ t := by
    linarith only [hs,hx,ha' i (mem_univ _),hb' i (mem_erase.mp hi).2]
  refine ⟨i,j,k,l,(mem_erase.mp hj).1.symm,(mem_erase.mp hk).1.symm,
    (mem_erase.mp hl).1.symm,hjk,hjl,hkl,hi' j (mem_erase.mp hj).2,
    hi' k (mem_erase.mp hk).2,hi' l (mem_erase.mp hl).2,?_,?_,?_⟩
  all_goals linarith only [hy,hn j,hn k,hn l]

#print axioms tolerance
#print axioms four_light
end RA18.Spin.Six
