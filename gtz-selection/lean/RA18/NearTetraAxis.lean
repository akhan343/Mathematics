module
public import RA18.NearTetraScore
@[expose] public section

/-!
An alternative to bounding the number of directions in the isotropic
decomposition. When no fourth direction has a large inner product with
the sum, the projections are concentrated on three almost orthogonal axes.
-/
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

def P (u v w : ℝ) := u*v+u*w+v*w

structure Rough (u v w : ℝ) : Prop where
  lo : 332/1000 ≤ u^2+v^2+w^2
  hi : u^2+v^2+w^2 ≤ 335/1000
  score : |u+v+w| ≤ 65/100
  pair1 : v*w ≤ u^2+2/1000
  pair2 : u*w ≤ v^2+2/1000
  pair3 : u*v ≤ w^2+2/1000

def Caps (u v w : ℝ) : Prop :=
  P u v w ≤ 5/1000 ∧ (-16/1000 ≤ P u v w →
    |u*v| ≤ 36/1000 ∧ |u*w| ≤ 36/1000 ∧ |v*w| ≤ 36/1000)

variable {u v w x y z d : ℝ}

lemma Rough.flip (h : Rough u v w) : Rough (-u) (-v) (-w) := by
  constructor
  · linarith only [h.lo]
  · linarith only [h.hi]
  · rw [show -u + -v + -w = -(u+v+w) by ring,abs_neg]
    exact h.score
  · linarith only [h.pair1]
  · linarith only [h.pair2]
  · linarith only [h.pair3]

lemma Rough.swap (h : Rough u v w) : Rough v u w := by
  constructor
  · linarith only [h.lo]
  · linarith only [h.hi]
  · rw [add_comm v u]; exact h.score
  · exact h.pair2
  · exact h.pair1
  · linarith only [h.pair3]

lemma Rough.rotate (h : Rough u v w) : Rough v w u := by
  constructor
  · linarith only [h.lo]
  · linarith only [h.hi]
  · rw [show v+w+u=u+v+w by ring]; exact h.score
  · linarith only [h.pair2]
  · linarith only [h.pair3]
  · exact h.pair1

lemma Caps.flip (h : Caps (-u) (-v) (-w)) : Caps u v w := by
  simpa only [Caps,P,neg_mul,mul_neg,neg_neg] using h

lemma Caps.swap (h : Caps v u w) : Caps u v w := by
  unfold Caps at h ⊢
  rw [show P v u w=P u v w by unfold P; ring,mul_comm v u] at h
  exact ⟨h.1,fun hh => ⟨(h.2 hh).1,(h.2 hh).2.2,(h.2 hh).2.1⟩⟩

lemma Caps.rotate (h : Caps v w u) : Caps u v w := by
  unfold Caps at h ⊢
  rw [show P v w u=P u v w by unfold P; ring,mul_comm v u,mul_comm w u] at h
  exact ⟨h.1,fun hh => ⟨(h.2 hh).2.1,(h.2 hh).2.2,(h.2 hh).1⟩⟩

lemma caps_ordered (h : Rough u v w) (h1 : 0 ≤ w) (h2 : w ≤ v) (h3 : v ≤ u) :
    Caps u v w := by
  have hv := h1.trans h2
  have hu := hv.trans h3
  have ha : 332/1000 ≤ u := by
    by_contra! hsmall
    linarith only [pow_lt_pow_left₀ hsmall hu (show 2 ≠ 0 by decide),
      pow_le_pow_left₀ hv h3 2,pow_le_pow_left₀ h1 h2 2,h.lo]
  have hc : w ≤ 22/100 := by linarith only [(abs_le.mp h.score).2,h2,h3]
  have hb : v ≤ 18/1000 := by
    linarith only [h.pair3,mul_le_mul_of_nonneg_right ha hv,mul_le_mul h2 hc h1 hv]
  have hw := pow_le_pow_left₀ h1 (h2.trans hb) 2
  have hw' := mul_le_mul_of_nonneg_left h2 hu
  have hv' := mul_le_mul hb (h2.trans hb) h1 (by norm_num)
  unfold Caps P
  rw [abs_of_nonneg (mul_nonneg hu hv),abs_of_nonneg (mul_nonneg hu h1),
    abs_of_nonneg (mul_nonneg hv h1)]
  refine ⟨?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith only [h.pair3,hw,hw',hv']

lemma caps_positive (h : Rough u v w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Caps u v w := by
  rcases le_total u v with huv|hvu
  · rcases le_total v w with hvw|hwv
    · exact Caps.swap (Caps.rotate (Caps.rotate (caps_ordered h.swap.rotate.rotate hu huv hvw)))
    · rcases le_total w u with hwu|huw
      · exact Caps.swap (caps_ordered h.swap hw hwu huv)
      · exact Caps.rotate (caps_ordered h.rotate hu huw hwv)
  · rcases le_total u w with huw|hwu
    · exact Caps.rotate (Caps.rotate (caps_ordered h.rotate.rotate hv hvu huw))
    · rcases le_total w v with hwv|hvw
      · exact caps_ordered h hw hwv hvu
      · exact Caps.swap (Caps.rotate (caps_ordered h.swap.rotate hv hvw hwu))

lemma caps_mixed (h : Rough u v w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ 0) :
    Caps u v w := by
  have hpos := mul_nonneg hu hv
  have hu' := mul_nonpos_of_nonneg_of_nonpos hu hw
  have hv' := mul_nonpos_of_nonneg_of_nonpos hv hw
  have hb : P u v w ≤ 4/1000-u*v := by
    unfold P
    by_cases h0 : u*v ≤ 2/1000
    · linarith only [h0,hu',hv']
    · have h1 : 0 ≤ 2*(u*v-2/1000) := by linarith
      have h2 : (2*(u*v-2/1000))^2 ≤ (-(u+v)*w)^2 := by
        have hm := mul_le_mul (by linarith only [sq_nonneg (u-v)] : 4*u*v ≤ (u+v)^2)
          (by linarith only [h.pair3] : u*v-2/1000 ≤ w^2)
          (by linarith) (sq_nonneg _)
        linarith only [hm,h1]
      have he : 2*(u*v-2/1000) ≤ -(u+v)*w := by
        by_contra! h3
        exact (pow_lt_pow_left₀ h3
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) hw) (show 2 ≠ 0 by decide)).not_ge h2
      linarith only [he]
  unfold Caps P at *
  rw [abs_of_nonneg hpos,abs_of_nonpos hu',abs_of_nonpos hv']
  refine ⟨?_,fun hh => ?_⟩
  · linarith
  · refine ⟨?_,?_,?_⟩ <;> linarith

theorem Rough.caps (h : Rough u v w) : Caps u v w := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
    rcases le_total 0 w with hw|hw
  · exact caps_positive h hu hv hw
  · exact caps_mixed h hu hv hw
  · exact Caps.rotate (Caps.rotate (caps_mixed h.rotate.rotate hw hu hv))
  · exact Caps.flip (Caps.rotate (caps_mixed h.flip.rotate (by linarith) (by linarith) (by linarith)))
  · exact Caps.rotate (caps_mixed h.rotate hv hw hu)
  · exact Caps.flip (Caps.rotate (Caps.rotate
      (caps_mixed h.flip.rotate.rotate (by linarith) (by linarith) (by linarith))))
  · exact Caps.flip (caps_mixed h.flip (by linarith) (by linarith) (by linarith))
  · exact Caps.flip (caps_positive h.flip (by linarith) (by linarith) (by linarith))


lemma rough_pair (hd : Tiny d) (hx : Band d x)
    (ht : u^2+v^2+w^2 ≤ 335/1000)
    (hf : 4/9 ≤ (2+3*x)*u^2 + (2-3*x)*(v-w)^2 + x^2) :
    v*w ≤ u^2+2/1000 := by
  obtain ⟨hxl,hxu,_⟩ := hx.bounds hd
  have h1 : |3*(u^2-(v-w)^2)+x+1/3| ≤ 168/100 := by
    rw [abs_le]
    constructor <;> linarith only [ht,hxl,hxu,sq_nonneg u,sq_nonneg v,
      sq_nonneg w,sq_nonneg (v-w),sq_nonneg (v+w)]
  have h2 := mul_le_mul hx.radius h1 (abs_nonneg _) (by linarith only [hd.pos])
  rw [← abs_mul] at h2
  linarith only [ht,hf,(abs_le.mp h2).2,hd.small]

lemma tube {t : ℝ} (ht : 0 < t) (hu : t ≤ u^2) (hv : |u*v| ≤ 36/1000) :
    v^2 ≤ (36/1000)^2/t := by
  apply (le_div_iff₀ ht).mpr
  have h := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,mul_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_right hu (sq_nonneg v)]

theorem concentration (h : Rough u v w) (hu : 105/1000 ≤ u^2+15*P u v w) :
    321/1000 ≤ u^2 ∧ v^2 ≤ 41/10000 ∧ w^2 ≤ 41/10000 := by
  obtain ⟨h0,h1⟩ := h.caps
  have h2 := h1 (by linarith only [hu,h.hi,sq_nonneg v,sq_nonneg w])
  have h3 : 30/1000 ≤ u^2 := by linarith only [hu,h0]
  have h4 : 245/1000 ≤ u^2 := by
    linarith only [h.lo,tube (by norm_num) h3 h2.1,tube (by norm_num) h3 h2.2.1]
  have h5 : 321/1000 ≤ u^2 := by
    linarith only [h.lo,tube (by norm_num) h4 h2.1,tube (by norm_num) h4 h2.2.1]
  exact ⟨h5,(tube (by norm_num) h5 h2.1).trans (by norm_num),
    (tube (by norm_num) h5 h2.2.1).trans (by norm_num)⟩

lemma axis_angle {a : ℝ} (ha : 333/1000 ≤ a) (hb : a ≤ 334/1000)
    (hu : 321/1000 ≤ u^2) (hu' : u^2 ≤ a) (hv : v^2 ≤ 41/10000)
    (hw : (a*w-u*v)^2 ≤ a*(a-u^2)) : |w| < 1/3 := by
  have ht : |a*w-u*v| ≤ 66/1000 := by
    have h := mul_le_mul hb (show a-u^2 ≤ 13/1000 by linarith only [hu,hb])
      (sub_nonneg.mpr hu') (by norm_num)
    by_contra! hn
    have h' := pow_lt_pow_left₀ hn (by norm_num) (show 2 ≠ 0 by decide)
    rw [sq_abs] at h'
    linarith only [h',hw,h]
  have ht' : |u*v| ≤ 38/1000 := by
    by_contra! hn
    have h' := pow_lt_pow_left₀ hn (by norm_num) (show 2 ≠ 0 by decide)
    rw [sq_abs,mul_pow] at h'
    linarith only [h',mul_le_mul (hu'.trans hb) hv (sq_nonneg _) (by norm_num)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a by linarith)
  rw [← abs_of_pos (show 0 < a by linarith),← abs_mul,abs_of_pos (show 0 < a by linarith)]
  have h := abs_add_le (a*w-u*v) (u*v)
  rw [sub_add_cancel] at h
  linarith only [h,ht,ht',ha]

#print axioms concentration
#print axioms axis_angle
end RA18.NearTetra
