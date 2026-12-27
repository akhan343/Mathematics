module
public import RA18.SpinSixExact
@[expose] public section
/-! Interpolation of the six sorted weight comparisons. -/
noncomputable section
namespace RA18.Spin.Six.Exact
set_option maxHeartbeats 1500000

private lemma cone (A B C D x y z : ℝ) (hx : x ≤ d) (hy : y ≤ x) (hz : z ≤ y)
    (hn : 0 ≤ z) (hc : ν*(L-x) ≤ x+y+z)
    (h₁ : 0 ≤ A+B*b) (h₂ : 0 ≤ A+(B+C)*e) (h₃ : 0 ≤ A+(B+C+D)*k)
    (h₄ : 0 ≤ A+B*d) (h₅ : 0 ≤ A+(B+C)*d) (h₆ : 0 ≤ A+(B+C+D)*d) :
    0 ≤ A+B*x+C*y+D*z := by
  have hd : 0 < d := by unfold d c; linarith only [hi]
  rcases le_total 0 A with h|h
  · apply le_of_mul_le_mul_left _ hd
    linarith only [mul_nonneg h (sub_nonneg.mpr hx),mul_nonneg h₄ (sub_nonneg.mpr hy),
      mul_nonneg h₅ (sub_nonneg.mpr hz),mul_nonneg h₆ hn]
  have hb : (ν+1)*b = ν*L := by unfold b d L c ν; linarith only [sqs]
  have he : (ν+2)*e = ν*L := by unfold e L c ν; linarith only [sqs]
  have hk : (ν+3)*k = ν*L := by unfold k L c ν; linarith only [sqs]
  have hu : 0 < ν := by unfold ν; linarith only [lo]
  have hl : 0 < L := by unfold L c; linarith only [lo]
  have hl₁ : 0 ≤ (ν+1)*A+B*(ν*L) := by
    rw [← hb]
    linarith only [mul_nonneg (show 0 ≤ ν+1 by linarith only [hu]) h₁]
  have hl₂ : 0 ≤ (ν+2)*A+(B+C)*(ν*L) := by
    rw [← he]
    linarith only [mul_nonneg (show 0 ≤ ν+2 by linarith only [hu]) h₂]
  have hl₃ : 0 ≤ (ν+3)*A+(B+C+D)*(ν*L) := by
    rw [← hk]
    linarith only [mul_nonneg (show 0 ≤ ν+3 by linarith only [hu]) h₃]
  apply le_of_mul_le_mul_left _ (mul_pos hu hl)
  linarith only [mul_le_mul_of_nonpos_left hc h,mul_nonneg hl₁ (sub_nonneg.mpr hy),
    mul_nonneg hl₂ (sub_nonneg.mpr hz),mul_nonneg hl₃ hn]

private def bound (x z q r : ℝ) := (1+q^2+r^2)/2 + 2*c*(q+r+q*r) - x*q^2-z*r^2

private lemma grants (x y z H K q r p t u v : ℝ) (h : Capacity x y z H K) :
    τ ≤ x+y+z+bound x z q r+bound y z p t+bound y z u v := by
  unfold bound
  linarith only [h.1,h.2.1 1 q r,h.2.2 1 p t,h.2.2 1 u v]

private lemma fail (w x z : ℝ) (hx : x ≤ d) (hz : z ≤ d) (hf : ¬Allow w x z) :
    ∃ q r, bound x z q r < w := by
  unfold Allow at hf
  push Not at hf
  obtain ⟨p,q,r,h⟩ := hf
  by_cases hp : p = 0
  · subst p
    have ht := flat 0 x z (by unfold d c; linarith only [hi]) hx hz 0 q r
    linarith only [ht,h]
  refine ⟨q/p,r/p,?_⟩
  apply lt_of_mul_lt_mul_left _ (sq_nonneg p)
  unfold bound
  field_simp
  rw [mul_div_cancel_left₀ _ hp]
  linarith only [h]

theorem low_case (x y z U V W : ℝ) (hx : x ≤ d) (hy : y ≤ x) (hz : z ≤ y)
    (hn : 0 ≤ z) (hc : ν*(L-x) ≤ x+y+z) (ht : x+y+z+U+V+W ≤ τ) :
    Allow U x z ∨ Allow V y z ∨ Allow W y z := by
  by_contra! hf
  obtain ⟨q,r,hq⟩ := fail U x z hx (hz.trans (hy.trans hx)) hf.1
  obtain ⟨p,t,hp⟩ := fail V y z (hy.trans hx) (hz.trans (hy.trans hx)) hf.2.1
  obtain ⟨u,v,hu⟩ := fail W y z (hy.trans hx) (hz.trans (hy.trans hx)) hf.2.2
  obtain ⟨v₁,v₂,v₃,v₄,v₅,v₆⟩ := vertices
  have hh (x y z H K) := grants x y z H K q r p t u v
  unfold bound at *
  have he := cone (bound 0 0 q r+bound 0 0 p t+bound 0 0 u v-τ)
    (1-q^2) (1-p^2-u^2) (1-r^2-t^2-v^2) x y z hx hy hz hn hc
  unfold bound at he
  specialize he (by linarith only [hh _ _ _ _ _ v₁]) (by linarith only [hh _ _ _ _ _ v₂])
    (by linarith only [hh _ _ _ _ _ v₃]) (by linarith only [hh _ _ _ _ _ v₄])
    (by linarith only [hh _ _ _ _ _ v₅]) (by linarith only [hh _ _ _ _ _ v₆])
  linarith only [he,hq,hp,hu,ht]


def Negative (x y z : ℝ) : Prop := ∀ p q r : ℝ,
  x*p^2+y*q^2+z*r^2 ≤ L*(p^2+q^2+r^2)-c*(p+q+r)^2

private lemma neglower (x v p q : ℝ) (hl : 0 < L) (hv : 0 ≤ v) (hx : v ≤ x)
    (ha : x < L) :
    (L-x)*v*p^2 ≤ (L-x)*L*(p-q)^2 + L*v*q^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans_lt ha))
  linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg ((L-v)*p-L*q)),
    mul_nonneg (mul_nonneg hl.le hv) (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg q))]

lemma negative_case (x y z : ℝ) (hx : x ≤ d) (hy : y ≤ x) (hz : z ≤ y)
    (hn : 0 ≤ z) (hc : x+y+z ≤ ν*(L-x)) : Negative x y z := by
  have h₁ : 0 < L := by unfold L c; linarith only [lo]
  have h₂ : x < L := hx.trans_lt (by unfold d L c; linarith only [lo])
  intro p q r
  let t := (c/L)*(p+q+r)
  have he : L*t = c*(p+q+r) := by unfold t; field_simp
  have hg : 3*L + ν*L = L^2/c := by
    have ht : 0 < c := by unfold c; linarith only [lo]
    field_simp
    unfold ν L c
    linarith only [sqs]
  have eq : L*((p-t)^2+(q-t)^2+(r-t)^2) + ν*L*t^2 =
      L*(p^2+q^2+r^2)-c*(p+q+r)^2 := by
    have ht : 0 < c := by unfold c; linarith only [lo]
    have h₃ := (eq_div_iff ht.ne').mp hg
    have h₄ : (3*L+ν*L)*t^2 = c*(p+q+r)^2 := by
      apply mul_left_cancel₀ ht.ne'
      linarith only [congrArg (fun z => z*t^2) h₃,congrArg (fun x => x^2) he]
    linarith only [h₄,congrArg (fun z => z*(p+q+r)) he]
  rw [← eq]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₂)
  linarith only [neglower x x p t h₁ ((hn.trans hz).trans hy) le_rfl h₂,
    neglower x y q t h₁ (hn.trans hz) hy h₂,neglower x z r t h₁ hn (hz.trans hy) h₂,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h₁.le (sq_nonneg t))]

lemma large_case (x y z U V W : ℝ) (hx : d ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : x ≤ U) (hv : x ≤ V) (hw : x ≤ W) (ht : x+y+z+U+V+W ≤ τ) :
    Allow U y z ∨ Allow V y z := by
  have hy' : y ≤ 1/10 := by linarith only [hx,hz,hu,hv,hw,ht,large.1]
  have hz' : z ≤ 1/10 := by linarith only [hx,hy,hu,hv,hw,ht,large.1]
  have he (A : ℝ) (ha : A ≤ h) : Allow A y z := by
    intro p q r
    linarith only [large.2.2 p q r,mul_le_mul_of_nonneg_right ha (sq_nonneg p),
      mul_le_mul_of_nonneg_right hy' (sq_nonneg q),mul_le_mul_of_nonneg_right hz' (sq_nonneg r)]
  rcases le_total U h with hu|hu
  · exact Or.inl (he U hu)
  exact Or.inr (he V (by linarith only [hu,ht,hx,hw,hy,hz,large.2.1]))

/-- The two possible sign cases after ordering. In the negative case V,W
are the two positive completions of the pair y,z and U completes x,z. -/
theorem alternatives (x y z U V W : ℝ) (hy : y ≤ x) (hz : z ≤ y) (hn : 0 ≤ z)
    (hu : x ≤ U) (hv : x ≤ V) (hw : x ≤ W) (ht : x+y+z+U+V+W ≤ τ) :
    Allow x y z ∧ (Negative x y z ∨ Allow U x z ∨ Allow V y z ∨ Allow W y z) := by
  rcases le_total x d with hx|hx
  · refine ⟨flat x y z hx (hy.trans hx) (hz.trans (hy.trans hx)),?_⟩
    rcases le_total (x+y+z) (ν*(L-x)) with hc|hc
    · exact Or.inl (negative_case x y z hx hy hz hn hc)
    exact Or.inr (low_case x y z U V W hx hy hz hn hc ht)
  have he := large_case x y z V W U hx (hn.trans hz) hn hv hw hu
    (by linarith only [ht])
  refine ⟨?_,Or.inr (Or.inr he)⟩
  intro p q r
  rcases he with he|he
  · linarith only [he p q r,mul_le_mul_of_nonneg_right hv (sq_nonneg p)]
  linarith only [he p q r,mul_le_mul_of_nonneg_right hw (sq_nonneg p)]

#print axioms alternatives
#print axioms negative_case
#print axioms large_case

#print axioms low_case
end RA18.Spin.Six.Exact
