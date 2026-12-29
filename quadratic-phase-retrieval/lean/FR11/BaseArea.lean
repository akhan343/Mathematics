module
public import FR11.Box

/-!
# The signed integral on the lower face

The boundary terms from the periodic coordinates vanish. The remaining mixed
term is half the square of a coordinate average, with a negative sign.
-/

@[expose] public section
noncomputable section
open scoped ContDiff

namespace FR11.Cart

private theorem area_smooth (i : Fin 4) {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem area_comm (i j : Fin 4) {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    pd i (pd j f) = pd j (pd i f) := by
  funext p
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have he := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  unfold pd
  rw [fderiv_clm_apply hd (differentiableAt_const (e j)),
      fderiv_clm_apply hd (differentiableAt_const (e i))]
  simpa using he.eq (e i) (e j)

private theorem area_sub_pd (i : Fin 4) {f g : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (f - g) = pd i f - pd i g := by
  funext p
  unfold pd
  rw [fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem area_curl_fixed {Nr Nu f : P → ℝ} (hr : ContDiff ℝ ∞ Nr)
    (hu : ContDiff ℝ ∞ Nu) (hf : ContDiff ℝ ∞ f)
    (er : pd 1 f = pd 2 Nr) (eu : pd 3 f = pd 2 Nu) :
    ∀ p t, ev 2 t (pd 1 Nu - pd 3 Nr) p = (pd 1 Nu - pd 3 Nr) p := by
  refine fixed_of_pd_zero 2 ((area_smooth 1 hu).sub (area_smooth 3 hr)) ?_
  rw [area_sub_pd 2 (area_smooth 1 hu) (area_smooth 3 hr),
      area_comm 2 1 hu, area_comm 2 3 hr, ← er, ← eu,
      area_comm 1 3 hf, sub_self]

private def faceArea (f : P → ℝ) : P → ℝ := avg 1 (avg 3 (avg 2 f))

private theorem face_sub {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    faceArea (f - g) = faceArea f - faceArea g := by
  unfold faceArea
  rw [avg_sub 2 hf hg, avg_sub 3 (avg_cont 2 hf) (avg_cont 2 hg),
      avg_sub 1 (avg_cont 3 (avg_cont 2 hf)) (avg_cont 3 (avg_cont 2 hg))]

private theorem face_curl {r u : P → ℝ} (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u)
    (hp : ev 3 1 r = ev 3 0 r) (h0 : ev 1 0 u = 0) :
    faceArea (pd 1 u - pd 3 r) = avg 3 (avg 2 (ev 1 1 u)) := by
  have cu := (area_smooth 1 hu).continuous
  have cr := (area_smooth 3 hr).continuous
  rw [face_sub cu cr]
  unfold faceArea
  rw [avg_comm 1 3 (avg_cont 2 cu), avg_comm 1 2 cu, avg_pd 1 hu, h0, sub_zero,
      avg_comm 3 2 cr, avg_pd 3 hr, hp, sub_self,
      avg_const 2 (f := 0) (fun _ _ => rfl),
      avg_const 1 (f := 0) (fun _ _ => rfl), sub_zero]

private theorem face_weight {f k : P → ℝ}
    (hk : ∀ p t, ev 2 t k p = k p)
    (h1 : ∀ p t, ev 1 t (avg 2 f) p = avg 2 f p)
    (h3 : ∀ p t, ev 3 t (avg 2 f) p = avg 2 f p) :
    faceArea ((fun _ => (1 : ℝ)/2) * f * k) =
      (fun _ => (1 : ℝ)/2) * avg 2 f * faceArea k := by
  let d : P → ℝ := fun _ => 1 / 2
  have hd (i : Fin 4) : ∀ p t, ev i t d p = d p := fun _ _ => rfl
  have h2 : avg 2 (d * f * k) = d * avg 2 f * avg 2 k := by
    rw [mul_comm (d * f), avg_mul 2 hk, avg_const 2 hk, avg_mul 2 (hd 2), mul_comm k]
  have hd1 : ∀ p t, ev 1 t (d * avg 2 f) p = (d * avg 2 f) p := by
    intro p t
    exact congrArg (fun z => (1 / 2 : ℝ) * z) (h1 p t)
  have hd3 : ∀ p t, ev 3 t (d * avg 2 f) p = (d * avg 2 f) p := by
    intro p t
    exact congrArg (fun z => (1 / 2 : ℝ) * z) (h3 p t)
  change avg 1 (avg 3 (avg 2 (d * f * k))) = _
  rw [h2, avg_mul 3 hd3, avg_mul 1 hd1]
  rfl

/-- The signed expression averages to a strictly negative function. -/
theorem base_nonzero (Dr Du Nr Nu f : P → ℝ) (c : ℝ) (hc : c < 0)
    (hDr : ContDiff ℝ ∞ Dr) (hDu : ContDiff ℝ ∞ Du)
    (hNr : ContDiff ℝ ∞ Nr) (hNu : ContDiff ℝ ∞ Nu) (hf : ContDiff ℝ ∞ f)
    (er : pd 1 f = pd 2 Nr) (eu : pd 3 f = pd 2 Nu)
    (pNr : ev 2 1 Nr = ev 2 0 Nr) (pNu : ev 2 1 Nu = ev 2 0 Nu)
    (pDr : ev 3 1 Dr = ev 3 0 Dr) (qNr : ev 3 1 Nr = ev 3 0 Nr)
    (bDu : ev 1 0 Du = 0) (bNu : ev 1 0 Nu = 0)
    (tDu : ev 1 1 Du = (fun _ => c)) (tNu : ev 1 1 Nu = ev 1 1 f) :
    avg 1 (avg 3 (avg 2 (pd 1 Du - pd 3 Dr -
      (fun _ => (1 : ℝ)/2) * f * (pd 1 Nu - pd 3 Nr)))) ≠ 0 := by
  have h1 := avg_indep 2 1 hf hNr er pNr
  have h3 := avg_indep 2 3 hf hNu eu pNu
  have hk := area_curl_fixed hNr hNu hf er eu
  have cD := (area_smooth 1 hDu).continuous.sub (area_smooth 3 hDr).continuous
  have cN := (area_smooth 1 hNu).continuous.sub (area_smooth 3 hNr).continuous
  have ch : Continuous (fun _ : P => (1 : ℝ)/2) := continuous_const
  have htop : ev 1 1 (avg 2 f) = avg 2 f := funext fun p => h1 p 1
  change faceArea _ ≠ 0
  rw [face_sub cD ((ch.mul hf.continuous).mul cN), face_weight hk h1 h3,
      face_curl hDr hDu pDr bDu, face_curl hNr hNu qNr bNu,
      tDu, tNu, avg_ev 2 1 1 (by decide), htop, avg_const 3 h3,
      avg_const 2 (f := fun _ => c) (fun _ _ => rfl),
      avg_const 3 (f := fun _ => c) (fun _ _ => rfl)]
  intro he
  have he0 := congrFun he (0 : P)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at he0
  nlinarith [sq_nonneg (avg 2 f 0)]

#print axioms base_nonzero

end FR11.Cart
