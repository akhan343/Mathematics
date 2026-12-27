module
public import RA18.SpinWaveCombine
public import RA18.SpinVariance
public import RA18.MomentScale
@[expose] public section
/-! Six variance intervals and the resulting weighted rigidity estimate. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Wave
open Box
structure Envelope : Prop where
  h0 : Blend.Covers band0 whole whole whole
  h1 : Blend.Covers band1 whole whole whole
  h2 : Blend.Covers band2 whole whole whole
  h3 : Blend.Covers band3 whole whole whole
  h4 : Blend.Covers band4 whole whole whole
  h5 : Blend.Covers band5 whole whole whole

theorem rational (cert : Envelope) (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (h : Bounds (X - sqr E) C) :
    0 < objective X C (183/200) ∨ var X + 6*(1-xx C) < 3/25 := by
  let P := X - sqr E
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := Relax.between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := Relax.between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := Relax.between_zero_and _ _
    (sub_nonneg.mpr h.nlo) (variance _ _ (P_symm X hx) (tr_k X hx) h)
  have he : (ell P C)^2 + (6-ell P C)*(ell P C-mm C)*n = enn P C := by
    linarith only [hn']
  unfold P at he
  by_cases hu : var X + 6*(1-xx C) < 3/25
  · exact Or.inr hu
  left
  rcases le_total (7/2) (var X) with hM|hM
  · apply high_pos X C hx hc h hM
    have hv := Blend.close cert.h0 (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [← hl',← hp',h.ident,he] using hv
  rcases le_total (5/2) (var X) with hT|hT
  · apply range_pos X C hx hc h _ _ hT hM
    have hv := Blend.close cert.h1 (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [← hl',← hp',h.ident,he] using hv
  rcases le_total (3/2) (var X) with hU|hU
  · apply range_pos X C hx hc h _ _ hU hT
    have hv := Blend.close cert.h5 (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [← hl',← hp',h.ident,he] using hv
  rcases le_total (2/5) (var X) with hV|hV
  · apply range_pos X C hx hc h _ _ hV hU
    have hv := Blend.close cert.h4 (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [← hl',← hp',h.ident,he] using hv
  rcases le_total (xx C) (49/50) with ha|ha
  · obtain ⟨x,hx₀,hx₁,hx'⟩ := Relax.between_zero_and _ _ h.xlo ha
    apply range_pos X C hx hc h _ _ (var_nonneg X hx) hV
    have hv := Blend.close cert.h2 x p l hx₀ hx₁ hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [← hx',← hl',← hp',h.ident,he] using hv
  let x := 50*(1-xx C)
  have ht : 0 ≤ x := by dsimp [x]; linarith only [h.xhi]
  have ht' : x ≤ 1 := by dsimp [x]; linarith only [ha]
  apply range_pos X C hx hc h (3/25-6*(1-xx C)) _ (by linarith only [hu]) hV
  have hv := Blend.close cert.h3 x p l ht ht' hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
  have hx' : 1-x/50 = xx C := by unfold x; ring
  simpa only [hx',← hl',← hp',h.ident,he] using hv

private lemma xx_scale (C : Mat) (t : ℝ) : xx (t • C) = t^2 * xx C := by
  simp only [xx,mean,trace_smul,smul_eq_mul]
  ring

variable {ι : Type} [Fintype ι]

theorem stability (cert : Envelope) (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 183/200)
    (ho : objective (T A d) (R A d) s ≤ 0) :
    var (T A d) + 6*(1-xx (R A d)) < 3/25 := by
  let t := Real.sqrt (s / (183/200))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (183/200) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := rational cert (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (183/200:ℝ) * (s / (183/200)) = s by ring] at h
  have hv := h.resolve_left ho.not_gt
  rw [xx_scale,ht] at hv
  have hr := bounds A d hd hs hb
  linarith only [hv,mul_le_of_le_one_left hr.xlo (show s/(183/200) ≤ 1 by linarith)]

#print axioms stability
end RA18.Fourth.Spin.Wave
