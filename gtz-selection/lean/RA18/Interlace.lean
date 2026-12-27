module
public import Mathlib
@[expose] public section

/-! Positive mixtures, the open mapping theorem and selection by deletion.
The proof works with entire functions restricted to a compact interval. -/

open Complex Filter Topology Finset
noncomputable section
namespace RA18.Volume

def Entire (f : ℂ → ℂ) := AnalyticOnNhd ℂ f Set.univ

lemma of_real_ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  intro e
  simp [e] at h

theorem interval {P Q : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hp : Entire P) (hq : Entire Q) (rp : ∀ x : ℝ, (P x).im = 0)
    (rq : ∀ x : ℝ, (Q x).im = 0)
    (hm : ∀ u : ℝ, 0 < u → ∀ z : ℂ, z.im ≠ 0 → Q z + (u:ℂ) * P z ≠ 0)
    (pos : ∀ x : ℝ, x ∈ Set.Icc a b → 0 < (P x).re)
    (ha : 0 < (Q a).re) (hb : 0 < (Q b).re) :
    ∀ x : ℝ, x ∈ Set.Icc a b → 0 < (Q x).re := by
  let R := Q / P
  have hR (t : ℝ) : (R t).re = (Q t).re / (P t).re ∧ (R t).im = 0 := by
    simp [R,Complex.div_re,Complex.div_im,rp,rq,Complex.normSq_apply]
    by_cases h : (P t).re = 0
    · simp [h]
    field_simp
  have reg (t : ℝ) (ht : t ∈ Set.Icc a b) : AnalyticAt ℂ R (t:ℂ) :=
    (hq t trivial).div (hp t trivial) (of_real_ne (pos t ht))
  have hc : ContinuousOn (fun t : ℝ => (R t).re) (Set.Icc a b) := by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((reg t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hc
  have hpos (s : ℝ) (hs : s ∈ Set.Icc a b) : 0 < (R s).re ↔ 0 < (Q s).re := by
    rw [(hR s).1,lt_div_iff₀ (pos s hs),zero_mul]
  suffices hh : 0 < (R t).re from fun s hs => (hpos s hs).mp (hh.trans_le (hmin hs))
  by_contra! h
  have hin : t ∈ Set.Ioo a b := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl
      exact h.not_gt ((hpos _ ht).mpr ha)
    · rintro rfl
      exact h.not_gt ((hpos _ ht).mpr hb)
  have h0 : P t ≠ 0 := of_real_ne (pos t ht)
  rcases (reg t ht).eventually_constant_or_nhds_le_map_nhds with hd|hd
  · have he : Q = fun z => R t * P z := by
      apply AnalyticOnNhd.eq_of_eventuallyEq hq
        (show Entire (fun z => R t * P z) from fun z hz => analyticAt_const.mul (hp z hz))
        (z₀ := (t:ℂ))
      filter_upwards [hd,(hp t trivial).continuousAt.eventually_ne h0] with z hz hz0
      exact (div_eq_iff hz0).mp hz
    have eq : R a = R t := (div_eq_iff (of_real_ne (pos a (Set.left_mem_Icc.mpr hab.le)))).mpr
      (congrFun he a)
    have gt := (hpos a (Set.left_mem_Icc.mpr hab.le)).mpr ha
    rw [eq] at gt
    exact h.not_gt gt
  let S : Set ℂ := {z | z.re ∈ Set.Ioo a b ∧ P z ≠ 0}
  have hs : S ∈ 𝓝 (t:ℂ) := inter_mem
    (Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hin))
    ((hp t trivial).continuousAt.eventually_ne h0)
  have him : R '' S ∈ 𝓝 (R t) := hd (Filter.image_mem_map hs)
  have ht' : ((R t).re : ℂ) = R t := Complex.ext rfl (hR t).2.symm
  rw [← ht'] at him
  have hev := Complex.continuous_ofReal.continuousAt.preimage_mem_nhds him
  obtain ⟨y,hy,hy'⟩ := (Filter.Eventually.and
    (show ∀ᶠ y : ℝ in 𝓝[<] (R t).re, (y:ℂ) ∈ R '' S from nhdsWithin_le_nhds hev)
    (show ∀ᶠ y : ℝ in 𝓝[<] (R t).re, y < (R t).re from self_mem_nhdsWithin)).exists
  obtain ⟨z,hz,he⟩ := hy
  have im : z.im ≠ 0 := by
    intro hzi
    have hr : (z.re:ℂ) = z := Complex.ext rfl hzi.symm
    have hx : (R t).re ≤ (R (z.re:ℂ)).re := hmin (Set.Ioo_subset_Icc_self hz.1)
    rw [hr,he,ofReal_re] at hx
    exact hy'.not_ge hx
  apply hm (-y) (by linarith) z im
  rw [(div_eq_iff hz.2).mp he,ofReal_neg]
  ring

#print axioms interval
end RA18.Volume
