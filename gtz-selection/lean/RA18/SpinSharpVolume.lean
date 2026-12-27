module
public import RA18.SpinSharpShift
public import RA18.SpinSharpNear
public import RA18.SpinSharpIco
public import RA18.SpinSharpRoot
public import RA18.SpinSharpCells
public import RA18.SpinVariance
public import RA18.MomentScale
@[expose] public section
/-! Exact positivity interval for the Lewis-normalized cubic. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp

theorem rational (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (h : Bounds (X - sqr E) C) :
    0 < objective X C (61/67) ∨ (99/100 ≤ xx C ∧ var X ≤ 2) := by
  let P := X - sqr E
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := Relax.between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := Relax.between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := Relax.between_zero_and _ _
    (sub_nonneg.mpr h.nlo) (variance _ _ (P_symm X hx) (tr_k X hx) h)
  have he : (ell P C)^2 + (6-ell P C)*(ell P C-mm C)*n = enn P C := by
    linarith only [hn']
  unfold P at he
  rcases le_total (cutoff (usq C/6)) (var X) with hM|hM
  · left
    apply high_pos X C hx hc h hM
    have hv := Blend.close highTest_cover (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [← hl',← hp',h.ident,he] using hv
  rcases le_total 2 (var X) with hT|hT
  · left
    apply range_pos X C hx hc h 2 _ hT hM
    have hv := Blend.close mediumTest_cover (xx C) p l h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
    simpa only [mediumTest,← hl',← hp',h.ident,he] using hv
  rcases le_total (99/100) (xx C) with ha|ha
  · exact Or.inr ⟨ha,hT⟩
  left
  obtain ⟨x,hx₀,hx₁,hx'⟩ := Relax.between_zero_and _ _ h.xlo ha
  apply range_pos X C hx hc h 0 2 (var_nonneg X hx) hT
  have hv := Blend.close lowTest_cover x p l hx₀ hx₁ hp₀ hp₁ hl₀ hl₁ n hn₀ hn₁
  simpa only [← hx',← hl',← hp',h.ident,he] using hv

private lemma xx_scale (C : Mat) (t : ℝ) : xx (t • C) = t^2 * xx C := by
  simp only [xx,mean,trace_smul,smul_eq_mul]
  ring

variable {ι : Type} [Fintype ι]

theorem alternative (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ cut) :
    0 < objective (T A d) (R A d) s ∨
    Icosa.f s + s*(1-xx (R A d)) + var (T A d)/200 ≤ objective (T A d) (R A d) s := by
  let t := Real.sqrt (s / (61/67))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (61/67) := Real.sq_sqrt (by positivity)
  have h₂ := hs1.trans cut_upper.le
  have ht1 : t ≤ 1 := by nlinarith only [ht,h₂]
  have h := rational (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (61/67:ℝ) * (s / (61/67)) = s by ring] at h
  rcases h with h|⟨hx,hv⟩
  · exact Or.inl h
  right
  rw [xx_scale,ht] at hx
  have hr := bounds A d hd hs hb
  have hxx : 99/100 ≤ xx (R A d) := hx.trans
    (mul_le_of_le_one_left hr.xlo (by linarith only [h₂]))
  have h₁ : 9/10 ≤ s := by
    linarith only [hx,mul_le_of_le_one_right (show 0 ≤ s/(61/67) by positivity) hr.xhi]
  have hc : (R A d).IsSymm := by simpa using R_symm A d 1
  exact near _ _ (T_normal A d hb) hc hr _ h₁ (by linarith only [h₂]) hxx hv

theorem positive (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < cut) :
    0 < objective (T A d) (R A d) s := by
  rcases alternative A d hd hs hb s hs0 hs1.le with h|h
  · exact h
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (f_pos hs0 hs1)
      (mul_nonneg hs0 (sub_nonneg.mpr (bounds A d hd hs hb).xhi)))
    (div_nonneg (var_nonneg _ (T_normal A d hb)) (by norm_num))) h

theorem endpoint (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) :
    0 ≤ objective (T A d) (R A d) cut ∧
    (objective (T A d) (R A d) cut = 0 ↔
      R A d = 1 ∧ T A d = Icosa.tensor) := by
  have ha := T_normal A d hb
  have h := bounds A d hd hs hb
  have hu := mul_nonneg cut_pos.le (sub_nonneg.mpr h.xhi)
  have hv := var_nonneg _ ha
  have ht := alternative A d hd hs hb cut cut_pos.le le_rfl
  rw [cut_spec.2.2] at ht
  constructor
  · rcases ht with a|a <;> linarith only [a,hv,hu]
  constructor
  · intro he
    have hl := ht.resolve_left (not_lt.mpr he.le)
    have hx : xx (R A d) = 1 := by
      have e : cut * (1 - xx (R A d)) = 0 := by linarith only [he,hl,hu,hv]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left cut_pos.ne')).symm
    exact ⟨(lengths A d hd hs hb hx).2,
      tensor_of_zero _ ha (by linarith only [he,hl,hu,hv])⟩
  rintro ⟨hr,hT⟩
  rw [hr,hT,← Icosa.tensor_eq,← Icosa.isotropic,Icosa.value,cut_spec.2.2]

theorem universal_iff {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∀ (κ : Type) [Fintype κ] (A : Frame κ 3) (d : κ → ℝ),
      (∀ i, 0 < d i) → (∑ i, d i = 1) → Balanced A d →
        0 < objective (T A d) (R A d) s) ↔ s < cut := by
  constructor
  · intro h
    by_contra! hn
    have he := h (Fin 6) Icosa.A Icosa.d (by intro; norm_num [Icosa.d])
      (by norm_num [Icosa.d]) Icosa.balanced
    rw [Icosa.value] at he
    exact he.not_ge (f_nonpos hs' hn)
  exact fun h _ _ A d hd ht hb => positive A d hd ht hb s hs h

#print axioms positive
#print axioms endpoint
#print axioms universal_iff

end RA18.Fourth.Spin.Sharp
