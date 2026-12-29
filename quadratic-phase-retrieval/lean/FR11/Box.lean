module
public import FR11.Frame

/-!
# Coordinate averages on the parameter box

The key lemma `avg_indep` uses the fundamental theorem on a rectangle, with
Fubini to interchange its sides. No derivative is passed under an integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FR11.Cart

def ev (i : Fin 4) (t : ℝ) (f : P → ℝ) (p : P) : ℝ :=
  f (Function.update p i t)

def avg (i : Fin 4) (f : P → ℝ) (p : P) : ℝ :=
  ∫ t in (0 : ℝ)..1, ev i t f p

private theorem cont_update (i : Fin 4) :
    Continuous (fun x : P × ℝ => Function.update x.1 i x.2) :=
  continuous_update i

theorem ev_cont (i : Fin 4) (t : ℝ) {f : P → ℝ} (hf : Continuous f) :
    Continuous (ev i t f) :=
  hf.comp ((cont_update i).comp (continuous_id.prodMk continuous_const))

private theorem cont_line (i : Fin 4) (p : P) {f : P → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ => ev i t f p) :=
  hf.comp ((cont_update i).comp (continuous_const.prodMk continuous_id))

theorem avg_cont (i : Fin 4) {f : P → ℝ} (hf : Continuous f) :
    Continuous (avg i f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p t => ev i t f p) (hf.comp (cont_update i)) 0 1

theorem avg_add (i : Fin 4) {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg i (f + g) = avg i f + avg i g := by
  funext p
  exact intervalIntegral.integral_add ((cont_line i p hf).intervalIntegrable 0 1)
    ((cont_line i p hg).intervalIntegrable 0 1)

theorem avg_sub (i : Fin 4) {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg i (f - g) = avg i f - avg i g := by
  funext p
  exact intervalIntegral.integral_sub ((cont_line i p hf).intervalIntegrable 0 1)
    ((cont_line i p hg).intervalIntegrable 0 1)

theorem avg_mul (i : Fin 4) {f : P → ℝ} (hf : ∀ p t, ev i t f p = f p) (g : P → ℝ) :
    avg i (f * g) = f * avg i g := by
  funext p
  change (∫ t in (0 : ℝ)..1, ev i t f p * ev i t g p) = f p * avg i g p
  simp_rw [hf p]
  exact intervalIntegral.integral_const_mul _ _

theorem avg_const (i : Fin 4) {f : P → ℝ} (hf : ∀ p t, ev i t f p = f p) :
    avg i f = f := by
  funext p
  simp [avg, hf, intervalIntegral.integral_const]

theorem avg_fixed (i : Fin 4) (f : P → ℝ) :
    ∀ p t, ev i t (avg i f) p = avg i f p := by
  intro p t
  simp [avg, ev, Function.update_idem]

theorem avg_ev (i j : Fin 4) (t : ℝ) (h : i ≠ j) (f : P → ℝ) :
    avg i (ev j t f) = ev j t (avg i f) := by
  funext p
  simp only [avg, ev, Function.update_comm h]

private theorem rectangle (i j : Fin 4) (h : i ≠ j) (a b : ℝ)
    {f : P → ℝ} (hf : Continuous f) (p : P) :
    (∫ s in (0 : ℝ)..1, ∫ t in a..b, ev i s (ev j t f) p) =
      ∫ t in a..b, ev j t (avg i f) p := by
  have hcont : Continuous (Function.uncurry (fun s t : ℝ => ev i s (ev j t f) p)) := by
    exact hf.comp ((cont_update j).comp
      (((cont_update i).comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_snd))
  have hint : IntegrableOn (Function.uncurry (fun s t : ℝ => ev i s (ev j t f) p))
      (uIoc 0 1 ×ˢ uIoc a b) := by
    exact (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hint]
  simp only [avg, ev, Function.update_comm h]

theorem avg_comm (i j : Fin 4) {f : P → ℝ} (hf : Continuous f) :
    avg i (avg j f) = avg j (avg i f) := by
  by_cases h : i = j
  · rw [h]
  funext p
  exact rectangle i j h 0 1 hf p

private theorem cont_partial (i : Fin 4) {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (pd i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem ftc (i : Fin 4) (a b : ℝ) {f : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : P) :
    (∫ t in a..b, ev i t (pd i f) p) = ev i b f p - ev i a f p := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => ev i t f p) (fun t _ => ?_)
    ((cont_line i p (cont_partial i hf)).intervalIntegrable a b)
  exact ((hf.differentiable (by simp)) (Function.update p i t)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_update p i t)

theorem avg_pd (i : Fin 4) {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    avg i (pd i f) = ev i 1 f - ev i 0 f := by
  funext p
  exact ftc i 0 1 hf p

theorem fixed_of_pd_zero {f : P → ℝ} (i : Fin 4)
    (hf : ContDiff ℝ ∞ f) (h : pd i f = 0) :
    ∀ p t, ev i t f p = f p := by
  intro p t
  have ht := ftc i (p i) t hf p
  rw [h] at ht
  simpa [ev, sub_eq_zero] using ht.symm

theorem avg_indep (i j : Fin 4) {f g : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : pd j f = pd i g) (hp : ev i 1 g = ev i 0 g) :
    ∀ p t, ev j t (avg i f) p = avg i f p := by
  by_cases h : i = j
  · subst j
    exact avg_fixed i f
  intro p t
  have hz : avg i (ev j t f - ev j (p j) f) p = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..1, ∫ u in p j..t, ev i s (ev j u (pd j f)) p := by
        apply intervalIntegral.integral_congr
        intro s _
        exact (ftc j (p j) t hf (Function.update p i s)).symm
      _ = ∫ u in p j..t, ev j u (avg i (pd j f)) p :=
        rectangle i j h (p j) t (cont_partial j hf) p
      _ = 0 := by simp [he, avg_pd i hg, hp, ev]
  rw [avg_sub i (ev_cont j t hf.continuous) (ev_cont j (p j) hf.continuous),
    avg_ev i j t h, avg_ev i j (p j) h, Pi.sub_apply, sub_eq_zero] at hz
  simpa [ev] using hz

#print axioms avg_comm
#print axioms avg_pd
#print axioms fixed_of_pd_zero
#print axioms avg_indep

end FR11.Cart
