module

public import MF31.Form
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Select all points in a rotating open arc

The computation below is Lebesgue integration on one real period. The arc
half-width is πs. The pair inclusion probability is a triangular function
of geodesic distance.
-/
@[expose] public section

namespace MF31.Arc
open Real Set MeasureTheory intervalIntegral
noncomputable section

private def pick (r a x : ℝ) : ℝ := if cos r < cos (x-a) then 1 else 0

private lemma per (r a : ℝ) : Function.Periodic (pick r a) (2*π) := by
  intro x
  unfold pick
  rw [add_sub_right_comm, cos_add_two_pi]

private lemma short {r t : ℝ} (hr : 0 < r) (hs : r ≤ π/2) (ht : |t| ≤ 3*π/2) :
    cos r < cos t ↔ |t| < r := by
  rw [← cos_abs t]
  by_cases h : |t| ≤ π
  · exact strictAntiOn_cos.lt_iff_gt ⟨hr.le,by linarith⟩ ⟨abs_nonneg _,h⟩
  · have h' : cos |t| ≤ cos r := by
      rw [← cos_two_pi_sub |t|]
      exact strictAntiOn_cos.antitoneOn ⟨hr.le,by linarith⟩
        ⟨by linarith,by linarith⟩ (by linarith)
    exact iff_of_false (not_lt.mpr h') (by linarith)

private lemma nearby {r a b : ℝ} (hr : 0 < r) (hs : r ≤ π/2) (hab : |a-b| ≤ π) :
    (∫ x in (0:ℝ)..2*π, pick r a x * pick r b x) = max (2*r - arccos (cos (a-b))) 0 := by
  have hper : Function.Periodic (fun x => pick r a x * pick r b x) (2*π) :=
    (per r a).mul (per r b)
  have hπ := pi_pos
  have eq := hper.intervalIntegral_add_eq 0 (a-π)
  rw [zero_add, show a-π+2*π=a+π by ring] at eq
  rw [eq, integral_of_le (by linarith : a-π ≤ a+π)]
  let I := Ioo (a-r) (a+r) ∩ Ioo (b-r) (b+r)
  have hi : MeasurableSet I := measurableSet_Ioo.inter measurableSet_Ioo
  have he : EqOn (fun x => pick r a x * pick r b x) (I.indicator (fun _ => (1:ℝ)))
      (Ioc (a-π) (a+π)) := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := hx
    have ha : cos r < cos (x-a) ↔ x ∈ Ioo (a-r) (a+r) := by
      rw [short hr hs (by rw [abs_le]; constructor <;> linarith), abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    unfold pick
    by_cases m : x ∈ Ioo (a-r) (a+r)
    · obtain ⟨hm1,hm2⟩ := mem_Ioo.mp m
      obtain ⟨h1,h2⟩ := abs_le.mp hab
      have hb : cos r < cos (x-b) ↔ x ∈ Ioo (b-r) (b+r) := by
        rw [short hr hs (by rw [abs_le]; constructor <;> linarith), abs_lt, mem_Ioo]
        constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
      simp [I, Set.indicator, ha, hb, m]
    · simp [I, Set.indicator, ha, m]
  have sub : I ⊆ Ioc (a-π) (a+π) := by
    rintro x ⟨⟨h1,h2⟩,_⟩
    constructor <;> linarith
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator hi,
    inter_eq_self_of_subset_right sub, setIntegral_const, smul_eq_mul, mul_one,
    ← cos_abs (a-b), arccos_cos (abs_nonneg _) hab]
  unfold I
  rw [Ioo_inter_Ioo, volume_real_Ioo]
  rcases le_total a b with h|h
  · rw [max_eq_right (by linarith : a-r ≤ b-r), min_eq_left (by linarith : a+r ≤ b+r),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring_nf
  · rw [max_eq_left (by linarith : b-r ≤ a-r), min_eq_right (by linarith : b+r ≤ a+r),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring_nf

private theorem joint {s a b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (ha : |a| ≤ π) (hb : |b| ≤ π) :
    (∫ x in (0:ℝ)..2*π, pick (π*s) a x * pick (π*s) b x) =
    (2*π) * max (s-arccos (cos (a-b))/(2*π)) 0 := by
  have hr := mul_pos pi_pos hs
  have hh : π*s ≤ π/2 := by linarith [mul_le_mul_of_nonneg_left hs' pi_pos.le]
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*π by positivity), mul_zero, mul_sub,
    mul_div_cancel₀ _ (by positivity : 2*π ≠ 0), mul_assoc]
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  by_cases h1 : π < a-b
  · have eq : pick (π*s) b = pick (π*s) (b+2*π) := by
      funext x; unfold pick; rw [← sub_sub, cos_sub_two_pi]
    rw [eq, nearby hr hh (by rw [abs_le]; constructor <;> linarith), ← sub_sub, cos_sub_two_pi]
  by_cases h2 : a-b < -π
  · have eq : pick (π*s) b = pick (π*s) (b-2*π) := by
      funext x; unfold pick; rw [sub_sub_eq_add_sub, add_sub_right_comm, cos_add_two_pi]
    rw [eq, nearby hr hh (by rw [abs_le]; constructor <;> linarith),
      sub_sub_eq_add_sub, add_sub_right_comm, cos_add_two_pi]
  exact nearby hr hh (by rw [abs_le]; constructor <;> linarith)

private theorem single {s a : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (ha : |a| ≤ π) :
    (∫ x in (0:ℝ)..2*π, pick (π*s) a x) = 2*π*s := by
  have h := joint hs hs' ha ha
  have eq : ∀ x, pick (π*s) a x * pick (π*s) a x = pick (π*s) a x := by
    intro x; unfold pick; split <;> simp
  simpa only [eq, sub_self, cos_zero, arccos_one, zero_div, sub_zero, max_eq_left hs.le] using h

private lemma good (r a : ℝ) :
    IntervalIntegrable (pick r a) volume 0 (2*π) := by
  rw [intervalIntegrable_iff]
  have h : MeasurableSet {x | cos r < cos (x-a)} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1:ℝ)))).indicator h

private lemma good2 (r a b : ℝ) :
    IntervalIntegrable (fun x => pick r a x * pick r b x) volume 0 (2*π) := by
  have e : (fun x => pick r a x * pick r b x) =
      {x | cos r < cos (x-a)}.indicator (pick r b) := by
    funext x
    unfold pick
    by_cases h : cos r < cos (x-a) <;> simp [Set.indicator,h]
  rw [e, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (good r b)).indicator
    (measurableSet_lt measurable_const (by fun_prop))

variable {ι : Type} [Fintype ι]

private theorem sum_good {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume 0 (2*π)) :
    IntervalIntegrable (fun x => ∑ i, f i x) volume 0 (2*π) := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => h i)

/-- Integrating any strictly positive quadratic set function over equal-length
arcs yields a strictly positive linear inequality on its coefficients. -/
theorem arc_test (l : ι → ℝ) (G : ι → ι → ℝ) (D : ℝ)
    (hf : ∀ S : Finset ι, 0 < D - (∑ i ∈ S, l i) + ∑ i ∈ S, ∑ j ∈ S, G i j)
    (θ : ι → ℝ) (hθ : ∀ i, |θ i| ≤ π) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) :
    0 < D - s*(∑ i, l i) + ∑ i, ∑ j,
      max (s - arccos (cos (θ i - θ j))/(2*π)) 0 * G i j := by
  classical
  let F := fun i x => pick (π*s) (θ i) x
  let L := fun x => ∑ i, F i x * l i
  let H := fun x => ∑ i, ∑ j, F i x * F j x * G i j
  have il (i : ι) : IntervalIntegrable (fun x => F i x * l i) volume 0 (2*π) :=
    (good _ _).mul_const _
  have ih (i j : ι) :
      IntervalIntegrable (fun x => F i x * F j x * G i j) volume 0 (2*π) :=
    (good2 _ _ _).mul_const _
  have intL : IntervalIntegrable L volume 0 (2*π) := sum_good il
  have intH : IntervalIntegrable H volume 0 (2*π) := sum_good (fun i => sum_good (ih i))
  have hpos (x : ℝ) : 0 < D - L x + H x := by
    let S := Finset.univ.filter (fun i => cos (π*s) < cos (x-θ i))
    have hl : (∑ i ∈ S, l i) = L x := by
      simp [S,L,F,pick,Finset.sum_filter]
    have hh : (∑ i ∈ S, ∑ j ∈ S, G i j) = H x := by
      simp only [S,H,F,pick,Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split
      · simp
      · simp
    exact hl ▸ hh ▸ hf S
  have hπ : 0 < 2*π := by positivity
  have p : 0 < ∫ x in (0:ℝ)..2*π, D - L x + H x := by
    rw [integral_of_le hπ.le]
    have hi : IntervalIntegrable (fun x => D - L x + H x) volume 0 (2*π) :=
      (intervalIntegrable_const.sub intL).add intH
    rw [intervalIntegrable_iff, uIoc_of_le hπ.le] at hi
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall
      (fun x => (hpos x).le)) hi).mpr
    have hu : Function.support (fun x => D - L x + H x) = univ :=
      Set.eq_univ_of_forall (fun x => (hpos x).ne')
    rw [hu, univ_inter, Real.volume_Ioc]
    positivity
  rw [integral_add (intervalIntegrable_const.sub intL) intH,
      integral_sub intervalIntegrable_const intL, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at p
  unfold L H at p
  rw [integral_finsetSum (fun i _ => il i),
      integral_finsetSum (fun i _ => sum_good (ih i))] at p
  simp_rw [integral_finsetSum (fun j _ => ih _ j), intervalIntegral.integral_mul_const] at p
  unfold F at p
  simp only [joint hs hs' (hθ _) (hθ _), single hs hs' (hθ _)] at p
  apply pos_of_mul_pos_right _ hπ.le
  simpa only [mul_add, mul_sub, Finset.mul_sum, mul_assoc] using p

end
end MF31.Arc
