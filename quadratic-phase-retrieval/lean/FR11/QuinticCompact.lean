module
public import FR11.QuinticTube

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

def pairs : Set (V × V) :=
  (Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1) ∩ {p | p.1 5 = 0}

theorem pairs_compact : IsCompact pairs :=
  ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

theorem choose_shift {c : ℂ} (hc : GoodAngle c) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ p ∈ pairs, valid c (s,p) := by
  have h : ({0} : Set ℝ) ×ˢ pairs ⊆ {p | valid c p} := by
    rintro ⟨s,x,y⟩ ⟨(rfl : s = 0), ⟨hx,hy⟩,hx'⟩
    by_cases ho : out 0 x y = 0
    · have hn : x ≠ 0 := by intro he; simp [he] at hx
      have hm : y ≠ 0 := by intro he; simp [he] at hy
      have ht := first_ne hn hm ho
      exact .inr ⟨ht, initial_gap hc ht (eqs ht hx' ho)⟩
    · exact .inl ho
  obtain ⟨u,v,hu,_,hu0,hv,hs⟩ :=
    generalized_tube_lemma isCompact_singleton pairs_compact (open_valid c) h
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hu 0 (hu0 rfl)
  have hp : r/2 ∈ u := by
    apply hr'
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨r/2, by positivity, fun p h => hs (show (r/2,p) ∈ u ×ˢ v from ⟨hp,hv h⟩)⟩

def L (c : ℂ) (s : ℝ) (x : V) :=
  c * (x 2 + (s : ℂ)^3*x 0 + (s : ℂ)^2*x 4 + (s : ℂ)*x 5)

theorem scaled_L (c : ℂ) (s r : ℝ) (x : V) : L c s (r • x) = r*L c s x := by
  simp [L, Complex.real_smul]
  ring

theorem unit_sep {c : ℂ} {s : ℝ} (hs : s ≠ 0) (h : ∀ p ∈ pairs, valid c (s,p))
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : out s x y = 0)
    (hx5 : x 5 = 0) : (L c s x * L c s y).im ≠ 0 := by
  have hp : (x,y) ∈ pairs := ⟨⟨by simpa using hx, by simpa using hy⟩, hx5⟩
  obtain ⟨ht,hg⟩ := (h _ hp).resolve_left (not_not.mpr ho)
  have hb := gap_sep hs (eqs ht hx5 ho) hg
  obtain ⟨hx0,hy0⟩ := mul_ne_zero_iff.mp ht
  unfold sep at hb
  convert hb using 2
  unfold L
  rw [hx5]
  field_simp
  ring

def Works (c : ℂ) (s : ℝ) : Prop :=
  c ≠ 0 ∧ ∀ x y : V, out s x y = 0 → (L c s x * L c s y).im = 0 → x = 0 ∨ y = 0

theorem exists_works : ∃ c s, Works c s := by
  obtain ⟨c,hc⟩ := exists_angle
  obtain ⟨s,hs,h⟩ := choose_shift hc
  refine ⟨c,s,hc.ne,?_⟩
  have hh (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (ho : out s x y = 0)
      (hm : (L c s x * L c s y).im = 0) (h5 : x 5 = 0) : False := by
    let r : ℝ := ‖x‖⁻¹
    let t : ℝ := ‖y‖⁻¹
    apply unit_sep hs h (x := r • x) (y := t • y)
    · rw [norm_smul, show r = ‖x‖⁻¹ from rfl, norm_inv, norm_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.mpr hx)]
    · rw [norm_smul, show t = ‖y‖⁻¹ from rfl, norm_inv, norm_norm, inv_mul_cancel₀
        (norm_ne_zero_iff.mpr hy)]
    · rw [smul, symm, smul, symm, ho, smul_zero, smul_zero]
    · simp [h5]
    · rw [scaled_L, scaled_L, mul_mul_mul_comm, ← ofReal_mul, mul_im, hm, ofReal_im]
      ring
  intro x y ho hm
  by_contra! hn
  have h5 : x 5 * y 5 = 0 := congrFun ho 9
  rcases mul_eq_zero.mp h5 with hx|hy
  · exact hh x y hn.1 hn.2 ho hm hx
  · exact hh y x hn.2 hn.1 (by rw [symm];exact ho) (by rw [mul_comm];exact hm) hy

#print axioms exists_works
end FR11.Quintic
