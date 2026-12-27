module
public import RA18.LongMoments
@[expose] public section
/-!
A transfer from degree three to arbitrary degree. For large r the root
lower bound reaches 54/(19r) if a relaxed cubic test is also available.
-/
open Polynomial Finset
noncomputable section
namespace RA18.Volume
open Long

private lemma descend_model (r : ℕ) (hr : 8 ≤ r) (M : ℕ → ℝ) (t S D K : ℝ)
    (e1 : 3*t*M (r-1) = M r * (r*E1 r S))
    (e2 : 6*t^2*M (r-2) = M r * ((r:ℝ)*(r-1)*E2 r S D))
    (e3 : 6*t^3*M (r-3) = M r * ((r:ℝ)*(r-1)*(r-2)*E3 r S D K)) :
    (∀ x : ℝ, desc3 r M (t*x) = M r * cubic r S D K x) ∧
    M r - (t*(12/13))*M (r-1)/r = M r * (1-12/13*(E1 r S/3)) ∧
    ∀ A : ℝ, A*6*t^2*M (r-2)/((r:ℝ)*(r-1)) = M r * (A*E2 r S D) := by
  have hrr : 8 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hr1 : 0 < (r:ℝ)-1 := by linarith
  have hr2 : 0 < (r:ℝ)-2 := by linarith
  have a (x : ℝ) : 3*(t*x)*M (r-1)/r = M r * (E1 r S*x) := by
    rw [div_eq_iff hr0.ne']
    linarith only [congrArg (fun u : ℝ => u*x) e1]
  have b (x : ℝ) : 6*(t*x)^2*M (r-2)/((r:ℝ)*(r-1)) = M r * (E2 r S D*x^2) := by
    rw [div_eq_iff (mul_pos hr0 hr1).ne']
    linarith only [congrArg (fun u : ℝ => u*x^2) e2]
  have c (x : ℝ) : 6*(t*x)^3*M (r-3)/((r:ℝ)*(r-1)*(r-2)) = M r * (E3 r S D K*x^3) := by
    rw [div_eq_iff (mul_pos (mul_pos hr0 hr1) hr2).ne']
    linarith only [congrArg (fun u : ℝ => u*x^3) e3]
  refine ⟨fun x => ?_,?_,fun A => ?_⟩
  · rw [desc3,a,b,c,cubic]
    ring
  · field_simp
    linarith only [e1]
  · rw [div_eq_iff (mul_pos hr0 hr1).ne']
    linarith only [congrArg (fun u : ℝ => u*A) e2]

set_option maxHeartbeats 700000 in
theorem long_transfer (r : ℕ) (hr : 8 ≤ r) (M : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (hreal : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j ∈ range (r+1), (-z)^(r-j) * (M j : ℂ)) ≠ 0)
    (hp : ∀ x : ℝ, x ≤ 0 → 0 < ∑ j ∈ range (r+1), (-x)^(r-j) * M j)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ 7/(8*b) → 0 < M r - x*M (r-1)/r)
    (h3 : ∀ x : ℝ, 0 ≤ x → x ≤ 7/(8*b) → 0 < desc3 r M x)
    (hq : ∀ x : ℝ, 0 ≤ x → x ≤ 18/(19*b) →
      0 < desc3 r M x + (1/5)*6*x^2*M (r-2)/((r:ℝ)*(r-1))) :
    ∀ x : ℝ, x ≤ 54/(19*(r:ℝ)*b) → 0 < ∑ j ∈ range (r+1), (-x)^(r-j)*M j := by
  intro x hx
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hp x hx0
  by_contra! hn
  have hf : (coeffPoly r M).Splits := by
    apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
    intro z hz
    have hz' : ((coeffPoly r M).map Complex.ofRealHom).eval z = 0 := isRoot_of_mem_roots hz
    rw [coeff_map] at hz'
    have hzi : z.im = 0 := by_contra fun h => hreal z h hz'
    exact ⟨z.re,Complex.ext rfl hzi.symm⟩
  have hp' (u : ℝ) (hu : u ≤ 0) : 0 < (coeffPoly r M).eval u := by
    rw [coeff_eval]
    exact hp u hu
  obtain ⟨a,hax,hz⟩ := intermediate_value_Icc' hx0.le (coeffPoly r M).continuous.continuousOn
    (show 0 ∈ Set.Icc ((coeffPoly r M).eval x) ((coeffPoly r M).eval 0) from
      ⟨by rw [coeff_eval]; exact hn,(hp' 0 le_rfl).le⟩)
  change (coeffPoly r M).eval a = 0 at hz
  have ap : 0 < a := lt_of_not_ge fun e => (hp' a e).ne' hz
  let t := (r:ℝ)*a/3
  have hr' : 8 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 18/(19*b) := by
    rw [le_div_iff₀ (by positivity : 0 < 19*b)]
    have h := hax.2.trans hx
    rw [le_div_iff₀ (by positivity : 0 < 19*(r:ℝ)*b)] at h
    unfold t
    linarith only [h]
  have hbnd (z : ℝ) (hz : z ≤ 12/13) : t*z ≤ 7/(8*b) := by
    apply (mul_le_mul_of_nonneg_left hz ht.le).trans
    apply (mul_le_mul_of_nonneg_right ht' (by norm_num : (0:ℝ) ≤ 12/13)).trans
    field_simp
    norm_num
  obtain ⟨S,D,K,hS,hD,hK,e1,e2,e3⟩ := obtain_moments r hr M a t ap rfl hf hz hp'
  obtain ⟨hd,hlin,hquad⟩ := descend_model r hr M t S D K e1 e2 e3
  have hm : 0 < M r := by simpa using h1 0 le_rfl (by positivity)
  have hL := h1 (t*(12/13)) (by positivity) (hbnd _ le_rfl)
  rw [hlin] at hL
  have hF (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ 12/13) : 0 < cubic r S D K z := by
    have h := h3 (t*z) (mul_nonneg ht.le hz0) (hbnd z hz)
    rw [hd] at h
    exact pos_of_mul_pos_right h hm.le
  have hE := exclusion r S D K (1/5) hr' hS hD hK (by norm_num) rfl (pos_of_mul_pos_right hL hm.le) hF
  have h := hq t ht.le ht'
  have hdd := hd 1
  rw [mul_one] at hdd
  rw [hdd,hquad,← mul_add] at h
  exact hE.not_gt (pos_of_mul_pos_right h hm.le)

#print axioms long_transfer
end RA18.Volume
