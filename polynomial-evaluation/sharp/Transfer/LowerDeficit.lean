module

public import Transfer.LowerBridge
public import TaperedConstruction.Forward

/-!
# The constructive side of the deficit bound

Transfer the real straight-line programs of Xu and Wang to the MF25 model.
The estimates hold simultaneously for every lower degree, independently
of any proposed monotonicity principle for dense evaluation.
-/

@[expose] public section

namespace MF25
open Polynomial Filter MultiplicationBudget
open SecondTerm TaperedConstruction

/-- A single degree cap with exact computations for all lower degrees.
The existence of r encodes a lower bound on d without rounding a real threshold. -/
theorem construction_through :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℕ,
      (m:ℝ)^2 - (m:ℝ)^2 / (Real.logb 2 m + Real.logb 2 (Real.logb 2 m)) -
        48 * ((m:ℝ)^2 / Real.logb 2 m ^ 2) ≤ r ∧
      r ≤ d m ∧ ∀ p : ℝ[X], p.natDegree ≤ r → Can m p := by
  filter_upwards [capped_through] with m h
  obtain ⟨r,hr,_,hp⟩ := h
  refine ⟨r,hr,?_,?_⟩
  · rw [d_eq_XuWang]
    exact hp.le_boundary.1
  · intro p hpr
    obtain ⟨n,hn,prog⟩ := hp p hpr
    exact Transfer.can_iff.mpr ⟨n,hn,prog.computes⟩

/-- In particular the concrete coefficient 1 already suffices for
the one-term lower bound at every sufficiently large budget. -/
theorem construction_log :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℕ,
      (m:ℝ)^2 - (m:ℝ)^2 / Real.logb 2 m ≤ r ∧
      r ≤ d m ∧ ∀ p : ℝ[X], p.natDegree ≤ r → Can m p := by
  have hv : Tendsto V atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp T_atTop
  filter_upwards [construction_through, expansion_error, hv.eventually_ge_atTop 49] with m h e v
  obtain ⟨r,hr,hd,hp⟩ := h
  refine ⟨r,?_,hd,hp⟩
  change (m:ℝ)^2 - leading m - 48 * scale m ≤ r at hr
  change (m:ℝ)^2 - (m:ℝ)^2 / T m ≤ r
  have w := mul_le_mul_of_nonneg_left v (show 0 ≤ scale m by unfold scale; positivity)
  rw [expansion] at e
  rw [scale] at w hr e
  rw [div_mul_eq_mul_div _ _ (V m)] at w
  linarith only [hr,e,w]

theorem deficit_le_log :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^2 - d m ≤ (m:ℝ)^2 / Real.logb 2 m := by
  filter_upwards [construction_log] with m h
  obtain ⟨r,hr,hd,_⟩ := h
  have he : (r:ℝ) ≤ d m := by exact_mod_cast hd
  linarith only [hr,he]

#print axioms MF25.construction_through
#print axioms MF25.construction_log
#print axioms MF25.deficit_le_log

end MF25
