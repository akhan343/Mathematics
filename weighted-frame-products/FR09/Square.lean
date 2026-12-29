module
public import FR09.Contraction
import Mathlib.Tactic

/-!
# The square contraction test

This is the analytic implication used by Colbrook's rational certificates.
The two-point remainder hypothesis gives the quadratic self-map estimate
upon setting the second argument to zero.
-/
@[expose] public section
noncomputable section
open Metric
open scoped NNReal

namespace FR09.Cert

/-- The approximate inverse and two strict scalar inequalities suffice for
an exact root in the closed ball. The norm can in particular be the sup norm. -/
theorem square_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (F : E → E) (J M : E →ₗ[ℝ] E) (D a b K r : ℝ)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hK : 0 ≤ K) (hr : 0 < r)
    (ha : ‖M (F 0)‖ ≤ a) (he : ∀ x, ‖x - M (J x)‖ ≤ b * ‖x‖)
    (hm : ∀ x, ‖M x‖ ≤ K * ‖x‖)
    (hF : ∀ x y, ‖F x - F y - J (x-y)‖ ≤ 16 * D * (‖x‖ + ‖y‖) * ‖x-y‖)
    (hself : a + b*r + 16*D*K*r^2 < r) (hcon : b + 32*D*K*r < 1) :
    ∃ x, ‖x‖ ≤ r ∧ F x = 0 := by
  have hb1 : b < 1 := by
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 32*D*K*r)).trans_lt hcon
  have hinj : Function.Injective (M.comp J) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change M (J x) = 0 at hx
    have h := he x
    rw [hx,sub_zero] at h
    by_contra hne
    exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_right hb1 (norm_pos_iff.mpr hne))
  have hsurj := (LinearMap.injective_iff_surjective (f := M.comp J)).mp hinj
  have hM : Function.Injective M := by
    apply (LinearMap.injective_iff_surjective (f := M)).mpr
    intro y
    obtain ⟨x,hx⟩ := hsurj y
    exact ⟨J x,hx⟩
  let T (x : E) := x - M (F x)
  have hT (x y : E) :
      ‖T x - T y‖ ≤ (b + 16*D*K*(‖x‖ + ‖y‖)) * ‖x-y‖ := by
    rw [show T x - T y = (x-y - M (J (x-y))) - M (F x - F y - J (x-y)) by
      simp only [T,map_sub]
      abel]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (he _) ((hm _).trans (mul_le_mul_of_nonneg_left (hF x y) hK))).trans
    exact le_of_eq (by ring)
  have hmap : Set.MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h := hT x 0
    rw [norm_zero,add_zero,sub_zero] at h
    have h₀ : ‖T 0‖ ≤ a := by simpa [T] using ha
    have h₁ : ‖T x - T 0‖ ≤ (b + 16*D*K*r)*r := h.trans (by gcongr)
    linarith [norm_sub_norm_le (T x) (T 0)]
  let c : ℝ≥0 := ⟨b + 32*D*K*r, by positivity⟩
  have hc : c < 1 := NNReal.coe_lt_one.mp hcon
  have hlip : LipschitzOnWith c T (closedBall 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    rw [dist_eq_norm,dist_eq_norm]
    apply (hT x y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change b + 16*D*K*(‖x‖ + ‖y‖) ≤ b + 32*D*K*r
    rw [show 32*D*K*r = 16*D*K*(r+r) by ring]
    gcongr
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmap
    (show ContractingWith c _ from ⟨hc,hlip.mapsToRestrict hmap⟩)
    (show (0 : E) ∈ closedBall 0 r by simpa using hr.le) (edist_ne_top _ _)
  change x - M (F x) = x at hfix
  exact ⟨x,mem_closedBall_zero_iff.mp hx,hM ((sub_eq_self.mp hfix).trans (map_zero M).symm)⟩

end FR09.Cert
