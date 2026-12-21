module
public import SP03.ConeSlopeEigens

/-! Affine lines supporting the order of a polynomial evaluated at a Hahn
monomial. At a parameter with constant leading ratio, each line attaining
the numerator minimum has the same index as a denominator minimizer. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open HahnSeries
set_option maxHeartbeats 950000

namespace Slopes

variable {δ : Derivation ℚ ℂ ℂ} {P Q : Polynomial F} {r : ℚ} {n : ℕ}

def height (P : Polynomial F) (r : ℚ) := (P.eval (single r 1)).order
def line (P : Polynomial F) (n : ℕ) (r : ℚ) := (P.coeff n).order + (n:ℚ)*r

structure Active (P : Polynomial F) (r : ℚ) (n : ℕ) : Prop where
  nz : P.coeff n ≠ 0
  hit : height P r = line P n r

theorem height_le (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (k : P.coeff n ≠ 0) (r : ℚ) : height P r ≤ line P n r := by
  apply order_le_of_coeff_ne_zero
  intro z
  have t := coeff_vanish p z n
  rw [line,add_sub_cancel_right,coeff_order_eq_zero] at t
  exact k t

theorem active_of_coeff (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (u : (P.coeff n).coeff (height P r - (n:ℚ)*r) ≠ 0) : Active P r n := by
  have k := ne_zero_of_coeff_ne_zero u
  refine ⟨k,le_antisymm (height_le p k r) ?_⟩
  exact le_sub_iff_add_le.mp (order_le_of_coeff_ne_zero u)

theorem active_some (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (k : P.eval (single r 1) ≠ 0) : ∃ n, Active P r n := by
  by_contra! h
  apply k
  apply coeff_order_eq_zero.mp
  rw [expand_at P r _ (d:=P.natDegree+1) (by omega)]
  apply Finset.sum_eq_zero
  intro n _
  exact by_contradiction fun e => h n (active_of_coeff p e)

theorem active_transfer
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (q : ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n)
    (l : Q.eval (single r 1) ≠ 0)
    (c : δ ((P.eval (single r 1) / Q.eval (single r 1)).leadingCoeff)=0)
    (a : Active P r n) : Active Q r n := by
  have t := congrArg HahnSeries.leadingCoeff
    (div_mul_cancel₀ (P.eval (single r 1)) l)
  rw [HahnSeries.leadingCoeff_mul] at t
  have b : (P.eval (single r 1)).coeff (height P r) =
      (P.eval (single r 1) / Q.eval (single r 1)).leadingCoeff *
      (Q.eval (single r 1)).coeff (height Q r) := by
    simpa only [height,leadingCoeff_eq] using t.symm
  have u := coeff_compare p q c b n
  rw [a.hit,line,add_sub_cancel_right] at u
  apply active_of_coeff q
  intro e
  rw [e,mul_zero] at u
  exact a.nz (coeff_order_eq_zero.mp u)

theorem minimum_active (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (k : P.eval (single r 1) ≠ 0) (nz : P.coeff n ≠ 0)
    (h : ∀ j, P.coeff j ≠ 0 → line P n r ≤ line P j r) : Active P r n := by
  obtain ⟨j,a⟩ := active_some p k
  exact ⟨nz,le_antisymm (height_le p nz _) ((h j a.nz).trans a.hit.ge)⟩

theorem order_divide {x y : F} (p : x ≠ 0) (q : y ≠ 0) :
    (x/y).order = x.order-y.order := by
  apply eq_sub_iff_add_eq.mpr
  rw [← order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr (div_ne_zero p q))
    (leadingCoeff_ne_zero.mpr q)),div_mul_cancel₀ _ q]

end Slopes
end SP03.Series.PoleVariation
end

