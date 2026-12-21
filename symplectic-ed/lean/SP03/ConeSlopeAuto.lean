module
public import SP03.ConeSlope

/-! Nonvanishing at the constant specialization suffices to make the
weighted quotient well-defined at every monomial specialization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open HahnSeries

variable {δ : Derivation ℚ ℂ ℂ} {P Q : Polynomial F}

theorem weighted_eval_ne_zero
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (p0 : P.eval 0 ≠ 0) (r : ℚ) : P.eval (single r 1) ≠ 0 := by
  intro z
  have e := coeff_vanish p (t:=(P.coeff 0).order) (r:=r) (by rw [z,coeff_zero]) 0
  rw [Nat.cast_zero,zero_mul,sub_zero,coeff_order_eq_zero,Polynomial.coeff_zero_eq_eval_zero] at e
  exact p0 e

theorem slope_auto
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (q : ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n)
    (p0 : P.eval 0 ≠ 0) (q0 : Q.eval 0 ≠ 0)
    (h : ∀ r : ℚ, 1 < r → δ ((P.eval (single r 1) / Q.eval (single r 1)).leadingCoeff)=0) :
    (P.eval (single 1 1)/Q.eval (single 1 1)).order = (P.eval 0/Q.eval 0).order :=
  slope p q p0 q0 (fun r _ => ⟨weighted_eval_ne_zero p p0 r,weighted_eval_ne_zero q q0 r⟩) h

#print axioms slope_auto

end SP03.Series.PoleVariation
end

