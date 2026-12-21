module
public import SP03.ConeSlopeWalls
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Section 5. Constancy of the order of a weighted rational function.
No condition on its leading coefficient at the endpoint is needed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open HahnSeries Slopes

theorem slope {δ : Derivation ℚ ℂ ℂ} {P Q : Polynomial F}
    (p : ∀ n : ℕ, differentiate 0 δ (P.coeff n) = (n:F) * P.coeff n)
    (q : ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n)
    (p0 : P.eval 0 ≠ 0) (q0 : Q.eval 0 ≠ 0)
    (n : ∀ r : ℚ, 1 ≤ r → P.eval (single r 1) ≠ 0 ∧ Q.eval (single r 1) ≠ 0)
    (h : ∀ r : ℚ, 1 < r → δ ((P.eval (single r 1) / Q.eval (single r 1)).leadingCoeff)=0) :
    (P.eval (single 1 1)/Q.eval (single 1 1)).order = (P.eval 0/Q.eval 0).order := by
  have e (r : ℚ) (b : 1 < r) :
      height P r - height Q r = (P.eval 0).order - (Q.eval 0).order := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using
      interior p q (P.coeff_zero_eq_eval_zero.trans_ne p0) n h b
  obtain ⟨a,b⟩ := n 1 le_rfl
  rw [order_divide a b,order_divide p0 q0]
  refine le_antisymm ?_ (endpoint_bound p q a (fun r k => (n r k.le).2) e)
  have v := endpoint_bound q p b (fun r k => (n r k.le).1)
    (c:=(Q.eval 0).order - (P.eval 0).order) (fun r k => by linarith [e r k])
  unfold height at v
  linarith

#print axioms slope
end SP03.Series.PoleVariation
end

