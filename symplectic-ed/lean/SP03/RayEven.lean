module
public import SP03.RaySplit

/-! The coefficient functions are polynomials in the squared scale. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {i : ℕ} {P : Polynomial ℂ}

theorem reflected (P : Polynomial ℂ) (n : ℕ) :
    (P.comp (-X)).coeff n=(-1:ℂ)^n*P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q a b => rw [add_comp,coeff_add,a,b,coeff_add,mul_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,neg_pow,
      ← mul_assoc,← C_1,← C_neg,← C_pow,← map_mul,C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
    by_cases h : k=n <;> simp [h,mul_comm]

theorem squared_scale (a : AlgebraicIndependent ℚ (flat D))
    (h : Represents D ((distanceEliminant m).coeff i) P) :
    expand ℂ 2 (contract 2 P)=P := by
  obtain ⟨φ,v⟩ := specialize_line a parameter_trans
  have t : Transcendental ℂ (-parameter) := fun n => parameter_trans (by simpa using n.neg)
  obtain ⟨ψ,w⟩ := specialize_line a t
  have e : P.comp (-X)=P := by
    apply sub_eq_zero.mp
    apply (transcendental_iff.mp parameter_trans)
    rw [map_sub,aeval_comp,map_neg,aeval_X,h t w,h parameter_trans v,← Polynomial.coeff_map,
      ← Polynomial.coeff_map,line_even a parameter_trans v w,sub_self]
  ext n
  rw [coeff_expand (by decide : 0<2)]
  split_ifs with z
  · rw [coeff_contract (by decide : 2≠0),Nat.div_mul_cancel z]
  have u := reflected P n
  rw [e,show (-1:ℂ)^n= -1 from (Nat.odd_iff.mpr (by omega : n%2=1)).neg_one_pow,neg_one_mul] at u
  exact (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp u)).symm

theorem squared_polynomial (a : AlgebraicIndependent ℚ (flat D)) (i : ℕ) :
    ∃! Q : Polynomial ℂ, Represents D ((distanceEliminant m).coeff i) (expand ℂ 2 Q) := by
  obtain ⟨P,h,_⟩ := polynomial_coefficient a i
  refine ⟨contract 2 P,by dsimp only; rw [squared_scale a h]; exact h,fun R u => ?_⟩
  apply expand_injective (R:=ℂ) (by decide : 0<2)
  rw [squared_scale a h]
  exact unique_polynomial a u h

end SP03.Series.Ray
end
