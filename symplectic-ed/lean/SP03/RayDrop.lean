module
public import SP03.RayWeights

/-! Reduction of the entire shifted product after removing the exact power at infinity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {h : ℂ} {P : ℂ[X][Y]}

def lineWeight (h : ℂ) (x : Branches D) := 2-lost h x

theorem linear_lift (a : AlgebraicIndependent ℚ (flat D)) (x : Branches D) (h : ℂ) :
    ∃ L : Polynomial integral, L.map reduction≠0 ∧
      L.map integral.subtype=C (parameter^(lineWeight h x)) *
        (X + C (HahnSeries.C h * parameter⁻¹^2) - C (value (rescaled D) x.val)) := by
  obtain ⟨u,e,r⟩ := weight_lift a x h
  let L := C (time^(lineWeight h x)) * X + C u
  refine ⟨L,?_,?_⟩
  · intro z
    by_cases t : lost h x<2
    · have w := congrArg (eval 0) z
      simp [L] at w
      exact r t w
    have w := congrArg (fun f : Polynomial ℂ => f.coeff 1) z
    simp [L,lineWeight,tsub_eq_zero_of_le (le_of_not_gt t)] at w
  have k : u.val=parameter^(lineWeight h x) *
      (HahnSeries.C h * parameter⁻¹^2 - value (rescaled D) x.val) := by
    rw [e,scaledValue,price_scale,div_eq_iff (pow_ne_zero _ nonzero)]
    rw [mul_right_comm,← pow_add,show lineWeight h x+lost h x=2 from
      Nat.sub_add_cancel (lost_le _ _),inv_pow]
    rw [mul_sub,mul_comm (parameter^2),mul_assoc,mul_comm ((parameter^2)⁻¹),
      mul_inv_cancel₀ (pow_ne_zero _ nonzero),mul_one,mul_comm (parameter^2)]
  unfold L
  rw [Polynomial.map_add,Polynomial.map_mul,map_C,map_X,map_C,add_sub_assoc,
    mul_add,← map_sub,← map_mul]
  have j : integral.subtype u=parameter^(lineWeight h x) *
      (HahnSeries.C h * parameter⁻¹^2 - value (rescaled D) x.val) := k
  rw [j,map_pow]
  rfl

theorem leading_product (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P) (h : ℂ) :
    ∃ (e : Fin (edDegree m) ≃ Branches D) (L : Polynomial integral),
      L.map reduction ≠ 0 ∧ L.map integral.subtype =
      C (parameter^(∑ i, lineWeight h (e i))) * sectionAt parameter⁻¹ (shift P h) := by
  obtain ⟨φ,g⟩ := blowup_embedding a
  have t : Transcendental ℂ parameter⁻¹ := fun n => parameter_trans (IsAlgebraic.inv_iff.mp n)
  obtain ⟨v,q⟩ := line_split a t (φ:=φ) g
  let e : Fin (edDegree m) ≃ Branches D := v
  choose L w z using fun i => linear_lift a (e i) h
  refine ⟨e,∏ i, L i,?_,?_⟩
  · rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => w i
  rw [Polynomial.map_prod,shift_image,b t g,q,valueProduct,prod_comp]
  simp only [z,Finset.prod_mul_distrib,← map_prod,← Finset.prod_pow_eq_pow_sum,sub_comp,X_comp,C_comp]
  rfl


theorem swapped_degree {R : ℂ[X][Y]} {n : ℕ} {L : Polynomial integral}
    (l : L.map reduction ≠ 0)
    (e : L.map integral.subtype=C (parameter^n)*sectionAt parameter⁻¹ R) :
    (Bivariate.swap R).natDegree=n := by
  have c (i) : (R.coeff i).natDegree≤n ∧ (L.map reduction).coeff i=(R.coeff i).coeff n := by
    rw [Polynomial.coeff_map]
    apply at_infinity (R.coeff i) (L.coeff i)
    change integral.subtype (L.coeff i)=_
    rw [← Polynomial.coeff_map,e,coeff_C_mul,section_coeff,mul_comm]
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext i
    rw [swap_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt ((c i).1.trans_lt hk)]
  apply le_natDegree_of_ne_zero
  intro z
  apply l
  ext i
  rw [(c i).2,← swap_coeff,z]

theorem loss_formula (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P) (h : ℂ) :
    ∃ e : Fin (edDegree m) ≃ Branches D,
      (levelPoly P h).natDegree + (∑ i, lost h (e i)) = 2*edDegree m := by
  obtain ⟨e,L,v,f⟩ := leading_product a b h
  refine ⟨e,?_⟩
  have w : (levelPoly P h).natDegree = (Bivariate.swap (shift P h)).natDegree :=
    natDegree_map_eq_of_injective (f:=(aeval parameter).toRingHom)
      (transcendental_iff_injective.mp parameter_trans) _
  rw [w,swapped_degree v f,← Finset.sum_add_distrib]
  simp only [lineWeight,Nat.sub_add_cancel (lost_le _ _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_comm]

end SP03.Series.Ray
end
