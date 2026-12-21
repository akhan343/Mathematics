module
public import SP03.FiberParameters
public import SP03.PrimeDenominators

/-! The ideal along a polynomial arc is saturated with respect to the parameter at a finite fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}

abbrev ArcRing := Polynomial ℂ
variable {U : Mat m ArcRing} {D : ComplexMat m}


theorem polynomial_factor {p : PrimeFiber.Pol m ArcRing}
    (h : MvPolynomial.map Polynomial.constantCoeff p=0) : C Polynomial.X ∣ p := by
  rw [p.as_sum]
  apply Finset.dvd_sum
  intro i _
  have t : Polynomial.X ∣ p.coeff i := by
    rw [Polynomial.X_dvd_iff,← Polynomial.constantCoeff_apply,← MvPolynomial.coeff_map,
      h,AddMonoidAlgebra.coeff_zero]; rfl
  obtain ⟨b,u⟩ := t
  rw [u,← C_mul_monomial]
  exact dvd_mul_right _ _

theorem skew_cancel {ι : Type} [Fintype ι] {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (g : ι → R) (B : ι → ι → R) (e : ∀ i j,B i j= -B j i) :
    ∑ i,(∑ j,g j*B i j)*g i=0 := by
  apply add_self_eq_zero.mp
  apply eq_neg_iff_add_eq_zero.mp
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [e j i]
  ring

theorem arc_saturated (a : Polynomial.constantCoeff.mapMatrix U=D)
    (f : Finite {Y // critical D Y}) {p : PrimeFiber.Pol m ArcRing}
    (h : C Polynomial.X*p ∈ ideal U) : p ∈ ideal U := by
  obtain ⟨x,b⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have z := congrArg (MvPolynomial.map Polynomial.constantCoeff) b
  simp only [map_sum,map_mul,PrimeFiber.map_equations Polynomial.constantCoeff U,a,map_C,show Polynomial.constantCoeff (Polynomial.X:ArcRing)=0 by simp,map_zero,zero_mul] at z
  obtain ⟨B,t,w⟩ := Koszul.finite_syzygy f
    (fun i => MvPolynomial.map Polynomial.constantCoeff (x i)) (by simpa [mul_comm] using z)
  let A := fun i j => MvPolynomial.map (Polynomial.C : ℂ →+* ArcRing) (B i j)
  have q := skew_cancel (PrimeFiber.equations U) A
    (fun i j => by dsimp [A]; rw [t i j,map_neg])
  have l (i) : C Polynomial.X ∣ (x i - ∑ j,PrimeFiber.equations U j*A i j) := by
    apply polynomial_factor
    rw [map_sub,w i]
    have id' : (Polynomial.constantCoeff.comp (Polynomial.C : ℂ →+* ArcRing))=RingHom.id ℂ := by
      ext c; simp
    simp only [A,map_sum,map_mul,PrimeFiber.map_equations Polynomial.constantCoeff U,a,MvPolynomial.map_map,id',MvPolynomial.map_id,
      sub_self]
  choose y r using l
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Polynomial.X_ne_zero (R:=ℂ)))
  rw [← b,Finset.mul_sum]
  simp_rw [← mul_assoc,← r,sub_mul]
  rw [Finset.sum_sub_distrib,q,sub_zero]

end Pole

end SP03.Series.Gauge.Plane
end

