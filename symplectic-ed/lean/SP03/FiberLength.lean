module
public import SP03.FiberUpper

/-! From finite geometric support to monic relations and a finite residual algebra. No multiplicity assumptions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


variable {D : ComplexMat m}

theorem monic_coordinate (h : Finite {Y // critical D Y}) (i : Entry m) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (X i) p ∈ ideal D := by
  classical
  let Z := {Y // critical D Y}
  let := Fintype.ofFinite Z
  let p : Polynomial ℂ := ∏ z : Z, (Polynomial.X-Polynomial.C (flat z.val i))
  have e : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have t : Polynomial.aeval (X i) p ∈ (ideal D).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),mem_vanishingIdeal_iff]
    intro x b
    have c : critical D (matrixOf x) := by
      apply (complex_equations _ _).mpr
      ext j k
      have a := mem_zeroLocus_iff.mp b (PrimeFiber.equations D (j,k))
        (Ideal.subset_span ⟨(j,k),rfl⟩)
      rw [aeval_eq_eval] at a
      exact (poly_eq (matrixOf x) D (j,k)).symm.trans a
    let z : Z := ⟨matrixOf x,c⟩
    rw [← Polynomial.aeval_algHom_apply,aeval_X]
    unfold p
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ z)
    rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    exact sub_self _
  obtain ⟨n,w⟩ := t
  exact ⟨p^n,e.pow n,by rw [map_pow]; exact w⟩

theorem finite_length (h : Finite {Y // critical D Y}) :
    Module.Finite ℂ (AlgebraAt D) := by
  let φ := Ideal.Quotient.mkₐ ℂ (ideal D)
  let y : Entry m → AlgebraAt D := fun i => φ (X i)
  let A := Algebra.adjoin ℂ (Set.range y)
  have g : Module.Finite ℂ A := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range y)
    rintro _ ⟨i,rfl⟩
    obtain ⟨p,u,t⟩ := monic_coordinate h i
    refine ⟨p,u,?_⟩
    change Polynomial.aeval (φ (X i)) p=0
    rw [Polynomial.aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr t
  have e : MvPolynomial.aeval y=φ := by ext i; exact aeval_X y i
  apply Module.Finite.of_surjective A.val.toLinearMap
  intro z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (ideal D) z
  have v : φ q ∈ A := by
    rw [show A = Algebra.adjoin ℂ (Set.range y) from rfl,← MvPolynomial.aeval_range,e]
    exact ⟨_,rfl⟩
  exact ⟨⟨_,v⟩,rfl⟩

theorem diagonal_length_upper {d : Idx 3 → ℂ} (a : AlgebraicIndependent ℚ d) :
    edDegree 3 ≤ Module.finrank ℂ (AlgebraAt (diagonal d)) := by
  let := finite_length (finite_ed_three a)
  exact generic_upper_length (D:=diagonal d) (fun h v => ed_no_escape_three a h v)

end Pole

end SP03.Series.Gauge.Plane
end

