module
public import SP03.FiberIndependence
public import SP03.PrimeSymbolic

/-! A finite ED specialization has length at most the generic degree. Equality follows from integrality along generic deformations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


open Module
attribute [local instance 2000] HahnSeries.instAlgebra
variable {D : ComplexMat m}

theorem free_length (a : AlgebraicIndependent ℚ (flat D)) :
    finrank ℂ (AlgebraAt D)=edDegree m := by
  obtain ⟨φ,r⟩ := embed_data a
  have h : φ.mapMatrix (dataOver m)=D := Matrix.ext fun i j =>
    (congrArg φ (PrimeFiber.data_entry i j)).trans (r (i,j))
  rw [← h,← base_dimension]
  unfold AlgebraAt PrimeFiber.ideal
  rw [PrimeFiber.agree]
  exact function_field_degree m

abbrev ArcField := FractionRing ArcRing
def arcData (P : Curve m) : Mat m ArcRing := of fun i j => P (i,j)

theorem line_length {P : Curve m} (a : AlgebraicIndependent ℚ (spec P 1)) :
    finrank ArcField (AlgebraAt ((algebraMap ArcRing ArcField).mapMatrix (arcData P))) =
      edDegree m := by
  obtain ⟨f⟩ := complex_model
  let φ : ArcRing →+* ℂ := f.toRingHom.comp (Polynomial.aeval parameter).toRingHom
  have inj : Function.Injective φ :=
    f.injective.comp (transcendental_iff_injective.mp parameter_trans)
  let g : ArcField →+* ℂ := IsFractionRing.lift inj
  have u : g.mapMatrix ((algebraMap ArcRing ArcField).mapMatrix (arcData P))=image f P :=
    Matrix.ext fun i j => IsFractionRing.lift_algebraMap inj (P (i,j))
  rw [base_dimension g,u]
  exact free_length (independent_image f a)

theorem length_le_degree (f : Finite {Y // critical D Y}) :
    finrank ℂ (AlgebraAt D) ≤ edDegree m := by
  let := finite_length f
  obtain ⟨P,u,g⟩ := line_exists D
  have a : Polynomial.constantCoeff.mapMatrix (arcData P)=D := by
    refine Eq.trans ?_ u
    ext i j : 1
    exact Polynomial.coeff_zero_eq_eval_zero (P (i,j))
  let B := finBasis ℂ (AlgebraAt D)
  choose q t using fun i => Ideal.Quotient.mkₐ_surjective ℂ (ideal D) (B i)
  let p := fun i => MvPolynomial.map (Polynomial.C : ℂ →+* ArcRing) (q i)
  have id' : (Polynomial.constantCoeff.comp (Polynomial.C : ℂ →+* ArcRing))=RingHom.id ℂ := by
    ext c; simp
  have v : (fun i => cl D (MvPolynomial.map Polynomial.constantCoeff (p i)))=B := by
    funext i
    simp only [p,MvPolynomial.map_map,id',MvPolynomial.map_id]
    exact t i
  have h := independent_generic (K:=ArcField) (p:=p) a f (by rw [v]; exact B.linearIndependent)
  have l := line_length g
  let := Module.finite_of_finrank_pos (l.symm ▸ (show 0<edDegree m from (degree_bounds m).1) :
    0 < finrank ArcField (AlgebraAt ((algebraMap ArcRing ArcField).mapMatrix (arcData P))))
  have r := h.fintype_card_le_finrank
  rwa [Fintype.card_fin,l] at r

theorem finite_specialization (f : Finite {Y // critical D Y}) (b : EdIntegral D) :
    finrank ℂ (AlgebraAt D)=edDegree m := by
  let := finite_length f
  exact le_antisymm (length_le_degree f) (generic_upper_length b)

theorem diagonal_length_three {d : Idx 3 → ℂ} (a : AlgebraicIndependent ℚ d) :
    finrank ℂ (AlgebraAt (diagonal d))=edDegree 3 :=
  finite_specialization (finite_ed_three a) (fun h v => ed_no_escape_three a h v)

end Pole

end SP03.Series.Gauge.Plane
end

