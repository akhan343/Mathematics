module
public import SP03.RayLine

/-! Factorization of the generic distance polynomial over a scalar line and regularity at every finite point. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {s : F} {φ : DataField m →+* F}

theorem line_split (a : AlgebraicIndependent ℚ (flat D)) (t : Transcendental ℂ s)
    (k : Takes D s φ) :
    ∃ v : Fin (edDegree m) ≃ {Z // critical (s • datum D) Z},
      ((distanceEliminant m).map φ)=valueProduct (fun i => value (s • datum D) (v i).val) := by
  obtain ⟨f⟩ := complex_model
  let V := s • datum D
  let e : F →ₐ[ℚ] ℂ := { f.toRingHom with commutes' := by intro r; simp }
  have b : AlgebraicIndependent ℚ (flat (f.mapMatrix V)) :=
    (independent_line a t).map (f:=e) f.injective.injOn
  obtain ⟨g⟩ := independent_count b
  let p : {Z // critical V Z} ≃ {Z // critical (f.mapMatrix V) Z} :=
    Equiv.subtypeEquiv f.mapMatrix.toEquiv (Series.transport f _)
  let v : Fin (edDegree m) ≃ {Z // critical V Z} := (p.trans g).symm
  have y : ∀ i, (f.toRingHom.comp φ) (dataVar m i)=flat (f.mapMatrix V) i :=
    fun i => congrArg f (k i)
  refine ⟨v,?_⟩
  let := function_field_finite m
  apply split_values ((minpoly.monic (IsIntegral.of_finite _ (valueClass m))).map _)
  · intro i j h
    have z := congrArg f.toRingHom h
    rw [value_change,value_change] at z
    exact v.injective (Subtype.ext (Matrix.map_injective f.injective
      (value_injective (independent_free b) ((transport f _ _).mp (v i).property)
        ((transport f _ _).mp (v j).property) z)))
  · rw [natDegree_map,Fintype.card_fin]; exact eliminant_degree m
  intro i
  have z := value_root _ y ((transport f _ _).mp (v i).property) (eliminant_identity m)
  have w : f.toRingHom (value V (v i).val) = value (f.mapMatrix V) (f.mapMatrix (v i).val) :=
    value_change f.toRingHom V (v i).val
  rw [Polynomial.IsRoot.def,← Polynomial.map_map,← w,eval_map_apply] at z
  exact (map_eq_zero_iff _ f.injective).mp z

theorem shrinking_data (D : ComplexMat m) : parameter • datum D=mono 1 D := by
  ext i j : 1
  change HahnSeries.single (1:ℚ) (1:ℂ) * HahnSeries.single 0 (D i j)=_
  rw [HahnSeries.single_mul_single,add_zero,one_mul]
  rfl

theorem finite_price (a : AlgebraicIndependent ℚ (flat D)) (c : ℂ) {Z : Mat m F}
    (h : critical ((parameter+HahnSeries.C c) • datum D) Z) :
    value ((parameter+HahnSeries.C c) • datum D) Z∈integral := by
  by_cases z : c=0
  · rw [z,map_zero,add_zero,shrinking_data] at h ⊢
    have u := order_floor h (mono_low 1 _) (by rwa [part_mono])
    rw [abs_one] at u
    exact integral_value h (mono_low 1 _) zero_le_one u
  have b : over (c • D) ((parameter+HahnSeries.C c) • datum D) := by
    have e : (HahnSeries.C c:F) • datum D=datum (c • D) := by
      ext i j : 1
      exact (map_mul (HahnSeries.C : ℂ →+* F) c (D i j)).symm
    have y : (parameter+HahnSeries.C c) • datum D=parameter • datum D+(HahnSeries.C c:F) • datum D := by
      ext i j : 1
      exact add_mul _ _ _
    rw [y,shrinking_data,e]
    refine ⟨((mono_low 1 _).mono zero_le_one).add (datum_low _),?_⟩
    rw [part_add,low_iff.mp (mono_low 1 D) 0 zero_lt_one,zero_add,part_data]
  have l := integral_ray a z h b
  exact low_pair (l.sub b.1) (l.sub b.1) (by simp)


theorem regular_coefficient (a : AlgebraicIndependent ℚ (flat D)) (i : ℕ) :
    Regular D ((distanceEliminant m).coeff i) := by
  intro c φ k
  obtain ⟨v,h⟩ := line_split a (translated_trans c) k
  let w (j : Fin (edDegree m)) : integral :=
    ⟨value ((parameter+HahnSeries.C c) • datum D) (v j).val,finite_price a c (v j).property⟩
  let P := ∏ j, (X-C (w j))
  have e : P.map integral.subtype=(distanceEliminant m).map φ := by
    unfold P
    rw [h,valueProduct,Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.map_sub,map_X,map_C]
    rfl
  rw [← Polynomial.coeff_map,← e,Polynomial.coeff_map]
  exact (P.coeff i).property

theorem polynomial_coefficient (a : AlgebraicIndependent ℚ (flat D)) (i : ℕ) :
    ∃! P : Polynomial ℂ, Represents D ((distanceEliminant m).coeff i) P := by
  obtain ⟨P,b⟩ := regular_polynomial a (regular_coefficient a i)
  exact ⟨P,b,fun _ w => unique_polynomial a w b⟩

theorem minus_critical {U Z : Mat m F} (c : critical U Z) : critical (-U) (-Z) := by
  constructor
  · unfold Sp
    rw [transpose_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    exact c.1
  intro H h
  have y : -U - -Z = -(U-Z) := by abel
  rw [y,pairing,transpose_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  exact c.2 H h

theorem line_even (a : AlgebraicIndependent ℚ (flat D)) (t : Transcendental ℂ s)
    (k : Takes D s φ) {ψ : DataField m →+* F} (e : Takes D (-s) ψ) :
    (distanceEliminant m).map φ=(distanceEliminant m).map ψ := by
  obtain ⟨v,h⟩ := line_split a t k
  obtain ⟨w,j⟩ := line_split a (fun n => t (by simpa using n.neg)) e
  have ns : (-s) • datum D = -(s • datum D) := by ext i j : 1; exact _root_.neg_mul s (datum D i j)
  let g : {Z // critical (s • datum D) Z} ≃ {Z // critical ((-s) • datum D) Z} :=
    { toFun x := ⟨-x.val,by rw [ns]; exact minus_critical x.property⟩
      invFun x := ⟨-x.val,by simpa only [neg_neg,ns] using minus_critical x.property⟩
      left_inv x := Subtype.ext (neg_neg x.val)
      right_inv x := Subtype.ext (neg_neg x.val) }
  rw [h,j,valueProduct,valueProduct]
  apply Fintype.prod_equiv ((v.trans g).trans w.symm)
  intro i
  dsimp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply,show (g (v i)).val= -(v i).val from rfl,ns]
  change _ = X-C (value (-(s • datum D)) (-(v i).val))
  rw [value,value,show -(v i).val - -(s • datum D) = -((v i).val - s • datum D) by abel,
    pairing,pairing,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

end SP03.Series.Ray
end
