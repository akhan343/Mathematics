module
public import SP03.HahnClosure

/-! Scaling independent complex data by the inverse parameter leaves
the entries independent over the rationals. -/
@[expose] public section
noncomputable section
namespace SP03.Series

open HahnSeries

theorem parameter_trans : Transcendental ℂ parameter := by
  intro h
  obtain ⟨z,e⟩ : ∃ z, algebraMap ℂ F z = parameter := by
    let p := minpoly ℂ parameter
    have deg : p.degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral)
    have m : p.leadingCoeff = 1 := minpoly.monic h.isIntegral
    have v : Polynomial.aeval parameter p = 0 := minpoly.aeval _ _
    rw [Polynomial.eq_X_add_C_of_degree_eq_one deg,m,Polynomial.C_1,one_mul,
      Polynomial.aeval_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at v
    exact ⟨-p.coeff 0,by rw [map_neg,v]⟩
  have c : (single (0:ℚ) z).coeff 1 = parameter.coeff 1 :=
    congrArg (fun x : F => x.coeff 1) e
  simp [parameter] at c

open MvPolynomial
variable {σ : Type}

theorem scale_poly (u : σ → ℂ) (p : MvPolynomial σ ℚ) :
    ∃ g : Polynomial ℂ, g.eval 1 = aeval u p ∧
      Polynomial.aeval parameter⁻¹ g = aeval (fun i => parameter⁻¹ * (HahnSeries.C (u i) : F)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C (algebraMap ℚ ℂ c),by simp,?_⟩
    rw [Polynomial.aeval_C,aeval_C]
    simp
  | add p q hp hq =>
    obtain ⟨g,g₁,g₂⟩ := hp
    obtain ⟨f,f₁,f₂⟩ := hq
    exact ⟨g+f,by simp [g₁,f₁],by rw [map_add,g₂,f₂,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨g,g₁,g₂⟩ := hp
    refine ⟨g*(Polynomial.X * Polynomial.C (u i)),by simp [g₁],?_⟩
    rw [map_mul,g₂,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,map_mul,aeval_X]
    rfl

theorem scaled_independent {u : σ → ℂ} (a : AlgebraicIndependent ℚ u) :
    AlgebraicIndependent ℚ (fun i => parameter⁻¹ * (HahnSeries.C (u i) : F)) := by
  apply algebraicIndependent_iff.mpr
  intro p z
  obtain ⟨g,e,h⟩ := scale_poly u p
  have zero : g = 0 := (transcendental_iff (R:=ℂ) (x:=parameter⁻¹)).mp
      (fun t => parameter_trans (IsAlgebraic.inv_iff.mp t)) g (h.trans z)
  apply algebraicIndependent_iff.mp a
  rw [← e,zero,Polynomial.eval_zero]

theorem model_independent {m : ℕ} {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (f : F ≃+* ℂ) : AlgebraicIndependent ℚ (flat ((rescaled U).map f)) := by
  let e : F →ₐ[ℚ] ℂ := { f.toRingHom with commutes' := by intro r; simp }
  exact (scaled_independent a).map (f:=e) f.injective.injOn

open Matrix
variable {m : ℕ}

theorem critical_embedding {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) (U X : Mat m K) :
    critical U X ↔ critical (f.mapMatrix U) (f.mapMatrix X) := by
  have j : f.mapMatrix (std m K) = std m L := by
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [std_blocks,Matrix.one_apply,apply_ite f]
  have tr (A : Mat m K) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl
  have inj : Function.Injective (f.mapMatrix (m:=Idx m)) := Matrix.map_injective f.injective
  rw [polynomial_system,polynomial_system,Sp,Sp,skew,skew,
    ← inj.eq_iff (a:=Xᵀ * std m K * X),← inj.eq_iff (a:=(residual U X)ᵀ)]
  simp only [residual,map_mul,map_neg,tr,map_sub,j]

theorem transport {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K ≃+* L) (U X : Mat m K) :
    critical U X ↔ critical (f.mapMatrix U) (f.mapMatrix X) :=
  critical_embedding f.toRingHom U X

theorem count {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty ({X // critical (rescaled U) X} ≃ Fin (edDegree m)) := by
  obtain ⟨f⟩ := complex_model
  obtain ⟨e⟩ := independent_count (model_independent a f)
  let g : {X // critical (rescaled U) X} ≃
      {X // critical (f.mapMatrix (rescaled U)) X} :=
    Equiv.subtypeEquiv f.mapMatrix.toEquiv (transport f _)
  exact ⟨g.trans e⟩

theorem complete {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty ({X // critical (rescaled U) X} ≃ Fin (edDegree m)) ∧
    ∀ X, critical (rescaled U) X →
      ∀ i j (q : ℚ), q < 0 → ((parameter • X) i j).coeff q = 0 :=
  ⟨count a,fun _ c => no_escape a c⟩

end SP03.Series
end
