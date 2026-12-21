module
public import SP03.PlaneSequence

/-! A marked entry outside the image of the constant field is independent of a family of independent constants. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


open Polynomial Filter
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {σ : Type} {d : σ → ℂ} {x : ℂ}

theorem extra [Algebra K ℂ] (k : ∀ i, d i ∈ Set.range (algebraMap K ℂ))
    (n : x ∉ Set.range (algebraMap K ℂ)) :
    Transcendental (Algebra.adjoin ℚ (Set.range d)) x := by
  intro w
  let R := Algebra.adjoin ℚ (Set.range d)
  have fixed (x : ℂ) (h : x ∈ R) : x ∈ Set.range (algebraMap K ℂ) := by
    induction h using Algebra.adjoin_induction with
    | mem _ w => obtain ⟨l,rfl⟩ := w; exact k l
    | algebraMap r => exact ⟨algebraMap ℚ K r,(IsScalarTower.algebraMap_apply ℚ K ℂ r).symm⟩
    | add _ _ _ _ e g =>
      obtain ⟨s,rfl⟩ := e
      obtain ⟨t,rfl⟩ := g
      exact ⟨s+t,map_add _ _ _⟩
    | mul _ _ _ _ e g =>
      obtain ⟨s,rfl⟩ := e
      obtain ⟨t,rfl⟩ := g
      exact ⟨s*t,map_mul _ _ _⟩
  obtain ⟨p,hp,e⟩ := w
  let f := algebraMap R ℂ
  have h : p.map f ∈ lifts (algebraMap K ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact fixed _ (p.coeff n).property
  obtain ⟨q,hq⟩ := (lifts_iff_set_range _).mp h
  have nz : p.map f ≠ 0 := by
    have i : Function.Injective f := fun _ _ e => Subtype.ext e
    exact fun w => hp (Polynomial.map_injective f i (by rw [Polynomial.map_zero]; exact w))
  have alg : IsAlgebraic K x := by
    refine ⟨q,fun z => nz (by rw [← hq,z,Polynomial.map_zero]),?_⟩
    rw [Polynomial.aeval_def,← Polynomial.eval_map,hq,Polynomial.eval_map]
    exact e
  apply n
  let b := minpoly K x
  have deg : b.degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible alg.isIntegral)
  have l : b.leadingCoeff = 1 := minpoly.monic alg.isIntegral
  have v : Polynomial.aeval x b = 0 := minpoly.aeval _ _
  rw [Polynomial.eq_X_add_C_of_degree_eq_one deg,l,Polynomial.C_1,one_mul,
    Polynomial.aeval_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at v
  exact ⟨-b.coeff 0,by rw [map_neg,v]⟩


theorem marked (a : AlgebraicIndependent ℚ d) (φ : ℂ →+* ℂ)
    (n : x ∉ Set.range φ) :
    AlgebraicIndependent ℚ (fun i : Option σ => i.elim x (φ ∘ d)) := by
  let g : ℂ →ₐ[ℚ] ℂ := { φ with commutes' := by intro r; simp }
  have b : AlgebraicIndependent ℚ (φ ∘ d) := a.map (f:=g) φ.injective.injOn
  apply (b.option_iff_transcendental x).mpr
  exact @extra ℂ _ _ _ σ (φ ∘ d) x φ.toAlgebra (fun i => ⟨d i,rfl⟩) n

theorem sequence_independent (a : AlgebraicIndependent ℚ d)
    (ψ : (ℕ → ℂ) →+* ℂ) (b : ∀ y, (∀ᶠ n in atTop, y n≠0) → ψ y≠0)
    {y : ℕ → ℂ} (h : Function.Injective y) :
    AlgebraicIndependent ℚ (fun i : Option σ => i.elim (ψ y)
      ((ψ.comp (Pi.constRingHom ℕ ℂ)) ∘ d)) := by
  apply marked a
  rintro ⟨c,t⟩
  apply b (y-Pi.constRingHom ℕ ℂ c) _ (by rw [map_sub,← t]; exact sub_self _)
  by_cases u : ∃ i,y i=c
  · obtain ⟨i,rfl⟩ := u
    filter_upwards [eventually_gt_atTop i] with j k
    exact sub_ne_zero.mpr (h.ne k.ne')
  exact Eventually.of_forall fun j => sub_ne_zero.mpr (fun t => u ⟨j,t⟩)

end Pole

end SP03.Series.Gauge.Plane
end

