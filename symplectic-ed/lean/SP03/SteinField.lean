module
public import SP03.SteinGeneration

/-! Primality and degree of the generic Stein system. No irreducibility oracle is used. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open MvPolynomial
theorem symbolic_embedding {b c d : Sq m} (a : Independent b c d)
    (w : Slot m → ℂ) (z : polys (rows b c d) w=0) :
    ∃ f : RingOf m →+* ℂ, Function.Injective f ∧ f ∘ components m=w ∧
      ∀ i, f (coeff m (variableAt m i))=entries b c d i := by
  obtain ⟨φ,h⟩ := embed a
  let e := (MvPolynomial.eval w).comp (MvPolynomial.map φ)
  have k : ideal m ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.eval w (MvPolynomial.map φ (symbolic m i))=0
    rw [congrFun (specialized h) i]
    exact congrFun z i
  let f := Ideal.Quotient.lift (ideal m) e (fun _ t => k t)
  have v (i : Triple m) : f (coeff m (variableAt m i))=entries b c d i := by
    change e (C (variableAt m i))=_
    rw [show e=_ from rfl,RingHom.comp_apply,map_C,eval_C,h]
  have u : f ∘ components m=w := by
    funext i
    change e (X i)=_
    rw [show e=_ from rfl,RingHom.comp_apply,map_X,eval_X]
  have t : f ∘ generators m=entries b c (read w) := by
    funext i
    rcases i with i|i|i
    · exact v (.inl i)
    · exact v (.inr (.inl i))
    · exact congrFun u (some i)
  refine ⟨f,fractions_inj f ?_ generation,u,v⟩
  rw [t]
  have p := (vanishing.mp z).1
  exact graph_independent a p.1 p.2

theorem field (m : ℕ) : IsField (RingOf m) := by
  obtain ⟨b,c,d,a⟩ := independent_blocks m
  obtain ⟨e⟩ := zeros_count a
  let w := e.symm ⟨0,(degree_bounds m).1⟩
  obtain ⟨f,i,_⟩ := symbolic_embedding a w.val w.property
  have := finite_symbolic m
  have : IsArtinianRing (RingOf m) := IsArtinianRing.of_finite (Base m) _
  have : IsDomain (RingOf m) := Function.Injective.isDomain f i
  exact IsArtinianRing.isField_of_isDomain _

open Module
theorem degree_dvd {B : Type} [CommRing B] [Algebra (Base m) B]
    (f : RingOf m →ₐ[Base m] B) : edDegree m ∣ finrank (Base m) B := by
  let := (field m).toField
  let := f.toRingHom.toAlgebra
  have : IsScalarTower (Base m) (RingOf m) B :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have e := finrank_mul_finrank (Base m) (RingOf m) B
  rw [symbolic_dimension] at e
  exact ⟨_,e.symm⟩
end SP03.Stein
