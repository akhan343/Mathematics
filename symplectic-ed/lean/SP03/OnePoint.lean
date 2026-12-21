module
public import SP03.Irreducible
public import Mathlib.Algebra.Field.Equiv

/-! One solution over a finite-dimensional algebra over ℚ(U) forces
divisibility. With the distance normalization, reconstruction alone
certifies the entire generic count. -/
@[expose] public section
noncomputable section
namespace SP03
open Module
variable {m : ℕ}

theorem generic_isField (m : ℕ) : IsField (GenericRing m) := by
  have : Fact (Irreducible (distanceEliminant m)) := ⟨eliminant_irreducible m⟩
  obtain ⟨e,_⟩ := value_presentation m
  exact MulEquiv.isField (Field.toIsField _) e.toRingEquiv.toMulEquiv

theorem degree_dvd_of_hom {B : Type} [CommRing B] [Algebra (DataField m) B]
    (f : GenericRing m →ₐ[DataField m] B) : edDegree m ∣ finrank (DataField m) B := by
  have : Fact (Irreducible (distanceEliminant m)) := ⟨eliminant_irreducible m⟩
  obtain ⟨e,_⟩ := value_presentation m
  let g := f.comp e.symm.toAlgHom
  let := g.toRingHom.toAlgebra
  have : IsScalarTower (DataField m) (AdjoinRoot (distanceEliminant m)) B :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have h := finrank_mul_finrank (DataField m) (AdjoinRoot (distanceEliminant m)) B
  rw [(AdjoinRoot.powerBasis (eliminant_ne m)).finrank,
    AdjoinRoot.powerBasis_dim,eliminant_degree] at h
  exact ⟨_, h.symm⟩

theorem degree_dvd_of_point {B : Type} [CommRing B] [Algebra (DataField m) B]
    (x : Entry m → B)
    (h : ∀ i, MvPolynomial.aeval x (symbolicEquations m i) = 0) :
    edDegree m ∣ finrank (DataField m) B := by
  let I := Ideal.span (Set.range (symbolicEquations m))
  have le : I ≤ RingHom.ker (MvPolynomial.aeval x (R:=DataField m)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact degree_dvd_of_hom (Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) (fun _ ht => le ht))

/-- Even a reducible modulus, with no constraint on the distance,
suffices for divisibility. -/
def ModularPoint (p : Polynomial (DataField m)) :=
  ∃ x : Entry m → Polynomial (DataField m), ∀ i, modEval p x (symbolicEquations m i) = 0

theorem degree_dvd_modulus {p : Polynomial (DataField m)} (h : ModularPoint p) :
    edDegree m ∣ p.natDegree := by
  by_cases ne : p = 0
  · simp [ne]
  obtain ⟨x,hx⟩ := h
  have r := degree_dvd_of_point (m:=m) (fun i => AdjoinRoot.mk p (x i)) hx
  rwa [(AdjoinRoot.powerBasis ne).finrank,AdjoinRoot.powerBasis_dim] at r

theorem modular_upper {p : Polynomial (DataField m)}
    (pos : 0 < p.natDegree) (h : ModularPoint p) : edDegree m ≤ p.natDegree :=
  Nat.le_of_dvd pos (degree_dvd_modulus h)

theorem reconstruction_exact {p : Polynomial (DataField m)}
    (pos : 0 < p.natDegree) (h : Reconstruction p) : GenericCount m p.natDegree := by
  apply generic_iff_degree.mpr
  refine le_antisymm (modular_upper pos ?_) (reconstruction_lower
    (Polynomial.ne_zero_of_natDegree_gt pos) h)
  obtain ⟨x,hx,_⟩ := h
  exact ⟨x,hx⟩

theorem single_certificate (m d : ℕ) (hd : 0 < d) :
    GenericCount m d ↔ ∃ p : Polynomial (DataField m), p.natDegree = d ∧ Reconstruction p := by
  constructor
  · intro g
    exact ⟨_,(eliminant_degree m).trans (generic_iff_degree.mp g),eliminant_reconstruction m⟩
  · rintro ⟨p,rfl,hp⟩
    exact reconstruction_exact hd hp

theorem rank_four_single :
    GenericCount 4 31392 ↔ ∃ p : Polynomial (DataField 4), p.natDegree = 31392 ∧ Reconstruction p :=
  single_certificate _ _ (by decide)

theorem disproof_of_modular_point {p : Polynomial (DataField m)}
    (h : ModularPoint p) (test : ¬ prediction m ∣ p.natDegree) :
    ¬ GenericCount m (prediction m) := by
  intro g
  exact test ((generic_iff_degree.mp g) ▸ degree_dvd_modulus h)

end SP03
end
