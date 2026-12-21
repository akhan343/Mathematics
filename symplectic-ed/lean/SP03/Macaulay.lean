module
public import SP03.Projective
public import SP03.Mixed

/-! Transfer of nonzero minors from any residue ring. The relations
and the projective boundary still require characteristic-zero proofs. -/
@[expose] public section
noncomputable section
namespace SP03.Projective
open Matrix Module
variable {m b : ℕ} {ι σ : Type}

/-- No flatness or change-of-characteristic assumption on root sets.
Only nonvanishing is transferred, through an injective characteristic-zero map. -/
theorem lift_minor {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* ℂ) (inj : Function.Injective φ) (ψ : A →+* B)
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι A)
    (test : (M.map ψ).det ≠ 0) : (M.map φ).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det] at test ⊢
  exact (map_ne_zero_iff φ inj).mpr (fun t => test (by rw [t,map_zero]))

def integerEval (u : σ → ℂ) : MvPolynomial σ ℤ →+* ℂ :=
  (MvPolynomial.aeval (R:=ℚ) u).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ))

theorem integerEval_injective {u : σ → ℂ} (a : AlgebraicIndependent ℚ u) :
    Function.Injective (integerEval u) :=
  (show Function.Injective (MvPolynomial.aeval (R:=ℚ) u) from a).comp
    (MvPolynomial.map_injective _ (Int.cast_injective (α:=ℚ)))

/-- The affine part uses the original ambient coordinates, even when
the evaluation columns are written in a smaller independent set. -/
def joined {I : Type} (x : I → ComplexMat m) (y : Fin b → ComplexMat m) :
    Option (Entry m) → I ⊕ Fin b → ℂ
  | none => Sum.elim (fun _ => 1) (fun _ => 0)
  | some k => Sum.elim (fun i => flat (x i) k) (fun j => flat (y j) k)

theorem joined_separated {I : Type} {x : I → ComplexMat m} {y : Fin b → ComplexMat m}
    (ix : Function.Injective x) (sy : Separated fun k j => flat (y j) k) :
    Separated (joined x y) := by
  constructor
  · rintro (i|j)
    · exact ⟨none,one_ne_zero⟩
    · obtain ⟨k,h⟩ := sy.active j
      exact ⟨some k,h⟩
  rintro (i|i) (j|j) h
  · have ne : flat (x i) ≠ flat (x j) :=
      fun e => h (congrArg Sum.inl (ix (congrArg matrixOf e)))
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    exact ⟨some k,none,by simpa only [joined,Sum.elim_inl,mul_one,one_mul] using hk⟩
  · obtain ⟨k,hk⟩ := sy.active j
    exact ⟨none,some k,by simpa only [joined,Sum.elim_inl,Sum.elim_inr,one_mul,mul_zero] using hk⟩
  · obtain ⟨k,hk⟩ := sy.active i
    exact ⟨some k,none,by simpa only [joined,Sum.elim_inl,Sum.elim_inr,mul_one,zero_mul] using hk⟩
  · obtain ⟨r,t,ne⟩ := sy.distinct i j (fun e => h (congrArg Sum.inr e))
    exact ⟨some r,some t,ne⟩

/-- The two lists w and v are evaluation columns in successive degrees.
R and M are integral polynomial matrices after clearing denominators.
The field B is not required to have characteristic zero. -/
structure Test {B : Type} [CommRing B] (u : Coords m)
    (ψ : MvPolynomial (Entry m) ℤ →+* B)
    (x : Fin (edDegree m) → ComplexMat m) (b k r t : ℕ) where
  infinity : Fin b → ComplexMat m
  distinct : Separated fun a i => flat (infinity i) a
  h : Fin (edDegree m) ⊕ Fin b → ℂ
  w : Fin k → Fin (edDegree m) ⊕ Fin b → ℂ
  v : Fin t → Fin (edDegree m) ⊕ Fin b → ℂ
  R : Matrix (Fin r) (Fin k) (MvPolynomial (Entry m) ℤ)
  cols : Fin r → Fin k
  M : Matrix (Fin t) (Fin t) (MvPolynomial (Entry m) ℤ)
  low : ((R.submatrix id cols).map ψ).det ≠ 0
  high : (M.map ψ).det ≠ 0
  cover : ∀ i, ∃ j, w j i ≠ 0
  rel : ∀ i, ∑ j, integerEval u (R i j) • w j = 0
  reduce : ∀ i, ∃ g ∈ (evaluation w).range,
    ∑ j, integerEval u (M i j) • v j = h * g
  products : ∀ a j, ∃ l ∈ (evaluation w).range, ∃ q ∈ (evaluation v).range,
    joined x infinity a * w j = h * l + q

theorem degree_with_boundary {B : Type} [CommRing B] {u : Coords m}
    (a : AlgebraicIndependent ℚ u) {ψ : MvPolynomial (Entry m) ℤ →+* B}
    (e : {X // critical (matrixOf u) X} ≃ Fin (edDegree m))
    {k r t : ℕ} (cert : Test u ψ (fun i => (e.symm i).val) b k r t) :
    edDegree m + b + r ≤ k := by
  have sep := joined_separated (x:=fun i => (e.symm i).val)
    (Subtype.val_injective.comp e.symm.injective) cert.distinct
  have inj := integerEval_injective a
  have d := two_minors sep cert.h cert.w cert.v (cert.R.map (integerEval u)) cert.cols
    (cert.M.map (integerEval u)) (lift_minor _ inj ψ _ cert.low)
    (lift_minor _ inj ψ _ cert.high) cert.cover cert.rel cert.reduce cert.products
  simpa using d

/-- This statement does not assume a degree, rank, or numerical root count.
Its outstanding input includes the actual two matrix minor tests and the
eight directions at infinity over an algebraically independent datum. -/
theorem rank_two_of_test {u : Coords 2} (a : AlgebraicIndependent ℚ u)
    {ψ : MvPolynomial (Entry 2) ℤ →+* ZMod 1009}
    (e : {X // critical (matrixOf u) X} ≃ Fin (edDegree 2))
    (cert : Test u ψ (fun i => (e.symm i).val) 8 495 463 792) :
    GenericCount 2 24 := by
  have h := degree_with_boundary a e cert
  have l := rank_two_lower
  apply generic_iff_degree.mpr
  omega

end SP03.Projective
end
