module
public import SP03.PrimeTest
public import SP03.OnePoint
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! An integral model over the data variables. All ideal membership tests
are made before specialization. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev Base (m : ℕ) := MvPolynomial (Entry m) ℤ
abbrev RationalBase (m : ℕ) := MvPolynomial (Entry m) ℚ
def includeBase (m : ℕ) : Base m →+* DataField m :=
  (algebraMap (RationalBase m) (DataField m)).comp (MvPolynomial.map (algebraMap ℤ ℚ))

theorem base_fract (m : ℕ) :
    letI := (includeBase m).toAlgebra
    IsFractionRing (Base m) (DataField m) := by
  let := (includeBase m).toAlgebra
  have inj : Function.Injective (algebraMap (Base m) (DataField m)) :=
    (IsFractionRing.injective (RationalBase m) (DataField m)).comp
      (MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ))
  have := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (RationalBase m) x
  let M := (nonZeroDivisors ℤ).map (C (σ:=Entry m))
  have l : IsLocalization M (RationalBase m) := MvPolynomial.isLocalization _ _
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun i : Bool => if i then a else b)
  obtain ⟨u,hu⟩ := h true
  obtain ⟨v,hv⟩ := h false
  let f := algebraMap (RationalBase m) (DataField m)
  let g := algebraMap (Base m) (RationalBase m)
  have n : f (g d) ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr (IsLocalization.map_units
    (RationalBase m) d).ne_zero
  refine ⟨u,v,?_⟩
  change f a / f b = f (g u) / f (g v)
  change g u = _ at hu
  change g v = _ at hv
  simp only [hu,hv,Bool.false_eq_true,↓reduceIte,Algebra.smul_def,map_mul]
  exact (mul_div_mul_left _ _ n).symm

variable {R : Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]

theorem clear_ideal {U : Mat m R} {q : Pol m R}
    (h : MvPolynomial.map (algebraMap R K) q ∈ ideal ((algebraMap R K).mapMatrix U)) :
    ∃ d : R, d ≠ 0 ∧ C d * q ∈ ideal U := by
  let T := (nonZeroDivisors R).map (C (σ:=Entry m))
  have : IsLocalization T (Pol m K) := MvPolynomial.isLocalization _ _
  rw [← map_ideal, ← MvPolynomial.algebraMap_def] at h
  obtain ⟨_,⟨d,t,rfl⟩,b⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff T (Pol m K) (ideal U) q).mp h
  exact ⟨d,nonZeroDivisors.ne_zero t,b⟩

theorem clear_coeff (q : Pol m K) :
    ∃ d : R, d ≠ 0 ∧ ∃ b : Pol m R, MvPolynomial.map (algebraMap R K) b =
      C (algebraMap R K d) * q := by
  let T := (nonZeroDivisors R).map (C (σ:=Entry m))
  have : IsLocalization T (Pol m K) := MvPolynomial.isLocalization _ _
  obtain ⟨⟨b,⟨x,g⟩⟩,w⟩ := IsLocalization.surj T q
  obtain ⟨d,s,rfl⟩ := g
  refine ⟨d,nonZeroDivisors.ne_zero s,b,?_⟩
  change q * (algebraMap _ (Pol m K) (C d)) = _ at w
  rw [MvPolynomial.algebraMap_def,map_C] at w
  exact w.symm.trans (mul_comm _ _)

end SP03.PrimeFiber
