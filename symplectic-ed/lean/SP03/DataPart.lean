module
public import SP03.CentreModular
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Partial differentiation of the data coefficients. The quotient rule
is independent of the polynomial fraction chosen for the input. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m : ℕ} {U : ComplexMat m}

def quotientPart (i : Entry m) (a b : MvPolynomial (Entry m) ℚ) : DataField m :=
  let ι := algebraMap (MvPolynomial (Entry m) ℚ) (DataField m)
  (ι b)⁻¹ ^ 2 * (ι b * ι (MvPolynomial.pderiv i a) - ι a * ι (MvPolynomial.pderiv i b))

theorem partial_poly (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = flat U i)
    (D : Derivation ℚ ℂ ℂ) (i : Entry m) (h : md D U = single i.1 i.2 1)
    (a : MvPolynomial (Entry m) ℚ) :
    D (φ (algebraMap _ (DataField m) a)) =
      φ (algebraMap _ (DataField m) (MvPolynomial.pderiv i a)) := by
  have x (j : Entry m) : D (φ (dataVar m j)) =
      φ (algebraMap _ (DataField m) (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Entry m) ℚ))) := by
    rw [g,MvPolynomial.pderiv_X]
    change (md D U) j.1 j.2 = _
    rw [h, Matrix.single_apply]
    by_cases e : i=j
    · subst j; simp
    · simp [← Prod.ext_iff,e]
  induction a using MvPolynomial.induction_on with
  | C c => rw [data_eval φ g, MvPolynomial.aeval_C, D.map_algebraMap,MvPolynomial.pderiv_C,
      map_zero,map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a j ha =>
    rw [MvPolynomial.pderiv_mul]
    simp only [map_add,map_mul,Derivation.leibniz,smul_eq_mul,ha]
    unfold dataVar at x
    rw [x j]; ring

theorem partial_div (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = flat U i)
    (D : Derivation ℚ ℂ ℂ) (i : Entry m) (h : md D U = single i.1 i.2 1)
    (a b : MvPolynomial (Entry m) ℚ) :
    D (φ (algebraMap _ (DataField m) a / algebraMap _ (DataField m) b)) =
      φ (quotientPart i a b) := by
  simp only [quotientPart,map_div₀,Derivation.leibniz_div,smul_eq_mul,partial_poly φ g D i h,
    map_mul,map_inv₀,map_pow,map_sub]

theorem part_exists (i : Entry m) (x : DataField m) :
    ∃ y : DataField m, ∀ (V : ComplexMat m) (φ : DataField m →+* ℂ),
    (∀ j, φ (dataVar m j)=flat V j) → ∀ D : Derivation ℚ ℂ ℂ,
      md D V=single i.1 i.2 1 → D (φ x)=φ y := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Entry m) ℚ) x
  exact ⟨quotientPart i a b, fun _ φ g D h => partial_div φ g D i h a b⟩

def dataPart (i : Entry m) (x : DataField m) := (part_exists i x).choose

theorem dataPart_div (i : Entry m) (a b : MvPolynomial (Entry m) ℚ) :
    dataPart i (algebraMap _ (DataField m) a / algebraMap _ (DataField m) b) =
      quotientPart i a b := by
  obtain ⟨V,l,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data l
  obtain ⟨D,hD⟩ := independent_free l (flat (single i.1 i.2 1))
  have k : md D V=single i.1 i.2 1 := Matrix.ext fun u v => hD (u,v)
  apply φ.injective
  exact ((part_exists i _).choose_spec V φ g D k).symm.trans (partial_div φ g D i k a b)

def partT (i : Entry m) (p : Polynomial (DataField m)) : Polynomial (DataField m) :=
  p.sum fun n a => C (dataPart i a) * X^n

theorem chain_data (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i)=flat U i)
    (D : Derivation ℚ ℂ ℂ) (i : Entry m) (h : md D U = single i.1 i.2 1)
    (w : ℂ) (p : Polynomial (DataField m)) :
    D (p.eval₂ φ w) = (partT i p).eval₂ φ w + (derivative p).eval₂ φ w * D w := by
  rw [eval₂_eq_sum,partT,derivative_apply,eval₂_sum,eval₂_sum]
  simp only [sum_def, map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_natCast,map_mul,map_natCast,Derivation.leibniz,
    Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  rw [(part_exists i _).choose_spec U φ g D h]
  unfold dataPart
  ring

end SP03.Series
end
