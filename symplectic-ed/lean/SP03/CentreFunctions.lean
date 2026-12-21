module
public import SP03.CentrePaths

/-! Evaluation over the symbolic data field and transport along curves
in the fixed-rank incidence. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix MvPolynomial
variable {m : ℕ} {U V Y Z : ComplexMat m}

abbrev Probe (m : ℕ) := MvPolynomial (Entry m) (DataField m)
def readAt (φ : DataField m →+* ℂ) (Z : ComplexMat m) : Probe m →+* ℂ :=
  eval₂Hom φ (flat Z)

@[simp] theorem read_const (φ : DataField m →+* ℂ) (Z : ComplexMat m) (c : DataField m) :
    readAt φ Z (C c)=φ c := eval₂Hom_C _ _ _
@[simp] theorem read_var (φ : DataField m →+* ℂ) (Z : ComplexMat m) (i : Entry m) :
    readAt φ Z (X i)=flat Z i := eval₂Hom_X' _ _ _

theorem read_conj (φ : DataField m →+* ℂ) (f : ℂ ≃+* ℂ) (Z : ComplexMat m)
    (p : Probe m) :
    readAt (f.toRingHom.comp φ) (f.mapMatrix Z) p=f (readAt φ Z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [read_const,read_const]; rfl
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,hp,read_var,map_mul,map_mul,read_var]; rfl

theorem read_algebraic [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    (c : central U Z) (p : Probe m) :
    IsAlgebraic (DataField m) (readAt (algebraMap _ ℂ) Z p) := by
  induction p using MvPolynomial.induction_on with
  | C b => rw [read_const]; exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,read_var]
    exact hp.mul (central_algebraic a c (fun i => ⟨_,g i⟩) i.1 i.2)

theorem read_curve {P Q : ℂ → ComplexMat m} (p : Probe m) (u : PolyMat P) (z : PolyMat Q) :
    RationalOn (fun t => flat (P t)) fun φ t => readAt φ (Q t) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp only [read_const]; exact RationalOn.coeff (fun i => u i.1 i.2) b
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,read_var]
    exact hp.mul (.of_poly (z i.1 i.2))

theorem read_polynomial {P Q : ℂ → ComplexMat m} (p : Probe m) (u : PolyMat P)
    (z : PolyMat Q) (w : Polynomial (DataField m)) :
    RationalOn (fun t => flat (P t)) fun φ t => (w.map φ).eval (readAt φ (Q t) p) := by
  induction w using Polynomial.induction_on with
  | C b => simp only [Polynomial.map_C,Polynomial.eval_C]; exact RationalOn.coeff (fun i => u i.1 i.2) b
  | add x y hx hy => simp only [Polynomial.map_add,Polynomial.eval_add]; exact hx.add hy
  | monomial n b ih =>
    simp only [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.eval_mul,
      Polynomial.map_X,Polynomial.eval_X] at *
    exact ih.mul (read_curve p u z)

theorem move_back (f : ℂ ≃+* ℂ) (e : ∀ i, f (flat U i)=flat V i)
    (s : central V Y) :
    ∃ Z, central U Z ∧ Z.rank=Y.rank ∧ f.mapMatrix Z=Y := by
  let Z := f.symm.mapMatrix Y
  have a : f.symm.mapMatrix V=U := Matrix.ext fun i j =>
    f.symm_apply_eq.mpr (e (i,j)).symm
  have b := change_centre V Y (RingHom.id ℂ) f.symm.toRingHom (by exact s)
  refine ⟨Z,?_,preserves_rank _ _,Matrix.ext fun _ _ => f.apply_symm_apply _⟩
  change central (f.symm.mapMatrix V) Z at b
  rwa [a] at b

theorem nonzero_minpoly (φ : DataField m →+* ℂ) (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, φ (dataVar m i)=flat U i) (c : central U Z) (p : Probe m)
    (e : readAt φ Z p ≠ 0) :
    ∃ w : Polynomial (DataField m), (w.map φ).eval 0 ≠ 0 ∧ (w.map φ).eval (readAt φ Z p)=0 := by
  let := φ.toAlgebra
  have k : IsIntegral (DataField m) (readAt φ Z p) := (read_algebraic a g c p).isIntegral
  refine ⟨minpoly (DataField m) (readAt φ Z p),?_,?_⟩
  · rw [Polynomial.eval_zero_map,← Polynomial.coeff_zero_eq_eval_zero]
    exact (map_ne_zero_iff φ φ.injective).mpr (minpoly.coeff_zero_ne_zero k e)
  · rw [Polynomial.eval_map]
    exact minpoly.aeval (DataField m) (readAt φ Z p)

end SP03.Series
end
