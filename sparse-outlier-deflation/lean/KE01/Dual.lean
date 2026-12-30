import KE01.Base
import KE01.ConjugateGradient

/-! # A residual certificate for preconditioned dual conjugate gradients -/

noncomputable section
open Matrix MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
namespace KE01

variable {n : ℕ} {A P : Mat n} {C : ℝ}

/-- Solve the symmetric dual system and map the answer to primal coordinates. -/
def dualSolve (A P : Mat n) (b : Vec n) (t : ℕ) : Vec n :=
  P⁻¹ *ᵥ (Aᵀ *ᵥ (iterate (A * P⁻¹ * Aᵀ) b 0 t).x)

/-- The inverse preconditioner is used through a symmetric positive definite system. -/
theorem dual_posDef (hA : IsUnit A.det) (hP : P.PosDef) : (A * P⁻¹ * Aᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hP.inv.mul_mul_conjTranspose_same
      (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA))

/-- Transfer the original quadratic inequalities to the dual system without
taking a square root of the preconditioner. -/
theorem dual_energy (hP : P.PosDef)
    (hl : ∀ x, len2 (A *ᵥ x) ≤ 2 * (x ⬝ᵥ (P *ᵥ x)))
    (hu : ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ C * len2 (A *ᵥ x)) (y : Vec n) :
    let D := A * P⁻¹ * Aᵀ
    len2 (D *ᵥ y) ≤ 2 * (y ⬝ᵥ (D *ᵥ y)) ∧ y ⬝ᵥ (D *ᵥ y) ≤ C * len2 (D *ᵥ y) := by
  let u := P⁻¹ *ᵥ (Aᵀ *ᵥ y)
  have he : u ⬝ᵥ (P *ᵥ u) = y ⬝ᵥ (A *ᵥ u) := by
    have he' : P *ᵥ u = Aᵀ *ᵥ y := by
      unfold u
      rw [mulVec_mulVec, mul_nonsing_inv P (isUnit_iff_isUnit_det P |>.mp hP.isUnit),
        one_mulVec]
    rw [he', dotProduct_transpose_mulVec]
  have h := And.intro (hl u) (hu u)
  rw [he] at h
  simpa only [← mulVec_mulVec, u] using h

private theorem dual_spectrum {D : Mat n} (hD : D.PosDef) (hC : 0 < C)
    (h : ∀ y, len2 (D *ᵥ y) ≤ 2 * (y ⬝ᵥ (D *ᵥ y)) ∧
      y ⬝ᵥ (D *ᵥ y) ≤ C * len2 (D *ᵥ y)) (i : Fin n) :
    C⁻¹ ≤ hD.isHermitian.eigenvalues i ∧ hD.isHermitian.eigenvalues i ≤ 2 := by
  let v := (hD.isHermitian.eigenvectorBasis i).ofLp
  let l := hD.isHermitian.eigenvalues i
  have hp : 0 < l := hD.eigenvalues_pos i
  have hv : v ⬝ᵥ (D *ᵥ v) = l := by
    simpa [v, l] using (hD.isHermitian.eigenvalues_eq i).symm
  have hw : len2 (D *ᵥ v) = l * l := by
    unfold len2
    calc
      _ = (l • v) ⬝ᵥ (D *ᵥ v) :=
        congrArg (fun w => w ⬝ᵥ (D *ᵥ v)) (hD.isHermitian.mulVec_eigenvectorBasis i)
      _ = _ := by rw [smul_dotProduct, hv, smul_eq_mul]
  obtain ⟨h₁, h₂⟩ := h v
  rw [hw, hv] at h₁ h₂
  refine ⟨(inv_le_iff_one_le_mul₀ hC).mpr ?_, le_of_mul_le_mul_right h₁ hp⟩
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₂]

/-- Exact physical residual for a fixed number of dual CG steps under a quadratic
sandwich. The constants are independent of the largest singular value. -/
theorem dual_bound (hA : IsUnit A.det) (hP : P.PosDef) (hC : 0 < C)
    (hl : ∀ x, len2 (A *ᵥ x) ≤ 2 * (x ⬝ᵥ (P *ᵥ x)))
    (hu : ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ C * len2 (A *ᵥ x)) (b : Vec n) (t : ℕ) :
    len2 (A *ᵥ dualSolve A P b t - b) ≤
      8 * C * ((Real.sqrt (2 * C) - 1) / (Real.sqrt (2 * C) + 1)) ^ (2 * t) * len2 b := by
  let D := A * P⁻¹ * Aᵀ
  have hD : D.PosDef := dual_posDef hA hP
  have hs := dual_spectrum hD hC (dual_energy hP hl hu)
  let y := D⁻¹ *ᵥ b
  have hy : D *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hD.isUnit), one_mulVec]
  let e := (iterate D b 0 t).x - y
  let q := (Real.sqrt (2 * C) - 1) / (Real.sqrt (2 * C) + 1)
  have hc : energyNorm D e ≤ 2 * q ^ t * energyNorm D (-y) := by
    simpa only [div_inv_eq_mul, zero_sub, q] using
      energyNorm_iterate_sub_le hD (inv_pos.mpr hC)
        (fun i => (hs i).1) (fun i => (hs i).2) hy 0 t
  have square (z : Vec n) : energyNorm D z ^ 2 = z ⬝ᵥ (D *ᵥ z) :=
    Real.sq_sqrt (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg z)
  have hc' := pow_le_pow_left₀ (show 0 ≤ energyNorm D e from Real.sqrt_nonneg _) hc 2
  rw [square e, mul_pow, square (-y), mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hc'
  have he : A *ᵥ dualSolve A P b t - b = D *ᵥ e := by
    rw [show D *ᵥ e = D *ᵥ (iterate D b 0 t).x - D *ᵥ y from mulVec_sub .., hy]
    simp only [D, dualSolve, ← mulVec_mulVec]
  have hinit : y ⬝ᵥ (D *ᵥ y) ≤ C * len2 b := by
    calc
      _ ≤ C * len2 (D *ᵥ y) := (dual_energy hP hl hu y).2
      _ = _ := by rw [hy]
  rw [he]
  calc
    _ ≤ 2 * (e ⬝ᵥ (D *ᵥ e)) := (dual_energy hP hl hu e).1
    _ ≤ 2 * ((2 * q ^ t) ^ 2 * (y ⬝ᵥ (D *ᵥ y))) := by gcongr
    _ ≤ 2 * ((2 * q ^ t) ^ 2 * (C * len2 b)) := by gcongr
    _ = _ := by rw [Nat.mul_comm 2 t, pow_mul]; unfold q; ring

/-- A sufficient iteration count, used only for analysis. The algorithm can
test the squared residual without evaluating a logarithm or a square root. -/
theorem dual_bound_eps (hA : IsUnit A.det) (hP : P.PosDef) (hC : 0 < C)
    (hl : ∀ x, len2 (A *ᵥ x) ≤ 2 * (x ⬝ᵥ (P *ᵥ x)))
    (hu : ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ C * len2 (A *ᵥ x)) (b : Vec n) (t : ℕ)
    {ε : ℝ} (hc : 1 ≤ 2 * C) (hε : 0 < ε)
    (ht : (Real.sqrt (2 * C) + 1) / 4 * Real.log (8 * C / ε ^ 2) ≤ (t : ℝ)) :
    len2 (A *ᵥ dualSolve A P b t - b) ≤ ε ^ 2 * len2 b := by
  let s := Real.sqrt (2 * C)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hc
  have hs' : 0 < s + 1 := by linarith
  have hq : 0 ≤ (s - 1) / (s + 1) := div_nonneg (by linarith) hs'.le
  have hq' : (s - 1) / (s + 1) ≤ Real.exp (-2 / (s + 1)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hs', add_mul, div_mul_cancel₀ _ hs'.ne']
    linarith
  have hx : ((2*t : ℕ) : ℝ) * (-2 / (s + 1)) ≤ -Real.log (8 * C / ε ^ 2) := by
    rw [← mul_div_assoc, div_le_iff₀ hs']
    push_cast
    change (s + 1) / 4 * Real.log (8 * C / ε ^ 2) ≤ _ at ht
    linarith only [ht]
  apply le_trans (dual_bound hA hP hC hl hu b t)
  apply mul_le_mul_of_nonneg_right _ (len2_nonneg _)
  calc
    _ ≤ 8 * C * Real.exp (-2 / (s + 1)) ^ (2 * t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' _) (by positivity)
    _ ≤ 8 * C * Real.exp (-Real.log (8 * C / ε ^ 2)) := by
      rw [← Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

end KE01

