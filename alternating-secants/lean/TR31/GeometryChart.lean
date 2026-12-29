module

public import TR31.GeometryIntrinsic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The intrinsic affine tangent space at a nonzero decomposable tensor

Choose linear forms dual to a frame at the given point. Replacing one of
these forms by an ambient coordinate and evaluating their alternating product
gives the entries of a polynomial chart inverse up to a common scalar.
Cramer's rule proves the chart identity on every frame, including singular ones.
-/

@[expose] public section
noncomputable section

namespace TR31
open MvPolynomial Module exteriorPower

variable {p N : ℕ}

private abbrev DualFrame (p N : ℕ) := Fin p → Module.Dual ℂ (Fin N → ℂ)

private def dualMinor (ρ : DualFrame p N) : MvPolynomial (Rows p N) ℂ :=
  let f := (alternatingMapToDual ℂ _ p ρ).comp (plucker p N).symm.toLinearMap
  ∑ I, X I * C (f (fun J => if I = J then 1 else 0))

private def pairingMatrix (ρ : DualFrame p N) (x : Param p N 1 → ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => ρ j (frame x 0 i)

private theorem singleFrame (x : Param p N 1 → ℂ) :
    polynomialMap (pluckerSum p N 1) x = plucker p N (ιMulti ℂ p (frame x 0)) := by
  rw [polynomialMap_eq_plucker_sum, Fintype.sum_unique,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _]
  rfl

private theorem dualMinor_eval (ρ : DualFrame p N) (x : Param p N 1 → ℂ) :
    aeval (polynomialMap (pluckerSum p N 1) x) (dualMinor ρ) = (pairingMatrix ρ x).det := by
  let f := (alternatingMapToDual ℂ _ p ρ).comp (plucker p N).symm.toLinearMap
  have h : ∀ z : Rows p N → ℂ, aeval z (dualMinor ρ) = f z := by
    intro z
    rw [f.pi_apply_eq_sum_univ z]
    simp [dualMinor, f]
  rw [h, singleFrame]
  simp [f, pairingMatrix]

private def chart (ρ : DualFrame p N) (t : Param p N 1) : MvPolynomial (Rows p N) ℂ :=
  dualMinor (Function.update ρ t.2.2 (LinearMap.proj t.2.1))

private theorem chart_eval (ρ : DualFrame p N) (x : Param p N 1 → ℂ)
    (a : Fin N) (b : Fin p) :
    polynomialMap (chart ρ) (polynomialMap (pluckerSum p N 1) x) (0,a,b) =
      ((pairingMatrix ρ x).adjugate.mulVec (fun i => x (0,a,i))) b := by
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, polynomialMap, chart, dualMinor_eval]
  congr 1
  ext i j
  by_cases h : j = b <;> simp [pairingMatrix, h, frame]

private theorem chart_identity (ρ : DualFrame p N) (x : Param p N 1 → ℂ) :
    polynomialMap (pluckerSum p N 1) (polynomialMap (chart ρ) (polynomialMap (pluckerSum p N 1) x)) =
      aeval (polynomialMap (pluckerSum p N 1) x) (dualMinor ρ ^ (p-1)) •
        polynomialMap (pluckerSum p N 1) x := by
  funext I
  have hh : minorMatrix (polynomialMap (chart ρ) (polynomialMap (pluckerSum p N 1) x)) 0 I =
      minorMatrix x 0 I * (pairingMatrix ρ x).adjugate.transpose := by
    ext i j
    simp only [minorMatrix, Matrix.of_apply, chart_eval, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [Pi.smul_apply, smul_eq_mul, map_pow, dualMinor_eval, polynomialMap_pluckerSum,
    polynomialMap_pluckerSum, Fintype.sum_unique, Fintype.sum_unique,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _, hh, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, mul_comm]

private theorem chart_center (x : Param p N 1 → ℂ) (hx : LinearIndependent ℂ (frame x 0)) :
    ∃ ρ : DualFrame p N,
      polynomialMap (chart ρ) (polynomialMap (pluckerSum p N 1) x) = x ∧
      aeval (polynomialMap (pluckerSum p N 1) x) (dualMinor ρ ^ (p-1)) = 1 := by
  classical
  let b := Basis.sumExtend hx
  let ρ : DualFrame p N := fun j => b.coord (.inl j)
  have h : pairingMatrix ρ x = 1 := by
    ext i j
    change b.coord (.inl j) (frame x 0 i) = _
    rw [← Basis.sumExtend_apply_inl hx i]
    rw [Basis.coord_apply, Basis.repr_self]
    simp [Finsupp.single_apply, Matrix.one_apply]
  refine ⟨ρ, ?_, ?_⟩
  · funext ⟨t,a,d⟩
    rw [show t = 0 from Subsingleton.elim _ _, chart_eval, h, Matrix.adjugate_one,
      Matrix.one_mulVec]
  · rw [map_pow, dualMinor_eval, h, Matrix.det_one, one_pow]

private theorem jacobianAt_range_one (x : Param p N 1 → ℂ) :
    LinearMap.range (jacobianAt (pluckerSum p N 1) x).mulVecLin =
      (wedgeTangent ℂ (frame x 0)).map (plucker p N).toLinearMap := by
  rw [jacobianAt_pluckerSum, Matrix.range_mulVecLin, span_tangentMatrix_col, iSup_unique,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _]
  rfl

theorem zariskiTangent_singleFrame (hp : 0 < p) (x : Param p N 1 → ℂ)
    (hx : LinearIndependent ℂ (frame x 0)) :
    zariskiTangent (secant p N 1) (polynomialMap (pluckerSum p N 1) x) =
      (wedgeTangent ℂ (frame x 0)).map (plucker p N).toLinearMap := by
  obtain ⟨ρ,hG,hH⟩ := chart_center x hx
  rw [secant_eq_closure, ← jacobianAt_range_one]
  apply zariskiTangent_eq_of_retraction _ _ (chart ρ) _ hG hH (chart_identity ρ)
  rw [jacobianAt_range_one, singleFrame]
  refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
  let i : Fin p := ⟨0,hp⟩
  exact Submodule.subset_span ⟨(i,frame x 0 i), by simp⟩

/-- The Zariski tangent space to the affine cone at a nonzero wedge, in exterior coordinates. -/
theorem zariskiTangent_wedge (hp : 0 < p) (v : Fin p → Fin N → ℂ)
    (hv : ιMulti ℂ p v ≠ 0) :
    zariskiTangent (secant p N 1) (plucker p N (ιMulti ℂ p v)) =
      (wedgeTangent ℂ v).map (plucker p N).toLinearMap := by
  let x : Param p N 1 → ℂ := fun t => v t.2.2 t.2.1
  have hh := zariskiTangent_singleFrame hp x ((ιMulti_ne_zero_iff v).mp hv)
  rw [singleFrame] at hh
  exact hh

theorem zariskiTangent_wedge_finrank (hp : 0 < p) (v : Fin p → Fin N → ℂ)
    (hv : ιMulti ℂ p v ≠ 0) :
    finrank ℂ (zariskiTangent (secant p N 1) (plucker p N (ιMulti ℂ p v))) =
      p * (N - p) + 1 := by
  rw [zariskiTangent_wedge hp v hv, LinearEquiv.finrank_map_eq,
    wedgeTangent_finrank hp ((ιMulti_ne_zero_iff v).mp hv), finrank_pi, Fintype.card_fin]

end TR31

