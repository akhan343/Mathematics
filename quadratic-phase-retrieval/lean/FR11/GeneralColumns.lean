module

public import FR11.Frame
public import FR11.GeneralTangent

/-!
# Eight independent columns over the punctured three-dimensional complex space

Nine measurement half-differentials plus the phase row give an injective
map on the realification of four complex coordinates.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate ContDiff Matrix.Norms.Elementwise

namespace FR11.Cart

abbrev Tang := Matrix Ix Col ℝ
abbrev Normals := Matrix Ix (Fin 2) ℝ
abbrev Samples := Family ℂ 4 9

def pad : Z →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun z := ![z 0, z 1, z 2, 0]
  map_add' z w := by funext i; fin_cases i <;> simp
  map_smul' c z := by funext i; fin_cases i <;> simp

theorem pad_ne {z : Z} (hz : z ≠ 0) : pad z ≠ 0 := by
  intro he
  apply hz
  funext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1
  · exact congrFun he 2

def unpack : (Col → ℝ) →ₗ[ℝ] (Fin 4 → ℂ) where
  toFun v i := (v (i,0) : ℂ) + (v (i,1) : ℂ) * I
  map_add' v w := by funext i; simp; ring
  map_smul' c v := by funext i; simp [Complex.real_smul]; ring

theorem unpack_injective : Function.Injective unpack := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext ⟨i,j⟩
  have hi := congrFun hv i
  fin_cases j
  · simpa [unpack] using congrArg Complex.re hi
  · simpa [unpack] using congrArg Complex.im hi

def rowOrder : Ix ≃ Fin 9 ⊕ Unit := Fintype.equivOfCardEq (by simp [Ix, Col])

def pairing (A : Samples) (x y : Fin 4 → ℂ) (i : Ix) : ℝ :=
  Sum.elim (fun j => (star x ⬝ᵥ (A j *ᵥ y)).re)
    (fun _ => (star x ⬝ᵥ y).im) (rowOrder i)

theorem pairing_zero {A : Samples} (hA : ∀ j, (A j).IsHermitian)
    (hr : Retrieves A) {x y : Fin 4 → ℂ} (hx : x ≠ 0) (h : pairing A x y = 0) :
    y = 0 := by
  apply tangent_injective hA hr hx
  · intro j
    simpa [pairing] using congrFun h (rowOrder.symm (Sum.inl j))
  · simpa [pairing] using congrFun h (rowOrder.symm (Sum.inr ()))

def tangentMap (A : Samples) : Z →ₗ[ℝ] (Col → ℝ) →ₗ[ℝ] (Ix → ℝ) :=
  LinearMap.mk₂ ℝ (fun z v => pairing A (pad z) (unpack v))
    (by
      intro z w v
      funext i
      simp only [pairing, map_add, star_add, add_dotProduct, add_re, add_im, Pi.add_apply]
      cases rowOrder i <;> rfl)
    (by
      intro c z v
      funext i
      have hp : pad (c • z) = c • pad z := (pad.restrictScalars ℝ).map_smul c z
      simp only [pairing, hp, star_smul, star_trivial, smul_dotProduct, Pi.smul_apply]
      cases rowOrder i <;> simp [Complex.real_smul])
    (by
      intro z v w
      funext i
      simp only [pairing, map_add, mulVec_add, dotProduct_add, add_re, add_im, Pi.add_apply]
      cases rowOrder i <;> rfl)
    (by
      intro c z v
      funext i
      simp only [pairing, map_smul, mulVec_smul, dotProduct_smul, Pi.smul_apply]
      cases rowOrder i <;> simp [Complex.real_smul])

def columns (A : Samples) : Z →ₗ[ℝ] Tang :=
  LinearMap.toMatrix'.toLinearMap.comp (tangentMap A)

theorem columns_apply (A : Samples) (z : Z) (v : Col → ℝ) :
    columns A z *ᵥ v = pairing A (pad z) (unpack v) :=
  LinearMap.toMatrix'_mulVec (tangentMap A z) v

theorem columns_smooth (A : Samples) : ContDiff ℝ ∞ (columns A) :=
  (LinearMap.toContinuousLinearMap (columns A)).contDiff

theorem columns_injective {A : Samples} (hA : ∀ j, (A j).IsHermitian)
    (hr : Retrieves A) (z : Z) (hz : z ≠ 0) :
    Function.Injective (columns A z).mulVec := by
  change Function.Injective (columns A z).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [mulVecLin_apply, columns_apply] at hv
  exact unpack_injective ((pairing_zero hA hr (pad_ne hz) hv).trans (map_zero unpack).symm)

/-- The generator on a real pair, with the sign dictated by the
conjugate-linear first argument in the pairing. -/
def turn : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

def spin : Matrix Col Col ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then (2 * Real.pi) * turn i.2 j.2 else 0

def angular : ℂ := (2 * Real.pi : ℝ) * I

theorem unpack_spin (v : Col → ℝ) :
    unpack (spin *ᵥ v) = (-angular) • unpack v := by
  funext i
  have hv (k : Fin 2) :
      (spin *ᵥ v) (i,k) = ∑ l : Fin 2, (2*Real.pi) * turn k l * v (i,l) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, spin, of_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  simp only [unpack, LinearMap.coe_mk, AddHom.coe_mk, hv, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, angular]
  apply Complex.ext <;> simp [turn]

theorem pairing_scale (A : Samples) (x y : Fin 4 → ℂ) (c : ℂ) :
    pairing A (c • x) y = pairing A x (conj c • y) := by
  funext i
  simp only [pairing, star_smul, Complex.star_def, smul_dotProduct, mulVec_smul,
    dotProduct_smul]

theorem columns_spin (A : Samples) (z : Z) :
    columns A (angular • z) = columns A z * spin := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec, columns_apply, columns_apply, map_smul, pairing_scale, unpack_spin]
  have hc : conj angular = -angular := by
    rw [angular, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hc]

def tangentTurn : Mat := fromBlocks spin 0 0 0

def normalTurn : Mat := fromBlocks 0 0 0 turn

theorem spin_trace : trace (spin * spin) < 0 := by
  have he (i : Fin 4) (k : Fin 2) :
      (spin * spin) (i,k) (i,k) = -(2 * Real.pi)^2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · fin_cases k <;> simp [spin, turn, Fin.sum_univ_two] <;> ring
    · intro j _ hj
      simp [spin, hj]
  simp only [trace, diag_apply, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num
  nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]

theorem tangentTurn_trace : trace (tangentTurn * tangentTurn) < 0 := by
  simpa [tangentTurn, fromBlocks_multiply, trace_fromBlocks] using spin_trace

theorem normalTurn_trace : trace (normalTurn * normalTurn) = -2 := by
  norm_num [normalTurn, fromBlocks_multiply, trace_fromBlocks, trace,
    Matrix.mul_apply, Fin.sum_univ_two, turn]

theorem turns_zero : tangentTurn * normalTurn = 0 := by
  simp [tangentTurn, normalTurn, fromBlocks_multiply]

theorem turns_commute : tangentTurn * normalTurn = normalTurn * tangentTurn := by
  rw [turns_zero]
  simp [tangentTurn, normalTurn, fromBlocks_multiply]

theorem turns_trace : trace (tangentTurn * normalTurn) = 0 := by
  rw [turns_zero, trace_zero]

end FR11.Cart
