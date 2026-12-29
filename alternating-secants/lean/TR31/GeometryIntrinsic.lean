module

public import TR31.GeometrySpace
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Zariski tangent vectors and retracting a parametrization

A tangent vector at an affine point annihilates, to first order, every polynomial
in the vanishing ideal. The upper inclusion for a parametrization can be checked
using a polynomial inverse up to a scalar that is one at the point.
-/

@[expose] public section
noncomputable section

namespace TR31

open MvPolynomial

variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ]

/-- Formal first derivative in direction v at y. -/
def directional (y v : ι → K) (f : MvPolynomial ι K) : K :=
  ∑ i, aeval y (pderiv i f) * v i

/-- Embedded affine Zariski tangent space over the ground field. -/
def zariskiTangent (S : Set (ι → K)) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | ∀ f ∈ vanishingIdeal K S, directional y v f = 0}
  zero_mem' := by
    intro f _
    simp [directional]
  add_mem' := by
    intro u v hu hv f hf
    have h₁ := hu f hf
    have h₂ := hv f hf
    simp only [directional, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
    rw [h₁, h₂, add_zero]
  smul_mem' := by
    intro a v hv f hf
    have h := hv f hf
    unfold directional at h ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, h, mul_zero]

theorem directional_aeval (x v : σ → K) (F : ι → MvPolynomial σ K) (f : MvPolynomial ι K) :
    directional x v (aeval F f) =
      directional (polynomialMap F x) ((jacobianAt F x).mulVec v) f := by
  unfold polynomialMap
  simp only [directional, pderiv_aeval, map_sum, map_mul, comp_aeval_apply,
    Matrix.mulVec, dotProduct, jacobianAt_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, aeval_eq_eval]
  rw [Finset.sum_comm]

private theorem directional_sub (x v : ι → K) (f g : MvPolynomial ι K) :
    directional x v (f - g) = directional x v f - directional x v g := by
  simp only [directional, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem directional_mul_X (x v : ι → K) (g : MvPolynomial ι K) (i : ι) :
    directional x v (g * X i) = x i * directional x v g + aeval x g * v i := by
  classical
  simp only [directional, pderiv_mul, map_add, map_mul, aeval_X, pderiv_X, Pi.single_apply,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  simp [mul_comm _ (x i), mul_assoc]

omit [Fintype ι] in
private theorem directional_component (x v : σ → K) (F : ι → MvPolynomial σ K) (i : ι) :
    directional x v (F i) = (jacobianAt F x).mulVec v i := by
  simp only [directional, Matrix.mulVec, dotProduct, jacobianAt_apply, aeval_eq_eval]

variable [Infinite K]

theorem jacobianAt_range_le_zariskiTangent (F : ι → MvPolynomial σ K) (x : σ → K) :
    LinearMap.range (jacobianAt F x).mulVecLin ≤
      zariskiTangent (zariskiClosure K (Set.range (polynomialMap F))) (polynomialMap F x) := by
  rintro _ ⟨v,rfl⟩ f hf
  rw [vanishingIdeal_polynomialImage, RingHom.mem_ker] at hf
  change directional _ ((jacobianAt F x).mulVec v) f = 0
  rw [← directional_aeval, hf]
  simp [directional]

theorem zariskiTangent_eq_of_retraction (F : ι → MvPolynomial σ K) (x : σ → K)
    (G : σ → MvPolynomial ι K) (H : MvPolynomial ι K)
    (hG : polynomialMap G (polynomialMap F x) = x)
    (hH : aeval (polynomialMap F x) H = 1)
    (hret : ∀ t, polynomialMap F (polynomialMap G (polynomialMap F t)) =
      (aeval (polynomialMap F t) H) • polynomialMap F t)
    (hrad : polynomialMap F x ∈ LinearMap.range (jacobianAt F x).mulVecLin) :
    zariskiTangent (zariskiClosure K (Set.range (polynomialMap F))) (polynomialMap F x) =
      LinearMap.range (jacobianAt F x).mulVecLin := by
  apply le_antisymm _ (jacobianAt_range_le_zariskiTangent F x)
  intro v hv
  let y := polynomialMap F x
  let c := directional y v H
  have heq : (jacobianAt F x).mulVec ((jacobianAt G y).mulVec v) = c • y + v := by
    funext i
    have hf : aeval G (F i) - H * X i ∈
        vanishingIdeal K (zariskiClosure K (Set.range (polynomialMap F))) := by
      rw [vanishingIdeal_zariskiClosure, mem_vanishingIdeal_iff]
      rintro _ ⟨t, rfl⟩
      rw [map_sub, map_mul, aeval_X, comp_aeval_apply, sub_eq_zero]
      exact congrFun (hret t) i
    have hh := hv _ hf
    rw [directional_sub, directional_mul_X, directional_aeval, hG,
      directional_component _ _ F, sub_eq_zero, hH, one_mul, mul_comm] at hh
    exact hh
  have hmem : c • y + v ∈ LinearMap.range (jacobianAt F x).mulVecLin :=
    ⟨_, heq⟩
  simpa only [y, add_sub_cancel_left] using Submodule.sub_mem _ hmem (Submodule.smul_mem _ c hrad)

end TR31

