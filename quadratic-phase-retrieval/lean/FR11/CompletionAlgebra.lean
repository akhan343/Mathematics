module

public import FR11.Frame

/-!
# Local transport for a smooth family of full column rank matrices

The transport is polynomial in two matrices. On the diagonal it is a nonzero
scalar multiple of the identity. On the normal space to the first matrix
it maps into the normal space to the second.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace FR11.Cart.Transport

section Smooth
variable {E m n p : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype n] [Fintype p] {x : E}

theorem smoothMat {A : E → Matrix m n ℝ} :
    ContDiffAt ℝ ∞ A x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x := by
  change ContDiffAt ℝ ∞ (fun y i j => A y i j) x ↔ _
  simp_rw [contDiffAt_pi]

theorem smoothMul {A : E → Matrix m n ℝ} {B : E → Matrix n p ℝ}
    (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => A y * B y) x := by
  apply smoothMat.mpr
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (smoothMat.mp ha i k).mul (smoothMat.mp hb k j)

theorem smoothTranspose {A : E → Matrix m n ℝ} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => (A y)ᵀ) x :=
  smoothMat.mpr fun i j => smoothMat.mp ha j i

variable [DecidableEq n]

theorem smoothDet {A : E → Matrix n n ℝ} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  exact contDiffAt_prod fun i _ => smoothMat.mp ha _ _

theorem smoothAdjugate {A : E → Matrix n n ℝ} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => (A y).adjugate) x := by
  apply smoothMat.mpr
  intro i j
  simp only [Matrix.adjugate_apply]
  apply smoothDet
  apply smoothMat.mpr
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne h]
    exact smoothMat.mp ha _ _

end Smooth

abbrev Start := Matrix Ix Col ℝ
abbrev Pair := Matrix Ix (Fin 2) ℝ
abbrev Vector := Ix → ℝ

def delta (A : Start) := (Aᵀ * A).det
def tangent (A : Start) : Mat := A * (Aᵀ * A).adjugate * Aᵀ
def normal (A : Start) : Mat := delta A • (1 : Mat) - tangent A
def step (A B : Start) : Mat := normal B + tangent A

theorem step_self (A : Start) : step A A = delta A • (1 : Mat) := by
  rw [step, normal, sub_add_cancel]

theorem delta_ne (A : Start) (h : Function.Injective A.mulVec) : delta A ≠ 0 := by
  have hk : (Aᵀ * A).mulVecLin.ker = ⊥ := by
    rw [Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr h
  have hu : IsUnit (Aᵀ * A) :=
    Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem step_self_det (A : Start) (h : Function.Injective A.mulVec) :
    (step A A).det ≠ 0 := by
  rw [step_self, det_smul, det_one, mul_one]
  exact pow_ne_zero _ (delta_ne A h)

theorem normal_left (A : Start) : Aᵀ * normal A = 0 := by
  rw [normal, tangent, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, delta, sub_self]

theorem step_normal (A B : Start) (N : Pair) (hn : Aᵀ * N = 0) :
    Bᵀ * (step A B * N) = 0 := by
  rw [step, Matrix.add_mul, tangent, Matrix.mul_assoc _ Aᵀ, hn, Matrix.mul_zero, add_zero,
    ← Matrix.mul_assoc, normal_left, Matrix.zero_mul]

theorem step_injective (A B : Start) (N : Pair) (hn : Function.Injective N.mulVec)
    (he : (step A B).det ≠ 0) : Function.Injective (step A B * N).mulVec := by
  have hu : IsUnit (step A B) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr he)
  intro x y h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hn (Matrix.mulVec_injective_of_isUnit hu h)

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem smoothTangent {A : E → Start} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => tangent (A y)) x :=
  smoothMul (smoothMul ha (smoothAdjugate (smoothMul (smoothTranspose ha) ha)))
    (smoothTranspose ha)

theorem smoothStep {A B : E → Start} (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => step (A y) (B y)) x := by
  have hd : ContDiffAt ℝ ∞ (fun y => delta (B y)) x :=
    smoothDet (smoothMul (smoothTranspose hb) hb)
  exact ((hd.smul (contDiffAt_const (c := (1 : Mat)))).sub (smoothTangent hb)).add
    (smoothTangent ha)

theorem step_continuous : Continuous (fun q : Start × Start => step q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  exact (smoothStep (A := Prod.fst) (B := Prod.snd) (x := q) (by fun_prop)
    (by fun_prop)).continuousAt

end Smooth

theorem exists_initial (A : Start) (ha : Function.Injective A.mulVec) :
    ∃ N : Pair, Aᵀ * N = 0 ∧ Function.Injective N.mulVec := by
  let K := Aᵀ.mulVecLin.ker
  have hn : Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ K := by
    have hh := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    have h' : Function.Injective A.mulVecLin := ha
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose,
      ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj h'] at hh
    simp only [Module.finrank_pi, Ix, Col, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] at hh ⊢
    unfold K
    omega
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ hn
  let N := LinearMap.toMatrix' (K.subtype.comp e.toLinearMap)
  have he (v : Fin 2 → ℝ) : N *ᵥ v = (e v).val := LinearMap.toMatrix'_mulVec _ _
  refine ⟨N, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, he, Matrix.zero_mulVec]
    exact (e _).property
  · intro x y h
    rw [he, he] at h
    exact e.injective (Subtype.ext h)

end FR11.Cart.Transport
