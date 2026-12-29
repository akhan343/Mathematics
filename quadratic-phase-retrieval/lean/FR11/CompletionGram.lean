module

public import FR11.CompletionAlgebra

/-!
# Smooth Gram–Schmidt for an injective pair

The scalar expressions use the Euclidean dot product even though the
matrix spaces use Mathlib's elementwise norm for differentiability.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace FR11.Cart.Transport

def unitVec (v : Vector) := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
def first (A : Pair) := unitVec (A.col 0)
def residual (A : Pair) := A.col 1 - (first A ⬝ᵥ A.col 1) • first A
def second (A : Pair) := unitVec (residual A)
def orth (A : Pair) : Pair := Matrix.of (fun i j => if j = 0 then first A i else second A i)

theorem self_pos {v : Vector} (h : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  exact lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp h))

theorem unit_dot {v : Vector} (h : v ≠ 0) : unitVec v ⬝ᵥ unitVec v = 1 := by
  rw [unitVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (self_pos h).le, inv_mul_cancel₀ (self_pos h).ne']

theorem nonzero_col {A : Pair} (h : Function.Injective A.mulVec) : A.col 0 ≠ 0 := by
  intro e
  have z := h ((A.mulVec_single_one 0).trans (e.trans A.mulVec_zero.symm))
  have eq := congrFun z 0
  simp at eq

theorem nonzero_residual {A : Pair} (h : Function.Injective A.mulVec) : residual A ≠ 0 := by
  intro e
  rw [residual, sub_eq_zero, first, unitVec, smul_smul] at e
  rw [← A.mulVec_single_one 1, ← A.mulVec_single_one 0, ← Matrix.mulVec_smul] at e
  have q := congrFun (h e) 1
  simp at q

theorem first_second {A : Pair} (h : Function.Injective A.mulVec) :
    first A ⬝ᵥ second A = 0 := by
  have h₀ : first A ⬝ᵥ first A = 1 := unit_dot (nonzero_col h)
  have h₁ : first A ⬝ᵥ residual A = 0 := by
    rw [residual, dotProduct_sub, dotProduct_smul, h₀, smul_eq_mul, mul_one, sub_self]
  rw [second, unitVec, dotProduct_smul, h₁, smul_zero]

theorem orth_unit (A : Pair) (h : Function.Injective A.mulVec) :
    (orth A)ᵀ * orth A = 1 := by
  have h₀ : first A ⬝ᵥ first A = 1 := unit_dot (nonzero_col h)
  have h₁ : second A ⬝ᵥ second A = 1 := unit_dot (nonzero_residual h)
  have h₂ := first_second h
  have h₃ : second A ⬝ᵥ first A = 0 := by rw [dotProduct_comm, h₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h₀ | exact h₁ | exact h₂ | exact h₃

theorem orth_perp (B : Start) (A : Pair) (h : Bᵀ * A = 0) :
    Bᵀ * orth A = 0 := by
  have e (j : Fin 2) : Bᵀ *ᵥ A.col j = 0 := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have h₀ : Bᵀ *ᵥ first A = 0 := by
    rw [first, unitVec, Matrix.mulVec_smul, e, smul_zero]
  have h₁ : Bᵀ *ᵥ second A = 0 := by
    rw [second, unitVec, Matrix.mulVec_smul, residual, Matrix.mulVec_sub, Matrix.mulVec_smul,
      h₀, smul_zero, e, sub_zero, smul_zero]
  ext i j
  fin_cases j <;>
    first | exact congrFun h₀ i | exact congrFun h₁ i

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem smoothDot {v w : E → Vector} (hv : ContDiffAt ℝ ∞ v x) (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => v y ⬝ᵥ w y) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hw i)

theorem smoothUnit {v : E → Vector} (hv : ContDiffAt ℝ ∞ v x) (hne : v x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => unitVec (v y)) x := by
  have he := self_pos hne
  exact (((smoothDot hv hv).sqrt he.ne').inv (Real.sqrt_pos.mpr he).ne').smul hv

theorem smoothOrth {A : E → Pair} (ha : ContDiffAt ℝ ∞ A x)
    (hi : Function.Injective (A x).mulVec) : ContDiffAt ℝ ∞ (fun y => orth (A y)) x := by
  have hc (j : Fin 2) : ContDiffAt ℝ ∞ (fun y => (A y).col j) x :=
    contDiffAt_pi.mpr fun i => smoothMat.mp ha i j
  have hf : ContDiffAt ℝ ∞ (fun y => first (A y)) x := smoothUnit (hc 0) (nonzero_col hi)
  have hr : ContDiffAt ℝ ∞ (fun y => residual (A y)) x :=
    (hc 1).sub ((smoothDot hf (hc 1)).smul hf)
  have hs : ContDiffAt ℝ ∞ (fun y => second (A y)) x := smoothUnit hr (nonzero_residual hi)
  apply smoothMat.mpr
  intro i j
  by_cases hj : j = 0
  · simp only [orth, Matrix.of_apply, ite_eq_left hj]
    exact contDiffAt_pi.mp hf i
  · simp only [orth, Matrix.of_apply, ite_eq_right hj]
    exact contDiffAt_pi.mp hs i

end Smooth
end FR11.Cart.Transport
