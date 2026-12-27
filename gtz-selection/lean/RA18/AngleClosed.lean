module
public import RA18.AngleExact
@[expose] public section

/-! The boundary case follows by scaling both negative terms toward
zero along a common ray and using closedness. -/
noncomputable section
open Matrix Finset
namespace RA18.Angle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x y : ι → ℝ} {N : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem size_scale (t : ℝ) (ht : 0 ≤ t) (N : Matrix ι ι ℝ) :
    size (t • N) = t * size N := by
  have h : size (t • N)^2 = (t * size N)^2 := by
    rw [mul_pow,size_sq,size_sq]
    simp only [Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  nlinarith only [h,size_nn (t • N),mul_nonneg ht (size_nn N)]

omit [DecidableEq ι] in
theorem Data.scale (h : Data x y N) (t : ℝ) (ht : 0 ≤ t) :
    Data x y (t • N) :=
  ⟨h.x_norm,h.y_norm,h.ortho,h.neg.smul ht,
    by rw [smul_mulVec,h.kill_x,smul_zero],by rw [smul_mulVec,h.kill_y,smul_zero]⟩

theorem Data.closed (h : Data x y N) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : N.trace + size N + ∑ i, d i ≤ 1) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N - diagonal d).submatrix e e).PosSemidef := by
  let K := {t : ℝ | ∃ e : Fin 2 ↪ ι,
    ((plane x y - t • N - t • diagonal d).submatrix e e).PosSemidef}
  have hc : IsClosed K := by
    unfold K
    simp only [Set.ofPred_exists]
    refine isClosed_iUnion_of_finite fun e => ?_
    refine isClosed_setOfPred_posSemidef.preimage
      (f := fun t : ℝ => (plane x y - t • N - t • diagonal d).submatrix e e) ?_
    fun_prop
  have hu : Set.Ico 0 1 ⊆ K := by
    rintro t ⟨h0,h1⟩
    have hb : (t • N).trace + size (t • N) + ∑ i, t*d i < 1 := by
      rw [trace_smul,smul_eq_mul,size_scale t h0,← Finset.mul_sum,← mul_add,← mul_add]
      exact (mul_le_mul_of_nonneg_left ht h0).trans_lt (by simpa)
    obtain ⟨e,he⟩ := (h.scale t h0).linear _ (fun i => mul_nonneg h0 (hd i)) hb
    refine ⟨e,?_⟩
    have hs : t • diagonal d = diagonal (fun i => t*d i) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [hij]
    rw [hs]
    exact he.posSemidef
  have hz := closure_minimal hu hc
  rw [closure_Ico zero_ne_one] at hz
  simpa [K] using hz (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

#print axioms Data.shifted
#print axioms Data.closed
end RA18.Angle
