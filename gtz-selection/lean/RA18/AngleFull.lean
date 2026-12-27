module
public import RA18.AngleFree
@[expose] public section

/-! Selection of a principal pair against both a nonnegative diagonal
and a negative part on the orthogonal complement. -/
noncomputable section
open Matrix Finset
namespace RA18.Angle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x y : ι → ℝ} {N : Matrix ι ι ℝ}

theorem free_strict (h : Data x y 0) (hN : N.PosSemidef) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : 1 + size N < ∑ i, excess x y N d i) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N - diagonal d).submatrix e e).PosDef := by
  have hp : (plane x y).IsHermitian := by
    have aux (v : ι → ℝ) : (vecMulVec v v).IsHermitian := by
      simpa using (posSemidef_vecMulVec_self_star v).isHermitian
    exact (aux x).add (aux y)
  have hg (i) : excess x y N d i ≤ plane x y i i := by
    rw [excess,max_le_iff]
    exact ⟨(sub_le_self _ (hd i)).trans (sub_le_self _ (show 0 ≤ N i i from hN.diag_nonneg)),
      by rw [plane_apply,← sq,← sq]; positivity⟩
  by_contra hn
  apply ht.not_ge
  refine Circle.free_bound h hN _ (fun _ => le_max_right _ _) hg (by linarith [size_nn N]) ?_
  intro i j hij
  by_contra! hbad
  apply hn
  apply block _ ((hp.sub hN.isHermitian).sub (isHermitian_diagonal d)) i j
  simpa only [Matrix.sub_apply,diagonal_apply_ne _ hij,sub_zero,diagonal_apply,ite_true,
    excess] using hbad

theorem free_linear (h : Data x y 0) (hN : N.PosSemidef) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : N.trace + size N + ∑ i, d i < 1) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N - diagonal d).submatrix e e).PosDef := by
  have hb : 1 + size N < ∑ i, excess x y N d i := by
    refine lt_of_lt_of_le ?_ (sum_le_sum fun i _ => le_max_left
      (plane x y i i - N i i - d i) 0)
    rw [sum_sub_distrib,sum_sub_distrib,Circle.diagonal h]
    simp only [trace,diag_apply] at ht
    linarith
  exact free_strict h hN d hd hb

theorem free_closed (h : Data x y 0) (hN : N.PosSemidef) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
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
    obtain ⟨e,he⟩ := free_linear h (hN.smul h0) _ (fun i => mul_nonneg h0 (hd i)) hb
    refine ⟨e,?_⟩
    have hs : t • diagonal d = diagonal (fun i => t*d i) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [hij]
    rw [hs]
    exact he.posSemidef
  have hz := closure_minimal hu hc
  rw [closure_Ico zero_ne_one] at hz
  simpa [K] using hz (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

omit [DecidableEq ι] in
theorem empty_neg (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (ho : x ⬝ᵥ y = 0) :
    Data x y 0 :=
  ⟨hx,hy,ho,Matrix.PosSemidef.zero,by simp,by simp⟩

theorem general_pair (x y : ι → ℝ) (N : Matrix ι ι ℝ) (d : ι → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (ho : x ⬝ᵥ y = 0)
    (hN : N.PosSemidef) (hd : ∀ i, 0 ≤ d i)
    (ht : N.trace + size N + ∑ i, d i ≤ 1) :
    ∃ e : Fin 2 ↪ ι, ((plane x y - N - diagonal d).submatrix e e).PosSemidef :=
  free_closed (empty_neg hx hy ho) hN d hd ht

#print axioms free_strict
#print axioms free_linear
#print axioms general_pair
end RA18.Angle
