module

public import TR31.CompressionPolynomial

/-!
# A pivot identity for scalar contractions

Fix a maximal minor at the origin. If the corresponding columns vanish
to order k+1 after applying a covector, and the corresponding rows vanish
to order b+1 on an input vector, their scalar contraction vanishes through
degree k+b+1. This avoids using formal power series or stalks.
-/
@[expose] public section
noncomputable section
namespace TR31.Compression
open MvPolynomial Matrix

variable {q k b r p : ℕ} {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

theorem pivot_identity (M : Matrix ι κ K) (a : Fin r → ι) (c : Fin r → κ)
    (hr : M.rank ≤ r) (hd : (M.submatrix a c).det ≠ 0) (v : κ → K) :
    (M.submatrix a c).det • (M *ᵥ v) =
      M.submatrix id c *ᵥ ((M.submatrix a c).adjugate *ᵥ (M.submatrix a id *ᵥ v)) := by
  let X := M.submatrix id c
  have hle : Submodule.span K (Set.range X.col) ≤ Submodule.span K (Set.range M.col) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨c i,rfl⟩)
  have heq : X.mulVecLin.range = M.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_range_col,finrank_span_range_col]
    have hsub : (M.submatrix a c).rank ≤ X.rank := X.rank_submatrix_le a id
    rw [rank_of_det_ne_zero hd,Fintype.card_fin] at hsub
    exact hr.trans hsub
  obtain ⟨w, hw⟩ : M *ᵥ v ∈ X.mulVecLin.range := heq.symm ▸ LinearMap.mem_range_self _ v
  change X *ᵥ w = M *ᵥ v at hw
  have hw' : M.submatrix a id *ᵥ v = M.submatrix a c *ᵥ w :=
    funext (fun i => (congrFun hw (a i)).symm)
  rw [hw',mulVec_mulVec w,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul,← hw]

def scalar (M : Matrix ι κ (Pol q K)) (u : ι → K) (v : κ → K) :=
  (C ∘ u) ⬝ᵥ (M *ᵥ (C ∘ v))

def left (M : Matrix ι κ (Pol q K)) (c : Fin r → κ) (u : ι → K) :=
  (C ∘ u) ᵥ* M.submatrix id c

def right (M : Matrix ι κ (Pol q K)) (a : Fin r → ι) (v : κ → K) :=
  M.submatrix a id *ᵥ (C ∘ v)

lemma eval_scalar (M : Matrix ι κ (Pol q K)) (u : ι → K) (v : κ → K) (z : Fin q → K) :
    eval z (scalar M u v) = u ⬝ᵥ ((M.map (eval z)) *ᵥ v) := by
  simp [scalar,mulVec,dotProduct]

/-- Multiplication by one extra determinant makes this identity valid even
at points where the selected minor drops rank. -/
theorem scalar_identity [Infinite K] (M : Matrix ι κ (Pol q K))
    (a : Fin r → ι) (c : Fin r → κ) (hr : ∀ z, (M.map (eval z)).rank ≤ r)
    (u : ι → K) (v : κ → K) :
    let P := M.submatrix a c
    (P.det * P.det) * scalar M u v =
      P.det * (left M c u ⬝ᵥ (P.adjugate *ᵥ right M a v)) := by
  intro P
  apply MvPolynomial.funext
  intro z
  rw [map_mul,map_mul,map_mul,eval_scalar,mul_assoc]
  by_cases hz : eval z P.det = 0
  · simp [hz]
  apply congrArg (fun t => eval z P.det * t)
  have hP : eval z P.det = ((M.map (eval z)).submatrix a c).det :=
    (eval z).map_det_submatrix M a c
  have hd := pivot_identity (M.map (eval z)) a c (hr z) (hP ▸ hz) v
  rw [hP,← smul_eq_mul,← dotProduct_smul,hd,dotProduct_mulVec]
  have hadj : P.adjugate.map (eval z) = ((M.map (eval z)).submatrix a c).adjugate :=
    (eval z).map_adjugate P
  rw [← hadj]
  simp [left,right,vecMul,mulVec,dotProduct]

lemma degree_scalar (M : Matrix ι κ (Pol q K)) (hdeg : ∀ i j, (M i j).totalDegree ≤ p)
    (u : ι → K) (v : κ → K) : (scalar M u v).totalDegree ≤ p := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  simp only [Function.comp_apply,totalDegree_C,zero_add]
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  simp only [Function.comp_apply,totalDegree_C,add_zero]
  exact hdeg _ _

theorem scalar_zero [Infinite K] (M : Matrix ι κ (Pol q K)) (a : Fin r → ι)
    (c : Fin r → κ) (hr : ∀ z, (M.map (eval z)).rank ≤ r)
    (hd : constantCoeff (M.submatrix a c).det ≠ 0)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ k+b+1)
    (u : ι → K) (v : κ → K)
    (hu : ∀ i, OrderAtLeast (k+1) (left M c u i))
    (hv : ∀ j, OrderAtLeast (b+1) (right M a v j)) : scalar M u v = 0 := by
  have h : OrderAtLeast ((k+1)+(b+1))
      (((M.submatrix a c).det * (M.submatrix a c).det) * scalar M u v) := by
    rw [scalar_identity M a c hr u v]
    apply OrderAtLeast.mul_left
    apply OrderAtLeast.sum
    intro i
    apply (hu i).mul
    apply OrderAtLeast.sum
    intro j
    exact (hv j).mul_left _
  exact (h.cancel (by rw [map_mul]; exact mul_ne_zero hd hd)).eq_zero
    ((degree_scalar M hdeg u v).trans_lt (by omega))

end TR31.Compression
