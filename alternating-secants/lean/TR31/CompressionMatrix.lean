module

public import TR31.CompressionPivot

/-!
# Common compression of the coefficient space of a polynomial matrix

We record the two fixed subspaces, so every linear combination of the
specializations has the same dimension bound.
-/
@[expose] public section
noncomputable section
namespace TR31.Compression
open MvPolynomial Matrix Module

variable {q k b r : ℕ} {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

def Compresses (U : Submodule K (κ → K)) (V : Submodule K (ι → K)) (A : Matrix ι κ K) :=
  ∀ v ∈ U, A *ᵥ v ∈ V

theorem rank_le_of_compresses {U : Submodule K (κ → K)} {V : Submodule K (ι → K)}
    {A : Matrix ι κ K} (h : Compresses U V A) :
    A.rank ≤ finrank K V + (Fintype.card κ - finrank K U) := by
  let f := A.mulVecLin
  have hl := Submodule.finrank_mono (show U ≤ V.comap f from fun _ hx => h _ hx)
  have hk : finrank K (V.comap f) ≤ finrank K V + finrank K f.ker := by
    have H := f.lift_rank_comap_le V
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
    exact_mod_cast H
  have h3 := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h3
  rw [← finrank_range_mulVecLin]
  change finrank K f.range ≤ _
  omega

private lemma exists_dot (φ : Dual K (ι → K)) : ∃ x : ι → K, ∀ y : ι → K, φ y = x ⬝ᵥ y := by
  classical
  refine ⟨fun i => φ (Pi.single i 1),fun y => ?_⟩
  have hy : ∑ i, y i • Pi.single i (1 : K) = y := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← hy]
  simp [dotProduct,mul_comm]

def stack (M : Matrix ι κ (Pol q K)) (a : Fin r → ι) (b : ℕ) :
    Matrix (Fin r × Terms q b) κ K :=
  Matrix.of fun s j => (M (a s.1) j).coeff s.2.val.some

def columns (M : Matrix ι κ (Pol q K)) (c : Fin r → κ) (k : ℕ) :
    Matrix ι (Fin r × Terms q k) K :=
  Matrix.of fun i s => (M i (c s.1)).coeff s.2.val.some

omit [Fintype ι] in
lemma stack_bound (M : Matrix ι κ (Pol q K)) (a : Fin r → ι) (b : ℕ) :
    Fintype.card κ - finrank K (stack M a b).mulVecLin.ker ≤ r*(q+b).choose b := by
  have h := (stack M a b).rank_le_card_height
  simp only [Fintype.card_prod,Fintype.card_fin,card_terms] at h
  have he := (stack M a b).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at he
  rw [← finrank_range_mulVecLin] at h
  omega

omit [Fintype ι] [Fintype κ] in
lemma columns_bound (M : Matrix ι κ (Pol q K)) (c : Fin r → κ) (k : ℕ) :
    finrank K (columns M c k).mulVecLin.range ≤ r*(q+k).choose k := by
  simpa only [Fintype.card_prod,Fintype.card_fin,card_terms,finrank_range_mulVecLin] using
    (columns M c k).rank_le_card_width

omit [Fintype ι] in
lemma right_order (M : Matrix ι κ (Pol q K)) (a : Fin r → ι) (v : κ → K)
    (hv : v ∈ (stack M a b).mulVecLin.ker) (i : Fin r) :
    OrderAtLeast (b+1) (right M a v i) := by
  intro d hd
  obtain ⟨w,hw⟩ := covers_terms d (Nat.le_of_lt_succ hd)
  have he : (stack M a b *ᵥ v) (i,w) = 0 := congrFun (LinearMap.mem_ker.mp hv) (i,w)
  simp only [right,mulVec,dotProduct,submatrix_apply,id_eq,Function.comp_apply,coeff_sum]
  simp only [mulVec,dotProduct,stack,of_apply,hw] at he
  rw [← he]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm,coeff_C_mul,mul_comm]

omit [Fintype κ] in
lemma left_order (M : Matrix ι κ (Pol q K)) (c : Fin r → κ) (u : ι → K)
    (hu : ∀ y ∈ (columns M c k).mulVecLin.range, u ⬝ᵥ y = 0) (j : Fin r) :
    OrderAtLeast (k+1) (left M c u j) := by
  intro d hd
  obtain ⟨w,hw⟩ := covers_terms d (Nat.le_of_lt_succ hd)
  have he := hu ((columns M c k).col (j,w))
    (by rw [range_mulVecLin]; exact Submodule.subset_span ⟨(j,w),rfl⟩)
  simpa only [left,vecMul,dotProduct,submatrix_apply,id_eq,Function.comp_apply,coeff_sum,
    coeff_C_mul,col,transpose_apply,columns,of_apply,hw] using he

theorem pivot_compresses [Infinite K] (M : Matrix ι κ (Pol q K)) (a : Fin r → ι)
    (c : Fin r → κ) (hr : ∀ z, (M.map (eval z)).rank ≤ r)
    (hd : constantCoeff (M.submatrix a c).det ≠ 0)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ k+b+1) (z : Fin q → K) :
    Compresses (stack M a b).mulVecLin.ker (columns M c k).mulVecLin.range
      (M.map (eval z)) := by
  intro v hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨u,hu⟩ := exists_dot φ
  have hleft : ∀ y ∈ (columns M c k).mulVecLin.range, u ⬝ᵥ y = 0 :=
    fun y hy => by rw [← hu]; exact Submodule.mem_dualAnnihilator φ |>.mp hφ y hy
  rw [hu,← eval_scalar,scalar_zero M a c hr hd hdeg u v
    (left_order M c u hleft) (right_order M a v hv),map_zero]

/-- The polynomial representatives may be supplied at any translated origin.
The common subspaces are fixed once for the entire family. -/
theorem polynomial_compression [Infinite K] (F : (Fin q → K) → Matrix ι κ K)
    (hpoly : ∀ y, ∃ M : Matrix ι κ (Pol q K), (∀ i j, (M i j).totalDegree ≤ k+b+1) ∧
      ∀ z, M.map (eval z) = F (y+z))
    (hr : ∀ z, (F z).rank ≤ r) :
    ∃ (U : Submodule K (κ → K)) (V : Submodule K (ι → K)),
      Fintype.card κ - finrank K U ≤ r*(q+b).choose b ∧
      finrank K V ≤ r*(q+k).choose k ∧ ∀ z, Compresses U V (F z) := by
  obtain ⟨M,_,hM⟩ := hpoly 0
  obtain ⟨y,hy⟩ := exists_rank_eval_eq M
  rw [hM,zero_add] at hy
  have hmax (z) : (F z).rank ≤ (F y).rank := by
    rw [hy,← zero_add z,← hM]
    exact rank_map_le_of_injective _ _ _ (IsFractionRing.injective _ _)
  obtain ⟨B,hdeg,hB⟩ := hpoly y
  obtain ⟨a,c,hd⟩ := exists_minor_of_rank (F y)
  have hdet : constantCoeff (B.submatrix a c).det ≠ 0 := by
    rw [← eval_zero,(eval (0 : Fin q → K)).map_det_submatrix,hB,add_zero]
    exact hd
  have hbound (z) : (B.map (eval z)).rank ≤ (F y).rank := by rw [hB]; exact hmax _
  refine ⟨_,_,(stack_bound B a b).trans (Nat.mul_le_mul_right _ (hr y)),
    (columns_bound B c k).trans (Nat.mul_le_mul_right _ (hr y)),?_⟩
  intro z
  simpa only [hB,add_sub_cancel] using pivot_compresses B a c hbound hdet hdeg (z-y)

end TR31.Compression
