module
public import SP03.SymCanonicalRows

/-! A triangular certificate for the row-space test after canonical
reduction. Both eliminations are verified by induction on finite weights.
This uses only selected rows and does not require a full inverse. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical
open Matrix
set_option maxHeartbeats 400000
variable {K ι κ : Type} [Field K] {z y : ℕ}

/-- If a linear combination giving the current row uses only earlier rows
besides that row, its membership can be propagated through the list. -/
theorem triangular [Fintype κ] (W : Submodule K (Fin z → K))
    (X : Matrix κ (Fin z) K) (weight : κ → ℕ)
    (h : ∀ i, X i ∈ W ∨ ∃ v : κ → K, v i ≠ 0 ∧
      (∀ j, j ≠ i → v j ≠ 0 → weight j < weight i) ∧ (∑ j, v j • X j) ∈ W) :
    ∀ i, X i ∈ W := by
  classical
  intro i
  induction i using WellFounded.induction (measure weight).wf with
  | h i ih =>
    rcases h i with done'|⟨v,ne,lt,mem⟩
    · exact done'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at mem
    have rest : (∑ j ∈ Finset.univ.erase i, v j • X j) ∈ W := by
      apply Submodule.sum_mem
      intro j hj
      by_cases a : v j = 0
      · rw [a,zero_smul]
        exact W.zero_mem
      exact W.smul_mem _ (ih j (lt j (Finset.mem_erase.mp hj).1 a))
    have m := W.sub_mem mem rest
    rw [add_sub_cancel_right] at m
    simpa only [inv_smul_smul₀ ne] using W.smul_mem (v i)⁻¹ m

theorem row_mul [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ (Fin z) K)
    (r : ι) : (A * B : Matrix ι (Fin z) K) r = ∑ j, A r j • B j := by
  ext l
  simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

variable {M : Matrix ι (Fin z) K} {H : Matrix κ (Fin z) K}
    {keep : Fin y → Fin z} {A : Matrix (Fin z) (Fin y) K}

/-- The chosen rows of the original matrix have the factorization L H.
A nonzero diagonal and the weight test verify triangularity of L. -/
theorem echelon_mem [Fintype κ] (sel : κ → ι) (L : Matrix κ κ K) (weight : κ → ℕ)
    (fac : L * H = M.submatrix sel id)
    (diag : ∀ r, L r r ≠ 0)
    (prior : ∀ r s, s ≠ r → L r s ≠ 0 → weight s < weight r) :
    ∀ r, H r ∈ Submodule.span K (Set.range M) := by
  apply triangular _ H weight
  intro r
  refine Or.inr ⟨L r,diag r,prior r,?_⟩
  rw [← row_mul L H r,fac]
  exact Submodule.subset_span ⟨sel r,rfl⟩

/-- Back substitution. Each column is either free with the specified
coordinate row in A, or a pivot whose other entries have smaller weight. -/
def Profile (H : Matrix κ (Fin z) K) (keep : Fin y → Fin z)
    (A : Matrix (Fin z) (Fin y) K) (weight : Fin z → ℕ) : Prop :=
  ∀ j, (∃ l, keep l = j ∧ A j = Pi.single l 1) ∨
    ∃ r, H r j ≠ 0 ∧ ∀ k, k ≠ j → H r k ≠ 0 → weight k < weight j

theorem spanned_of_profile (w : Fin z → ℕ) (row : ∀ r, H r ∈ Submodule.span K (Set.range M))
    (profile : Profile H keep A w) (zero : H * A = 0) :
    Spanned M keep A := by
  let C : Matrix (Fin z) (Fin z) K := 1 - A * pick K keep
  have hc : H * C = H := by
    rw [show C = _ from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,zero,
      Matrix.zero_mul,sub_zero]
  apply triangular _ C w
  intro j
  rcases profile j with ⟨l,e,v⟩|⟨r,ne,lt⟩
  · left
    have a : C j = 0 := by
      ext k
      simp only [C,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,v,Pi.single_apply,
        ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,pick,
        Matrix.of_apply,e,eq_comm (a:=j),sub_self,Pi.zero_apply]
    rw [a]
    exact Submodule.zero_mem _
  refine Or.inr ⟨H r,ne,lt,?_⟩
  rw [← row_mul H C r,hc]
  exact row r

/-- Use an LU factorization on the selected rows, verify the echelon
profile and test H A = 0. Unused input rows play no role. -/
theorem spanned_of_lu [Fintype κ] (sel : κ → ι) (L : Matrix κ κ K)
    (rowWeight : κ → ℕ) (colWeight : Fin z → ℕ)
    (fac : L * H = M.submatrix sel id)
    (diag : ∀ r, L r r ≠ 0)
    (prior : ∀ r s, s ≠ r → L r s ≠ 0 → rowWeight s < rowWeight r)
    (profile : Profile H keep A colWeight) (zero : H * A = 0) :
    Spanned M keep A :=
  spanned_of_profile colWeight (echelon_mem sel L rowWeight fac diag prior) profile zero

#print axioms triangular
#print axioms spanned_of_profile
#print axioms spanned_of_lu
end SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical
end
