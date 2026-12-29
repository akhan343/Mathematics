module

public import TR31.Split
public import TR31.GeometryTangent

@[expose] public section
noncomputable section
namespace TR31.Split

variable {e a : ℕ → ℕ} {p n u : ℕ}

/-- A witness with no cuts is literally a minor of the Jacobian. -/
theorem W.lower (w : W p e 0 n a u) :
    u ≤ (genericJacobian (pluckerSum p n (a 0))).rank := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := w
  have ht (j : Fin u) : (c j).t = 0 := Nat.eq_zero_of_le_zero (hc j).1
  have hj (j : Fin u) : (c j).j < a 0 := by
    simpa only [ht j] using (hc j).2.1
  let rows : Fin u → Rows p n := fun i => Set.powersetCard.ofFinEmbEquiv
    (OrderEmbedding.ofStrictMono (fun k => (⟨r i k,(hr i).2.1 k⟩ : Fin n))
      (fun _ _ h => (hr i).1 h))
  let cols : Fin u → Param p n (a 0) :=
    fun j => (⟨(c j).j,hj j⟩,⟨(c j).i,(hc j).2.2.1⟩,(c j).l)
  let y : Frame p ℂ := Int.castRingHom ℂ ∘ x
  let f : Param p n (a 0) → ℂ := fun z => y (0,z.1,z.2.1,z.2.2)
  have hy : (mat e y r c).det ≠ 0 := by
    unfold y
    rw [← map_minor]
    simpa using hx
  have hm : (jacobianAt (pluckerSum p n (a 0)) f).submatrix rows cols = mat e y r c := by
    rw [jacobianAt_pluckerSum]
    ext i j
    simp only [Matrix.submatrix_apply, tangentMatrix, mat, Matrix.of_apply, entry]
    congr 1
    ext m l
    have he : ¬ InBlock e 0 (r i m) := by simp [InBlock]
    by_cases hl : l = (c j).l <;>
      simp [rows,cols,minorMatrix,hl,ht,he,f,Fin.ext_iff,OrderEmbedding.ofStrictMono]; grind
  rw [← hm] at hy
  apply le_trans _ (rank_jacobianAt_le _ f)
  simpa only [Matrix.rank_of_det_ne_zero hy, Fintype.card_fin] using
    (jacobianAt (pluckerSum p n (a 0)) f).rank_submatrix_le rows cols

end TR31.Split
