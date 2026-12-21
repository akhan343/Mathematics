module
public import SP03.DiagonalSlice
public import SP03.MarkedChart

/-! Algebraic transport along the off-diagonal scaling.
No continuity of a field automorphism is assumed. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial Filter Topology Metric
open scoped Matrix.Norms.Frobenius
variable {m r d : ℕ} {U : ComplexMat m} {V : Mat m ℝ}

def thin {K : Type} [Field K] (W : Mat m K) (t : K) : Mat m K :=
  of fun i j => if i=j then W i j else t*W i j

theorem thin_path (W : ComplexMat m) : PolyMat (thin W) := by
  intro i j
  simp only [thin,Matrix.of_apply]
  split
  · exact PolyFn.const _
  · exact PolyFn.var.mul (.const _)

theorem thin_zero {K : Type} [Field K] (W : Mat m K) :
    thin W 0 = Matrix.diagonal W.diag := by
  ext i j
  by_cases e : i=j <;> simp [thin,e]

theorem thin_one {K : Type} [Field K] (W : Mat m K) : thin W 1 = W := by
  ext i j
  simp [thin]

def shrink (K : Type) [Field K] (n : ℕ) := 1 / ((n:K)+1)

theorem shrink_ne (n : ℕ) : shrink ℂ n ≠ 0 := by
  unfold shrink
  exact one_div_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n))

theorem thin_independent (a : AlgebraicIndependent ℚ (flat U)) (n : ℕ) :
    AlgebraicIndependent ℚ (flat (thin U (shrink ℂ n))) := by
  apply independent_parameters a
  intro i
  let v := flat (thin U (shrink ℂ n))
  let H := Algebra.adjoin ℚ (Set.range v)
  have h : v i ∈ H := Algebra.subset_adjoin (Set.mem_range_self i)
  have k : (n:ℂ)+1 ∈ H := H.add_mem (H.natCast_mem _) H.one_mem
  change U i.1 i.2 ∈ H
  change (if i.1=i.2 then U i.1 i.2 else shrink ℂ n * U i.1 i.2) ∈ H at h
  split at h
  · exact h
  · have t : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simpa only [shrink, ← mul_assoc, mul_one_div, div_self t, one_mul] using H.mul_mem k h

theorem thin_conjugate (f : ℂ ≃+* ℂ) (e : ∀ i, f (flat U i)=flat (complexify V) i) (n : ℕ) :
    ∀ i, f (flat (thin U (shrink ℂ n)) i) =
      flat (complexify (thin V (shrink ℝ n))) i := by
  rintro ⟨i,j⟩
  have h : f (U i j)=↑(V i j) := e (i,j)
  change f (if i=j then U i j else shrink ℂ n * U i j) =
      Complex.ofReal (if i=j then V i j else shrink ℝ n * V i j)
  split <;> simp [h,shrink]

theorem thin_tendsto (V : Mat m ℝ) :
    Tendsto (fun n => thin V (shrink ℝ n)) atTop (𝓝 (Matrix.diagonal V.diag)) := by
  have h : Continuous (thin V) := by
    apply continuous_matrix
    intro i j
    simp only [thin,Matrix.of_apply]
    split <;> fun_prop
  rw [← thin_zero]
  exact (h.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem thin_equation {A : CurveEquation d} (a : AlgebraicIndependent ℚ (flat U))
    (h : obeys (thin U) r A) (f : ℂ ≃+* ℂ) (e : ∀ i, f (flat U i)=flat (complexify V) i)
    (n : ℕ) (k : realizesMinimum r (thin V (shrink ℝ n))) :
    (∑ i, ((A i).map f.toRingHom).eval (shrink ℂ n) *
      (↑(bestValue r (thin V (shrink ℝ n))) : ℂ)^i.val) = 0 := by
  obtain ⟨Y,y⟩ := k
  have u := thin_conjugate f e n
  obtain ⟨Z,c,s,z⟩ := move_back f u Y.property.1
  have l := h _ (shrink_ne n) (thin_independent a n) ⟨Z,c,s.trans Y.property.2⟩
  have x : f.toRingHom.mapMatrix (thin U (shrink ℂ n)) = complexify (thin V (shrink ℝ n)) :=
    Matrix.ext fun i j => u (i,j)
  have b : f.toRingHom.mapMatrix Z = Y.val := z
  have j : f.toRingHom (shrink ℂ n) = shrink ℂ n := by simp [shrink]
  have q := congrArg f.toRingHom l
  simp only [map_sum,map_mul,map_pow,map_zero,value_change,x,b,y] at q
  simpa only [← Polynomial.eval_map_apply,j] using q

theorem diagonal_root {S : Finset (Idx m)} {A : CurveEquation d}
    (a : AlgebraicIndependent ℚ (flat U)) (h : obeys (thin U) S.card A)
    (s : admissible S) :
    (initialEquation A).IsRoot (dropped S U.diag) := by
  obtain ⟨V,b,l,k⟩ := chamber s
  obtain ⟨f,e⟩ := conjugate a b
  let g (t : ℂ) (Y : Mat m ℝ) :=
    ∑ i, ((A i).map f.toRingHom).eval t * (↑(bestValue S.card Y):ℂ)^i.val
  have c : Continuous fun p : ℂ × Mat m ℝ => g p.1 p.2 := by
    unfold g bestValue
    fun_prop
  have tc : Tendsto (shrink ℂ) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t := (c.tendsto _).comp (tc.prodMk_nhds (thin_tendsto V))
  have z : g 0 (Matrix.diagonal V.diag)=0 :=
    tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds
      (((thin_tendsto V).eventually k).mono (fun n w => thin_equation a h f e n w))
  have trans : f.toRingHom (dropped S U.diag) = (↑(dropped S V.diag) : ℂ) := by
    have j (i : Idx m) : f.toRingHom (U i i) = (↑(V i i):ℂ) := e (i,i)
    simp only [dropped, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases w : i ∈ S <;> simp only [w, ite_true, ite_false, map_zero, map_pow, diag_apply, j,
      Complex.ofReal_zero, Complex.ofReal_pow]
  apply f.toRingHom.injective
  rw [map_zero]
  simp only [initialEquation,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    map_sum,map_mul,map_pow,trans]
  simpa only [g,l,Polynomial.eval_zero_map] using z

end SP03.Series
end
