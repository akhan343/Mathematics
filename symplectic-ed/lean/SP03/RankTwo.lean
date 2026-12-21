module
public import SP03.TernaryTests

/-! Exact generic count in rank two. The only arithmetic used here is
the kernel-checked ternary calculation and the eight mixed solutions. -/
@[expose] public section
noncomputable section
namespace SP03
open Projective Projective.Ternary Matrix Module
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

/-- Any separated collection satisfying the homogeneous equations and the
orbit equations over independent data has at most 32 points. -/
theorem projective_rank_two {I : Type} [Fintype I] {u : Coords 2}
    (a : AlgebraicIndependent ℚ u) {z : H → I → ℂ} (sep : Separated z)
    (o : Vanishes (integerEval u) O z)
    (q : Vanishes (integerEval u) A2 (tensor z z)) : Fintype.card I ≤ 32 := by
  have inj := integerEval_injective a
  have r₁ := selected_bound z O _ l1.get o
    (lift_injective _ inj _ red_surjective _ (detected_inj first))
  have r₂ := section_rank inj red_surjective q detect2Rows
  have r₃ := section_rank inj red_surjective (grow_zero q) detect3Rows
  have r₄ := section_rank inj red_surjective (grow_zero (grow_zero q)) detect4Rows
  let v := tensor z (tensor z (tensor z z))
  have zero : Function.Injective (C5.map red).mulVec :=
    null_injective fun w hw => detect5Rows w hw (by simp [l5])
  have st := stable_of_cut A5 none last z v (grow_zero (grow_zero (grow_zero q)))
    (lift_injective _ inj _ red_surjective _ zero)
  have cov (i) : ∃ f ∈ (evaluation v).range, f i ≠ 0 := by
    obtain ⟨j,hj⟩ := sep.active i
    exact ⟨_,mem_evaluation v (j,j,j,j),mul_ne_zero hj (mul_ne_zero hj (mul_ne_zero hj hj))⟩
  change finrank ℂ (evaluation v).range ≤ _ at r₄
  rw [interpolate_projective sep cov st,finrank_top,finrank_fintype_fun_eq_card] at r₄
  rw [show l1.length = 9 from rfl] at r₁
  rw [show l2.length = 14 from rfl] at r₂
  rw [show l3.length = 8 from rfl] at r₃
  rw [show l4.length = 1 from rfl] at r₄
  omega

theorem rank_two_upper : edDegree 2 ≤ 24 := by
  obtain ⟨u,a,y,sy,h⟩ := Boundary.eight_independent
  obtain ⟨e⟩ := independent_count a
  let x i := (e.symm i).val
  have c (i) : critical (matrixOf u) (x i) := (e.symm i).property
  have sep := joined_separated (x:=x) (Subtype.val_injective.comp e.symm.injective) sy
  have left (i) : (fun a => joined x y a (.inl i)) = homogenize 1 (x i) := by
    funext a; cases a <;> rfl
  have right (i) : (fun a => joined x y a (.inr i)) = homogenize 0 (y i) := by
    funext a; cases a <;> rfl
  have mem (i) : mat (fun a => joined x y a i) ∈ orbitSlice (matrixOf u) := by
    cases i with
    | inl i => rw [left]; exact mem_orbitSlice (c i)
    | inr i => rw [right]; exact (h i).1
  have q : Vanishes (integerEval u) A2 (tensor (joined x y) (joined x y)) := by
    apply vanishes_all _ _ _ mem
    rintro (i|i) j
    · rw [left]; exact quad_critical (c i) _
    · rw [right]; exact quad_infinity (h i) _
  have b := projective_rank_two a sep (vanishes_O _ _ mem) q
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at b
  omega

theorem rank_two_degree : edDegree 2 = 24 := le_antisymm rank_two_upper rank_two_lower

theorem rank_two_generic : GenericCount 2 24 :=
  generic_iff_degree.mpr rank_two_degree

end SP03
end
