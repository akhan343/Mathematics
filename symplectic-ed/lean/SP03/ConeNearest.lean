module
public import SP03.RealCone
public import Mathlib.Analysis.Matrix.Normed

/-! Existence of real critical points throughout a neighborhood of
each real matrix of the prescribed rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Frobenius
variable {m r : ℕ} {U Z : Mat m ℝ}

theorem real_distance (U Z : Mat m ℝ) : value U Z=dist Z U ^2 := by
  rw [dist_eq_norm,frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [value,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply,Real.rpow_two,
    Real.norm_eq_abs,sq_abs]
  simp only [pow_two]
  rw [Finset.sum_comm]

theorem closed_cone (m r : ℕ) : IsClosed (realCone m r) := by
  unfold realCone
  simp only [Set.ofPred_and]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (Matrix.isClosed_setOfPred_rank_le _))

theorem nearest_real (z : Z ∈ realCone m r) (U : Mat m ℝ) :
    ∃ X ∈ realCone m r, IsMinOn (value U) (realCone m r) X ∧ dist X U ≤ dist Z U := by
  have comp := (isCompact_closedBall U (dist Z U)).inter_right (closed_cone m r)
  obtain ⟨X,⟨w,b⟩,k⟩ := comp.exists_isMinOn ⟨Z,mem_closedBall.mpr le_rfl,z⟩
    (f:=fun Y => dist Y U) (by fun_prop)
  refine ⟨X,b,?_,mem_closedBall.mp w⟩
  intro Y l
  have xy : dist X U ≤ dist Y U := by
    by_cases h : dist Y U ≤ dist Z U
    · exact k ⟨mem_closedBall.mpr h,l⟩
    · exact (mem_closedBall.mp w).trans (le_of_not_ge h)
  change value U X ≤ value U Y
  rw [real_distance,real_distance]
  exact pow_le_pow_left₀ dist_nonneg xy _

theorem rank_near (Z : Mat m ℝ) : ∀ᶠ X in 𝓝 Z, Z.rank ≤ X.rank := by
  by_cases e : Z.rank=0
  · simp [e]
  filter_upwards [((Matrix.isClosed_setOfPred_rank_le (K:=ℝ) (m:=Idx m) (n:=Idx m)
    (Z.rank-1)).isOpen_compl.mem_nhds (x:=Z) (by simp; omega))] with X h
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq] at h
  omega

theorem centre_near (z : Z ∈ realCone m r) (k : Z.rank=r) :
    ∀ᶠ U in 𝓝 Z, ∃ X : Mat m ℝ, sideField U X ∧ sideField Uᵀ Xᵀ ∧ X.rank=r := by
  obtain ⟨ε,pos,h⟩ := Metric.eventually_nhds_iff.mp (rank_near Z)
  filter_upwards [ball_mem_nhds Z (half_pos pos)] with V l
  obtain ⟨X,b,n,q⟩ := nearest_real z V
  have f := best_both b n
  refine ⟨X,f.1,f.2,le_antisymm b.2.2 ?_⟩
  have u : dist V Z < ε/2 := mem_ball.mp l
  have j := h (y:=X) (by linarith [dist_triangle X V Z,dist_comm V Z])
  exact k ▸ j

end SP03.Series
end
