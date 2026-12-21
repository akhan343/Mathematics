module
public import SP03.LocalExact
public import SP03.Puiseux
public import SP03.RankTwo

/-! Unramifiedness at the first two strata and the remaining sums. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U : ComplexMat m} {X : Mat m F}

theorem turn_multiplier (U : ComplexMat m) (X : Mat m F) :
    multiplier U (turn.mapMatrix X) = turn.mapMatrix (multiplier U X) := by
  have s : turn.mapMatrix (scale X) = scale (turn.mapMatrix X) := by
    ext i j : 1
    change turn (parameter * X i j) = parameter * turn (X i j)
    rw [map_mul,turn_s]
  have h : turn.mapMatrix (datum U) = datum U := by
    ext i j : 1
    have k := congrArg (fun M => M i j) (turn_input U)
    change turn (parameter⁻¹ * datum U i j) = parameter⁻¹ * datum U i j at k
    rw [map_mul,map_inv₀,turn_s] at k
    exact mul_left_cancel₀ (inv_ne_zero nonzero) k
  have j : turn.mapMatrix (std m F) = std m F := by
    rw [std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [Matrix.one_apply,apply_ite turn]
  have tr (A : Mat m F) : turn.mapMatrix Aᵀ = (turn.mapMatrix A)ᵀ := rfl
  simp only [multiplier,Pencil.Z,input,map_mul,tr,j,map_sub,h,s]

theorem marked_unramified (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (rescaled U) X) (r : (limit X).rank = 1) :
    lattice 1 X := by
  let z : CentreOne U := ⟨limit X,central_at a c,r⟩
  let x : Above U z.val := ⟨X,c,rfl⟩
  apply (periodic_iff x 1).mp
  apply separates a z
  change part 0 (multiplier U (turn.mapMatrix X)) = part 0 (multiplier U X)
  rw [turn_multiplier,turn_part]

theorem first_two_unramified (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (rescaled U) X) (r : (limit X).rank ≤ 1) :
    ∀ i j q, (X i j).coeff q ≠ 0 → ∃ k : ℕ, q+1 = (k:ℚ) := by
  intro i j q n
  rcases r.eq_or_lt with e|l
  · have w := integral_scale a c
    have lower : 0 ≤ q+1 := by
      by_contra! t
      have u := w i j _ t
      change (HahnSeries.single (1:ℚ) (1:ℂ) * X i j).coeff (q+1) = 0 at u
      rw [HahnSeries.coeff_single_mul,add_sub_cancel_right,one_mul] at u
      exact n u
    obtain ⟨b,h⟩ := marked_unramified a c e i j q n
    rw [Nat.cast_one,one_mul] at h
    rw [h] at lower ⊢
    have y : 0 ≤ b+1 := by exact_mod_cast lower
    exact ⟨(b+1).toNat,by exact_mod_cast (Int.toNat_of_nonneg y).symm⟩
  · obtain ⟨b,h⟩ := vertex_unramified a c (rank_zero_iff.mp (by omega)) i j q n
    exact ⟨b+1,by simp [h]⟩

theorem rank_two_weights : weight 2 0 = 4 ∧ weight 2 1 = 8 ∧ weight 2 2 = 12 := by
  refine ⟨(degree_by_rank 2).1,weight_one_exact (by decide),?_⟩
  have h := degree_two_strata (m:=2) (by decide)
  rw [rank_two_degree] at h
  norm_num [Fin.sum_univ_succ] at h
  omega

theorem four_remaining :
    weight 4 0 = 16 ∧ weight 4 1 = 64 ∧
    (GenericCount 4 31392 ↔ weight 4 2 + weight 4 3 + weight 4 4 = 31312) ∧
    (GenericCount 4 65664 ↔ weight 4 2 + weight 4 3 + weight 4 4 = 65584) := by
  refine ⟨(degree_by_rank 4).1,weight_one_exact (by decide),?_⟩
  rw [four_three_weights,four_three_weights]
  omega

theorem low_rank_exact (hm : 0 < m) :
    (∀ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) →
      Nonempty (CentreOne U ≃ Fin (2*m)) ∧
      (∀ z : CentreOne U, Nonempty (Above U z.val ≃ Fin (2^(m-1)))) ∧
      (∀ X, critical (rescaled U) X → (limit X).rank ≤ 1 →
        ∀ i j q, (X i j).coeff q ≠ 0 → ∃ k : ℕ, q+1 = (k:ℚ))) ∧
    weight m 0 = 2^m ∧ weight m 1 = m*2^m ∧
    edDegree m = (m+1)*2^m + ∑ i : Fin (m-1), weight m (i.val+2) :=
  ⟨fun _ a => ⟨central_one_independent a,rank_one_lifts a,fun _ => first_two_unramified a⟩,
    (degree_by_rank m).1,weight_one_exact hm,degree_two_strata hm⟩

end SP03.Series
end
