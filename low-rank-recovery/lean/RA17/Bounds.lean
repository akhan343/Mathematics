module

public import RA17.Recovery
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Basic unconditional bounds and odd nonsingular spaces

The lower bound follows by restricting the map to matrices supported on
the first `2*r` columns. The corank-one result in odd dimension uses the
connectedness of the punctured space and the oddness of determinant.
-/

@[expose] public section

namespace RA17

open Matrix Module

variable {d m r c : ℕ}

/-- Restrict the map to a copy of the space of `d` by `2*r` matrices. -/
theorem lower_of_achievable (h : 2 * r ≤ d) (ha : Achievable d r m) : d * (2 * r) ≤ m := by
  obtain ⟨A, hA⟩ := ha
  let f := Fin.castLE h
  let J := (1 : Mat d).submatrix f id
  let K := (1 : Mat d).submatrix id f
  have hJK : J * K = 1 := by
    rw [show J * K = ((1 : Mat d) * 1).submatrix f f from
      (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm]
    rw [one_mul, Matrix.submatrix_one _ (Fin.castLE_injective h)]
  let L : Matrix (Fin d) (Fin (2 * r)) ℝ →ₗ[ℝ] Mat d :=
    { toFun := fun Y => Y * J
      map_add' := fun Y Z => Matrix.add_mul Y Z J
      map_smul' := fun t Y => Matrix.smul_mul t Y J }
  have hi : Function.Injective ((measure A).comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Y hY
    have he := (uniform_iff A).mp hA (Y * J) ((rank_le_iff _).mpr ⟨_, _, rfl⟩) hY
    calc Y = Y * J * K := by rw [Matrix.mul_assoc, hJK, Matrix.mul_one]
         _ = 0 := by rw [he, Matrix.zero_mul]
  simpa [finrank_matrix] using LinearMap.finrank_le_finrank_of_injective hi

theorem lower (h : 2 * r ≤ d) : d * (2 * r) ≤ mu d r :=
  lower_of_achievable h (achievable_mu d r)

theorem det_ne_zero_of_full_rank {X : Mat d} (h : d ≤ X.rank) : X.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  exact Nat.le_antisymm X.rank_le_width h

/-- If `d` is odd, a two-dimensional space cannot consist solely of
invertible matrices away from zero. -/
theorem dim_le_one_of_odd (hd : Odd d) {W : Submodule ℝ (Mat d)} (hW : HighRank 1 W) :
    finrank ℝ W ≤ 1 := by
  by_contra! h
  let F : W → ℝ := fun X => (X : Mat d).det
  have hc : Continuous F := (continuous_subtypeVal : Continuous fun X : W => (X : Mat d)).matrix_det
  have hn (X : W) (hx : X ∈ ({0} : Set W)ᶜ) : F X ≠ 0 := by
    apply det_ne_zero_of_full_rank
    have := hW X X.property (fun he => hx (Submodule.coe_eq_zero.mp he))
    omega
  have ho (X : W) : F (-X) = - F X := by
    simp only [F, Submodule.coe_neg, Matrix.det_neg, Fintype.card_fin, hd.neg_one_pow, neg_one_mul]
  have hs := isConnected_compl_singleton_of_one_lt_rank (one_lt_rank_of_one_lt_finrank h) (0 : W)
  obtain ⟨X, hx⟩ := hs.nonempty
  have hy : -X ∈ ({0} : Set W)ᶜ := by simpa using hx
  have hz : (0 : ℝ) ∈ F '' ({0} : Set W)ᶜ := by
    rcases le_total (F X) 0 with hneg | hpos
    · exact hs.isPreconnected.intermediate_value hx hy hc.continuousOn
        ⟨hneg, by rw [ho]; exact neg_nonneg.mpr hneg⟩
    · exact hs.isPreconnected.intermediate_value hy hx hc.continuousOn
        ⟨by rw [ho]; exact neg_nonpos.mpr hpos, hpos⟩
  obtain ⟨Z, hz', he⟩ := hz
  exact hn Z hz' he

/-- Scalar multiples of the identity give at least one dimension. -/
theorem one_le_M (hd : 0 < d) (hc : 1 ≤ c) : 1 ≤ M d c := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hW : HighRank c (ℝ ∙ (1 : Mat d)) := by
    intro X hX hn
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hX
    have ht : t ≠ 0 := by rintro rfl; simp at hn
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht),
      Matrix.rank_one, Fintype.card_fin]
    omega
  have := dim_le_M hW
  rwa [finrank_span_singleton (one_ne_zero : (1 : Mat d) ≠ 0)] at this

theorem M_one (hd : Odd d) : M d 1 = 1 := by
  obtain ⟨W, hW, hw⟩ := attained_M d 1
  exact Nat.le_antisymm (hw ▸ dim_le_one_of_odd hd hW) (one_le_M hd.pos le_rfl)

/-- For all `r`, including `r=0`, the corank-one threshold in dimension `2*r+1`. -/
theorem mu_corank_one (r : ℕ) : mu (2 * r + 1) r = (2 * r + 1) ^ 2 - 1 := by
  have hd : Odd (2 * r + 1) := ⟨r, rfl⟩
  rw [mu_eq_sq_sub_M (d := 2 * r + 1) (Nat.lt_succ_self (2 * r)), Nat.add_sub_cancel_left, M_one hd]

#print axioms lower_of_achievable
#print axioms lower
#print axioms dim_le_one_of_odd
#print axioms one_le_M
#print axioms M_one
#print axioms mu_corank_one

end RA17
