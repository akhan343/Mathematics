module
public import FR11.HopfGeneric
public import FR11.Seven

/-! # Positive-definite families and hyperplane restrictions -/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Matrix

variable {d m : ℕ} {A : Family ℝ d m} {j : Fin m}

private theorem qcont (A : Family ℝ d m) (i : Fin m) :
    Continuous (fun x => quad A x i) :=
  continuous_id.star.dotProduct ((continuous_const (y := A i)).matrix_mulVec continuous_id)

private theorem qscale (A : Family ℝ d m) (i : Fin m) (x : Fin d → ℝ) (r : ℝ) :
    quad A (r • x) i = r^2 * quad A x i := by
  simp only [quad,star_trivial,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

private theorem shift_one (h : (A j).PosDef) (i : Fin m) :
    ∃ t : ℝ, ∀ x, x ≠ 0 → 0 < quad A x i + t * quad A x j := by
  let S := Metric.sphere (0 : Fin d → ℝ) 1
  have hp : ∀ x ∈ S, 0 < quad A x j := by
    intro x hx
    exact h.dotProduct_mulVec_pos (by intro he; simp [he,S] at hx)
  have hc : ContinuousOn (fun x => -quad A x i / quad A x j) S :=
    ((qcont A i).neg.continuousOn).div (qcont A j).continuousOn
      (fun x hx => (hp x hx).ne')
  obtain ⟨t,ht⟩ := (isCompact_sphere _ _).bddAbove_image hc
  refine ⟨t+1,?_⟩
  intro x hx
  let r := ‖x‖⁻¹
  have hr : r • x ∈ S := by simpa [S,r] using (norm_smul_inv_norm (𝕜 := ℝ) hx)
  have hh : -quad A (r • x) i / quad A (r • x) j < t+1 :=
    lt_of_le_of_lt (ht ⟨r • x,hr,rfl⟩) (by linarith)
  rw [div_lt_iff₀ (hp _ hr),neg_lt_iff_pos_add',qscale,qscale] at hh
  have hr' : r^2 > 0 := sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  apply (mul_lt_mul_iff_right₀ hr').mp
  linarith

/-- An invertible triangular change makes all rows positive definite. -/
theorem convert_positive (hs : ∀ i, (A i).IsHermitian) (hr : Retrieves A)
    (h : (A j).PosDef) : ∃ M : Family ℝ d m, (∀ i, (M i).PosDef) ∧ Retrieves M := by
  choose t ht using shift_one h
  let c := fun i => if i = j then (0 : ℝ) else t i
  let M : Family ℝ d m := fun i => A i + c i • A j
  have he (x : Fin d → ℝ) (i : Fin m) : quad M x i = quad A x i + c i * quad A x j := by
    simp only [M,quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  refine ⟨M,?_,?_⟩
  · intro i
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact (hs i).add ((hs j).smul (show IsSelfAdjoint (c i) from star_trivial _))
    intro x hx
    change 0 < quad M x i
    rw [he]
    by_cases hij : i = j
    · subst i
      simpa [c,quad] using h.dotProduct_mulVec_pos hx
    · simpa [c,hij] using ht i x hx
  · intro x y heq
    apply hr
    have hj : quad A x j = quad A y j := by simpa [he,c] using congrFun heq j
    funext i
    have hi := congrFun heq i
    rw [he,he,hj] at hi
    exact add_right_cancel hi

/-- Positive definite realizations at every multiple of four from eight onward. -/
theorem positive (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : Family ℝ (4*n) (8*n-4), (∀ i, (M i).PosDef) ∧ Retrieves M := by
  by_cases he : n = 2
  · subst n
    exact ⟨Eight.definite,Eight.all_positive,Eight.definite_retrieves⟩
  obtain ⟨M,hs,hr,j,hj⟩ := with_positive (coordinates n).toLinearMap
    (coordinates n).injective (by omega)
  exact convert_positive hs hr hj

theorem positive_prev (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : Family ℝ (4*n-1) (8*n-4), (∀ i, (M i).PosDef) ∧ Retrieves M := by
  have h := positive n hn
  rw [show 4*n = 4*n-1+1 by omega] at h
  obtain ⟨M,hM,hR⟩ := h
  exact ⟨trim M,fun i => (hM i).submatrix (Fin.castSucc_injective _),trim_retrieves hR⟩

theorem upper_prev (n : ℕ) (hn : 2 ≤ n) : minimum ℝ (4*n-1) ≤ 8*n-4 := by
  obtain ⟨M,hM,hR⟩ := positive_prev n hn
  exact minimum_le ⟨M,fun i => (hM i).isHermitian,hR⟩

#print axioms convert_positive
#print axioms positive
#print axioms positive_prev
#print axioms upper_prev

end FR11.Hopf.Generic
