module
public import FR11.RotationSpace

/-! # Every orthogonal symmetry group is finite below twelve measurements -/

@[expose] public section
noncomputable section
namespace FR11.Rotation
open Matrix
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {A : Family ℝ 7 m} {M P Q : InputMatrix}

private def eqns (A : Family ℝ 7 m) : Set (ℝ × InputMatrix) :=
  {p | p.2ᵀ + p.2 + p.1 • (p.2ᵀ * p.2) = 0} ∩
    ⋂ X ∈ space A, {p | p.2ᵀ * X + X * p.2 + p.1 • (p.2ᵀ * X * p.2) ∈ space A}

private theorem closed_eqns (A : Family ℝ 7 m) : IsClosed (eqns A) := by
  unfold eqns
  apply IsClosed.inter
  · exact isClosed_eq ((continuous_snd.matrix_transpose.add continuous_snd).add
      (continuous_fst.smul (continuous_snd.matrix_transpose.matrix_mul continuous_snd)))
      continuous_const
  apply isClosed_iInter
  intro X
  apply isClosed_iInter
  intro _
  have h : Continuous (fun p : ℝ × InputMatrix => p.2ᵀ * X) :=
    continuous_snd.matrix_transpose.matrix_mul continuous_const
  exact (space A).isClosed_of_finiteDimensional.preimage
    ((h.add (continuous_const.matrix_mul continuous_snd)).add
      (continuous_fst.smul (h.matrix_mul continuous_snd)))

private theorem equations (hp : P ∈ group A) {t : ℝ} (ht : 0 < t)
    (he : P = 1 + t • M) : (t,M) ∈ eqns A := by
  subst P
  constructor
  · have h := hp.1
    simp only [transpose_add,transpose_one,transpose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul] at h
    suffices hh : t • (Mᵀ + M + t • (Mᵀ * M)) = 0 from (smul_eq_zero.mp hh).resolve_left ht.ne'
    rw [← sub_eq_zero] at h
    rw [←h]
    module
  simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  intro X hx
  have h := (space A).sub_mem (hp.2.2 X hx) hx
  simp only [transpose_add,transpose_one,transpose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul] at h
  rw [← (space A).smul_mem_iff ht.ne']
  convert h using 1
  module

theorem separated (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A) (hm : m < 12) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ group A, ‖P-1‖ < ε → P = 1 := by
  let E := ((Set.Icc (0:ℝ) 1) ×ˢ Metric.sphere (0 : InputMatrix) 1) ∩ eqns A
  have hc : IsCompact E := (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (closed_eqns A)
  have hn : (0:ℝ) ∉ Prod.fst '' E := by
    rintro ⟨⟨t,M⟩,⟨⟨_,hM⟩,h₁,h₂⟩,rfl⟩
    simp only [Metric.mem_sphere,dist_zero_right] at hM
    simp only [Set.mem_ofPred_eq,zero_smul,add_zero] at h₁
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,zero_smul,add_zero] at h₂
    exact hm.not_ge (span_lower hs hr (eq_neg_of_add_eq_zero_left h₁)
      (norm_ne_zero_iff.mp (hM.trans_ne one_ne_zero)) h₂)
  have ho := (hc.image continuous_fst).isClosed.isOpen_compl
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho _ hn
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro P hp hh
  by_contra h
  let t := ‖P-1‖
  let M := t⁻¹ • (P-1)
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hz : P = 1 + t • M := by rw [show M = t⁻¹ • (P-1) from rfl,smul_inv_smul₀ ht.ne']; abel
  have hu : M ∈ Metric.sphere (0 : InputMatrix) 1 := by
    simpa [M,t] using (norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr h))
  have hm' : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (lt_min_iff.mp hh).1
  exact he hm' ⟨(t,M),⟨⟨⟨ht.le,(lt_min_iff.mp hh).2.le⟩,hu⟩,equations hp ht hz⟩,rfl⟩

theorem finite (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A) (hm : m < 12) :
    (group A).Finite := by
  obtain ⟨ε,hε,he⟩ := separated hs hr hm
  apply (group_compact A).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro Q hq
  refine ⟨{P | ‖P * Qᵀ-1‖ < ε},isOpen_lt
    ((continuous_id.matrix_mul continuous_const).sub continuous_const).norm continuous_const,?_⟩
  ext P
  constructor
  · rintro ⟨hh,hp⟩
    have h := he _ (quotient_mem hp hq) hh
    have he' := congrArg (fun X => X * Q) h
    rw [Matrix.mul_assoc,hq.1,Matrix.mul_one,Matrix.one_mul] at he'
    exact he'
  intro h
  have : P = Q := h
  subst P
  exact ⟨by simpa [hq.2.1] using hε,hq⟩

#print axioms separated
#print axioms finite

end FR11.Rotation
