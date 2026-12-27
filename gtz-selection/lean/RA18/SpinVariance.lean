module
public import RA18.SpinMoment
public import RA18.MomentAux
@[expose] public section
/-! A bound for variance of the residual fourth-moment operator. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin

private lemma cs_two (a b c : ℝ) (he : 0 ≤ a) (hf : 0 ≤ b)
    (hh : ∀ p q : ℝ, 0 ≤ p^2*a+2*p*q*c+q^2*b) : c^2 ≤ a*b := by
  rcases he.eq_or_lt with h|h
  · have hv := hh (-(b+1)) c
    rw [← h] at hv ⊢
    nlinarith only [hv,mul_nonneg hf (sq_nonneg c)]
  apply le_of_mul_le_mul_left _ h
  linarith only [hh c (-a)]

private lemma cap (Q : Op) (hQ : Q.IsSymm) (hn : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v) (u : Vec) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) ≤ Q.trace * (u ⬝ᵥ Q *ᵥ u) := by
  have cs' (x : Vec) : (x ⬝ᵥ Q *ᵥ u)^2 ≤ (x ⬝ᵥ Q *ᵥ x) * (u ⬝ᵥ Q *ᵥ u) := by
    apply cs_two _ _ _ (hn x) (hn u)
    intro p q
    have e : (u ⬝ᵥ Q *ᵥ x) = (x ⬝ᵥ Q *ᵥ u) := by
      rw [dotProduct_mulVec,← mulVec_transpose,hQ,dotProduct_comm]
    have h := hn (p • x + q • u)
    simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,e] at h
    linarith only [h]
  rw [trace,sum_mul]
  apply sum_le_sum
  intro i _
  simpa [sq] using cs' (Pi.single i 1)

theorem variance (P : Op) (C : Mat) (hP : P.IsSymm) (hT : P.trace = 6)
    (hb : Bounds P C) :
    enn P C - (ell P C)^2 ≤ (6-ell P C)*(ell P C-mm C) := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · simp [ell,enn,mm,← hu]
  let Q := usq C • P - mm C • vecMulVec (bvec C) (bvec C)
  have hQ : Q.IsSymm := by
    change Pᵀ = P at hP
    simp only [IsSymm,Q,transpose_sub,transpose_smul,hP,transpose_vecMulVec]
  have hv (x : Vec) : vecMulVec (bvec C) (bvec C) *ᵥ x = (x ⬝ᵥ bvec C) • bvec C := by
    rw [vecMulVec_mulVec,dotProduct_comm x]
    ext i
    exact mul_comm _ _
  have hn (x : Vec) : 0 ≤ x ⬝ᵥ Q *ᵥ x := by
    simp only [Q,sub_mulVec,smul_mulVec,hv,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    linarith only [one_bound P C hb x]
  have h := cap Q hQ hn (bvec C)
  simp only [Q,trace_sub,trace_smul,trace_vecMulVec,hT,sub_mulVec,smul_mulVec,hv,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (P *ᵥ bvec C) (bvec C),ell_eq,enn_eq,
    show bvec C ⬝ᵥ bvec C = usq C from rfl] at h
  apply le_of_mul_le_mul_left _ (pow_pos hu 3)
  linarith only [h]

end RA18.Fourth.Spin

