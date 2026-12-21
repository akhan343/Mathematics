module
public import SP03.OnePolynomial

/-! Exact generic degree for Sp₂ in the original critical-point definition. -/
@[expose] public section
noncomputable section
namespace SP03
namespace RankOne
open Matrix
variable {U K : ComplexMat 1}

theorem std_lr : std 1 ℂ l r = 1 := by simp [l,r,std_blocks]

theorem skew_form (s : skew K) : K = K l r • std 1 ℂ := by
  have diag (i : Idx 1) : K i i = 0 := by
    have a : K i i = -K i i := congrArg (fun M : ComplexMat 1 => M i i) s
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp a)
  have off : K r l = -K l r := congrArg (fun M : ComplexMat 1 => M l r) s
  have cases (i : Idx 1) : i = l ∨ i = r := by
    rcases i with i|i
    · exact .inl (congrArg Sum.inl (Subsingleton.elim _ _))
    · exact .inr (congrArg Sum.inr (Subsingleton.elim _ _))
  ext i j
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;>
    simp [off,diag,Matrix.smul_apply,smul_eq_mul] <;> simp [l,r,std_blocks]

theorem gram_one (U : ComplexMat 1) : gram U = delta U • std 1 ℂ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [gram,delta,l,r,Matrix.mul_apply,std_blocks,Fin.eq_zero] <;> ring

theorem norm_one (U : ComplexMat 1) :
    Uᵀ * U * std 1 ℂ + std 1 ℂ * (Uᵀ * U) = energy U • std 1 ℂ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [energy,l,r,Matrix.mul_apply,std_blocks,Fin.eq_zero] <;> ring

theorem denom_one (t : ℂ) :
    denom (t • std 1 ℂ) = (1-t^2) • (1 : ComplexMat 1) := by
  rw [denom,Matrix.smul_mul,Matrix.mul_smul,std_square,smul_smul,pow_two,
    smul_neg,sub_smul,one_smul,sub_eq_add_neg]

theorem quartic_one (U : ComplexMat 1) (t : ℂ) :
    quartic U (t • std 1 ℂ) ↔ (poly U).eval t = 0 := by
  have eq : (1-t^2)*(1-t^2) - (delta U + t*energy U + t*(delta U*t)) =
      (poly U).eval t := by rw [poly_eval]; ring
  rw [quartic,denom_one,gram_one,add_assoc,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_add,norm_one]
  simp only [Matrix.smul_mul,Matrix.mul_smul,std_square,neg_mul,one_mul,mul_one,smul_neg,
    sub_neg_eq_add,smul_smul,← add_smul]
  rw [eq_comm,← sub_eq_zero,← sub_smul,eq,smul_eq_zero]
  exact or_iff_left (by intro h; have a := std_lr; simp [h] at a)

def scalarMatrixEquiv (f : freeData (flat U)) :
    {t : ℂ // (poly U).eval t = 0} ≃ {K // Admissible U K} where
  toFun t := by
    refine ⟨t.val • std 1 ℂ,?_,?_,(quartic_one _ _).mpr t.property⟩
    · rw [skew,transpose_smul,std_transpose,smul_neg]
    · rw [denom_one,det_smul,det_one,mul_one]
      exact (isUnit_iff_ne_zero.mpr (no_exception f t.property)).pow _
  invFun k := by
    refine ⟨k.val l r,(quartic_one _ _).mp ?_⟩
    rw [← skew_form k.property.1]
    exact k.property.2.2
  left_inv t := by
    apply Subtype.ext
    change (t.val • std 1 ℂ) l r = _
    rw [Matrix.smul_apply,std_lr,smul_eq_mul,mul_one]
  right_inv k := Subtype.ext (skew_form k.property.1).symm

end RankOne
open RankOne

theorem rank_one_degree : edDegree 1 = 4 := by
  obtain ⟨u,f,⟨b⟩⟩ := free_on_open (quartic_count 1)
  let U := matrixOf u
  let e := ((b.symm.trans (scalarMatrixEquiv (U:=U) f).symm).trans (scalarEquiv f))
  simpa using Fintype.card_congr e

theorem rank_one_generic : GenericCount 1 4 := generic_iff_degree.mpr rank_one_degree

end SP03
end
