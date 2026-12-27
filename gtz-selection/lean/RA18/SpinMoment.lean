module
public import RA18.SpinScalars
public import RA18.MomentSquare
@[expose] public section
/-! Scalar identities retaining the traceless cubic in dimension three. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin

def corr (C : Mat) := mean C * (U C ⬝ᵥ bvec C) / usq C

lemma usq_nn (C : Mat) : 0 ≤ usq C := by
  unfold usq dotProduct
  exact sum_nonneg fun i _ => mul_self_nonneg _

lemma b_zero (C : Mat) (hu : usq C = 0) : bvec C = 0 :=
  dotProduct_self_eq_zero.mp hu

lemma corr_eq (C : Mat) : usq C * corr C = mean C * (U C ⬝ᵥ bvec C) := by
  by_cases hu : usq C = 0
  · simp [hu,b_zero C hu]
  exact mul_div_cancel₀ _ hu

lemma ell_eq (P : Op) (C : Mat) :
    (bvec C ⬝ᵥ P *ᵥ bvec C) = usq C * ell P C := by
  by_cases hu : usq C = 0
  · simp [hu,b_zero C hu]
  rw [ell,mul_div_cancel₀ _ hu]

lemma enn_eq (P : Op) (C : Mat) :
    ((P *ᵥ bvec C) ⬝ᵥ (P *ᵥ bvec C)) = usq C * enn P C := by
  by_cases hu : usq C = 0
  · simp [hu,b_zero C hu]
  rw [enn,mul_div_cancel₀ _ hu]

lemma cubic_sq (C : Mat) (hC : C.IsSymm) :
    (U C ⬝ᵥ bvec C)^2 ≤ (usq C)^3 / 6 := by
  have t : (U C ⬝ᵥ bvec C)^2 ≤ (U C ⬝ᵥ U C)*(bvec C ⬝ᵥ bvec C) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (U C) (bvec C)
  rw [norm_U C hC, show (bvec C ⬝ᵥ bvec C) = usq C from rfl] at t
  linarith only [t]

lemma corr_le (C : Mat) (hC : C.IsSymm) :
    corr C ≤ (xx C / 6 + 6 * (usq C / 6)) / 2 := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · simp only [corr,← hu,div_zero,xx]
    positivity
  have h : (corr C)^2 ≤ xx C * usq C / 6 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
    rw [← mul_pow,corr_eq,mul_pow]
    unfold xx
    linarith only [mul_le_mul_of_nonneg_left (cubic_sq C hC) (sq_nonneg (mean C))]
  have hx := sq_nonneg (mean C)
  unfold xx at *
  nlinarith only [h,hx,hu,sq_nonneg ((mean C)^2/6-usq C)]

lemma det_expansion (C : Mat) (hC : C.IsSymm) :
    C.det = (mean C)^3 - mean C * usq C / 2 + (U C ⬝ᵥ bvec C)/3 := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := exists_cform hC
  simp [det_fin_three, CForm, U, usq, bvec, flat, mean, dev, trace, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.one_apply, Matrix.mul_apply,pow_two]
  ring

lemma det_gain (P : Op) (C : Mat) (hC : C.IsSymm) (hb : Bounds P C) :
    gain (xx C) (usq C/6) ≤ (xx C-usq C/6)^3 - C.det^2 := by
  have hu := usq_nn C
  have hx := hb.xlo
  by_cases ht : xx C < 3*(usq C/6)
  · have hg : 0 ≤ (18*xx C*(usq C/6)+5*(usq C/6)^2-8/3*(xx C)^2) := by
      nlinarith [mul_le_mul_of_nonneg_right ht.le hx, mul_nonneg hx hu]
    unfold gain
    linarith only [mul_nonneg hu hg, hb.det_le]
  have he : (xx C-usq C/6)^3 - C.det^2 =
      3*(xx C)^2*(usq C/6)-6*(xx C)*(usq C/6)^2-(usq C/6)^3 -
      4*(usq C/6)*(xx C-3*(usq C/6))*corr C - (U C ⬝ᵥ bvec C)^2/9 := by
    rw [det_expansion C hC]
    unfold xx
    linear_combination (2/3*((mean C)^2-3*(usq C/6))) * (corr_eq C)
  rw [he]
  have hs := mul_le_mul_of_nonneg_left (corr_le C hC)
    (mul_nonneg hu (sub_nonneg.mpr (le_of_not_gt ht)))
  unfold gain
  linarith only [hs,cubic_sq C hC,mul_nonneg (sq_nonneg (usq C)) hx,pow_nonneg hu 3]

lemma one_bound (P : Op) (C : Mat) (hb : Bounds P C) (v : Vec) :
    mm C * (v ⬝ᵥ bvec C)^2 ≤ usq C * (v ⬝ᵥ P *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < (v ⬝ᵥ v) := lt_of_le_of_ne
    (sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  have h := hb.trace_le (vecMulVec v v) (transpose_vecMulVec _ _)
  have he (b : Vec) : vecMulVec v v *ᵥ b = (v ⬝ᵥ b) • v := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  have h' : (P*vecMulVec v v*vecMulVec v v).trace = (v ⬝ᵥ v) * (v ⬝ᵥ P *ᵥ v) := by
    rw [mul_vecMulVec,trace_vecMulVec,← mulVec_mulVec,he,mulVec_smul,
      smul_dotProduct,smul_eq_mul,dotProduct_comm (P *ᵥ v)]
  rw [h',he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hp
  linarith only [h]

lemma vec_bound (P : Op) (C : Mat) (hC : C.IsSymm) (hb : Bounds P C) :
    let v := mean C • bvec C - U C
    mm C * usq C * (xx C - 2*corr C) ≤ v ⬝ᵥ P *ᵥ v := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hv := b_zero C hu.symm
    have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hC, ← hu]; norm_num)
    simp [hv,hU,← hu]
  let v := mean C • bvec C - U C
  have h := one_bound P C hb v
  have h' : v ⬝ᵥ bvec C = mean C * usq C - (U C ⬝ᵥ bvec C) := by
    simp only [v,sub_dotProduct,smul_dotProduct,smul_eq_mul,usq]
  rw [h'] at h
  apply le_of_mul_le_mul_left _ hu
  unfold xx
  linarith only [h,mul_nonneg hb.mlo (sq_nonneg (U C ⬝ᵥ bvec C)),
    congrArg (fun z => mm C * usq C * z) (corr_eq C)]

end RA18.Fourth.Spin

