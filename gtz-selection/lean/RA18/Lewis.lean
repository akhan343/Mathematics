module
public import RA18.Spectral
@[expose] public section

/-! A variational construction of fourth-moment Lewis position. -/
open Matrix Finset
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace RA18.Fourth
variable {ι : Type} [Fintype ι] {r : ℕ}

private def moment (A : Frame ι r) (d : ι → ℝ) :=
  ∑ i, d i * (A i ⬝ᵥ A i)^2

private lemma moment_pos {A : Frame ι r} (hf : full A)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {B : Frame (Fin r) r} (hb : B ≠ 0) : 0 < moment (A * B) d := by
  have h : ∃ i, (A * B) i ≠ 0 := by
    by_contra! h
    have hm : A * B = 0 := by ext i j; exact congrFun (h i) j
    apply hb
    apply Matrix.ext_of_mulVec_single
    intro j
    apply hf
    rw [mulVec_mulVec,hm,zero_mulVec,zero_mulVec,mulVec_zero]
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i,mem_univ i,mul_pos (hd i) (pow_pos (self_pos hi) 2)⟩

private lemma moment_smul (A : Frame ι r) (d : ι → ℝ) (t : ℝ) :
    moment (t • A) d = t^4 * moment A d := by
  unfold moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change d i * ((t • A i) ⬝ᵥ (t • A i)) ^ 2 = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

private def ratio (A : Frame ι r) (d : ι → ℝ) (B : Frame (Fin r) r) :=
  B.det^4 / (moment (A * B) d)^r

private lemma ratio_smul (A : Frame ι r) (d : ι → ℝ)
    (B : Frame (Fin r) r) {t : ℝ} (ht : t ≠ 0) : ratio A d (t • B) = ratio A d B := by
  unfold ratio
  rw [det_smul,Fintype.card_fin,Matrix.mul_smul,moment_smul,mul_pow,mul_pow,
    ← pow_mul,← pow_mul,mul_comm 4 r,mul_div_mul_left _ _ (pow_ne_zero _ ht)]

private lemma maximize (hr : 0 < r) (A : Frame ι r) (hf : full A)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ B : Frame (Fin r) r, B.det ≠ 0 ∧ moment (A * B) d = (r : ℝ)^2 ∧
      ∀ C, ratio A d C ≤ ratio A d B := by
  let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let S := Metric.sphere (0 : Frame (Fin r) r) 1
  have hs {C : Frame (Fin r) r} (h : C ≠ 0) : ‖C‖⁻¹ • C ∈ S := by
    rw [show S = _ from rfl, Metric.mem_sphere,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hz {C : Frame (Fin r) r} (h : C ∈ S) : C ≠ 0 := by
    rintro rfl
    simp [S] at h
  have hf' : Continuous (fun C : Frame (Fin r) r => moment (A * C) d) := by
    have hmul : Continuous (fun C : Frame (Fin r) r => A * C) :=
      continuous_const.matrix_mul continuous_id
    unfold moment dotProduct
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_finsetSum _ fun j _ => (hmul.matrix_elem i j).mul
        (hmul.matrix_elem i j)).pow 2)
  have hc : ContinuousOn (ratio A d) S := by
    exact (continuous_id.matrix_det.pow 4).continuousOn.div (hf'.pow r).continuousOn
      (fun _ h => pow_ne_zero r (moment_pos hf hd (hz h)).ne')
  obtain ⟨C,hC,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn
    ⟨_,hs (show (1 : Frame (Fin r) r) ≠ 0 from one_ne_zero)⟩ hc
  have hg (Y : Frame (Fin r) r) (hY : Y ≠ 0) : ratio A d Y ≤ ratio A d C := by
    rw [← ratio_smul A d Y (inv_ne_zero (norm_ne_zero_iff.mpr hY))]
    exact hmax (hs hY)
  have hp : 0 < ratio A d C := by
    have hp' : 0 < ratio A d 1 := by
      unfold ratio
      rw [det_one,one_pow]
      exact div_pos one_pos (pow_pos (moment_pos hf hd one_ne_zero) _)
    exact hp'.trans_le (hg 1 one_ne_zero)
  have he : C.det ≠ 0 := by
    intro h
    simp [ratio,h] at hp
  have hM := moment_pos hf hd (hz hC)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let t := Real.sqrt (Real.sqrt ((r : ℝ)^2 / moment (A * C) d))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t • C,?_,?_,fun Y => ?_⟩
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') he
  · rw [Matrix.mul_smul,moment_smul,show t^4 = (r : ℝ)^2 / moment (A * C) d by
      unfold t
      rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)],div_mul_cancel₀ _ hM.ne']
  · rw [ratio_smul _ _ _ ht.ne']
    by_cases hY : Y = 0
    · simpa [hY,ratio,det_zero] using hp.le
    exact hg Y hY

private def vary (j k : Fin r) (t : ℝ) : Frame (Fin r) r :=
  1 + replicateCol Unit (Pi.single j t) * replicateRow Unit (Pi.single k (1 : ℝ))

private lemma vary_zero (j k : Fin r) : vary j k 0 = 1 := by
  ext a b
  simp [vary]

private lemma vary_det (j k : Fin r) (t : ℝ) :
    (vary j k t).det = 1 + t * (if j = k then 1 else 0) := by
  unfold vary
  rw [det_one_add_replicateCol_mul_replicateRow,single_dotProduct,Pi.single_apply]
  by_cases h : j = k <;> simp [h,Ne.symm]

omit [Fintype ι] in
private lemma vary_row (A : Frame ι r) (j k : Fin r) (i : ι) (t : ℝ) :
    (A * vary j k t) i = (A i + Pi.single k (t * A i j) : Fin r → ℝ) := by
  ext b
  unfold vary
  rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc]
  simp [Matrix.mul_apply,Pi.single_apply]
  by_cases hb : b = k <;> simp [hb,mul_comm]

private lemma vary_moment (A : Frame ι r) (d : ι → ℝ) (j k : Fin r) :
    HasDerivAt (fun t => moment (A * vary j k t) d)
      (4 * ∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i k) 0 := by
  unfold moment
  rw [mul_sum]
  apply HasDerivAt.fun_sum (A := fun i t => d i *
    ((A * vary j k t) i ⬝ᵥ (A * vary j k t) i)^2)
  intro i _
  have hrow (t : ℝ) :
      (A * vary j k t) i ⬝ᵥ (A * vary j k t) i =
        (A i ⬝ᵥ A i) + (t * (2 * A i j * A i k) + t^2 * (A i j)^2) := by
    rw [vary_row,add_dotProduct,dotProduct_add,dotProduct_single,single_dotProduct,
      Pi.add_apply,Pi.single_eq_same]
    ring
  simp only [hrow]
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * A i j * A i k)).fun_add
    (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const ((A i j)^2))
  convert (((h.const_add (A i ⬝ᵥ A i)).fun_pow 2).const_mul (d i)) using 1
  norm_num
  ring

/-- Fourth-moment Lewis position in every positive rank, with arbitrary
strictly positive masses. No normalization of the masses is required. -/
theorem lewisPosition (hr : 0 < r) (A : Frame ι r) (hf : full A)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ B : Frame (Fin r) r, B.det ≠ 0 ∧
      ∀ j k, ∑ i, d i * ((A * B) i ⬝ᵥ (A * B) i) * (A * B) i j * (A * B) i k =
        if j = k then (r : ℝ) else 0 := by
  obtain ⟨B,hB,hM,hmax⟩ := maximize hr A hf d hd
  refine ⟨B,hB,fun j k => ?_⟩
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let δ : ℝ := if j = k then 1 else 0
  let F (t : ℝ) :=
    (B.det * (1 + t * δ))^4 / (moment ((A * B) * vary j k t) d)^r
  have hF (t : ℝ) : F t = ratio A d (B * vary j k t) := by
    unfold ratio
    rw [det_mul,vary_det,← Matrix.mul_assoc]
  have hlocal : IsLocalMax F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F t ≤ F 0
    rw [hF,hF,vary_zero,Matrix.mul_one]
    exact hmax _
  have hd₁ := ((((hasDerivAt_id' (0 : ℝ)).mul_const δ).const_add
    1).const_mul B.det).fun_pow 4
  have hd₂ := (vary_moment (A * B) d j k).fun_pow r
  have hz := hlocal.hasDerivAt_eq_zero (hd₁.fun_div hd₂ (by
    rw [vary_zero,Matrix.mul_one,hM]
    positivity))
  have hpow : ((r : ℝ)^2)^r = ((r : ℝ)^2)^(r-1) * (r : ℝ)^2 := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [div_eq_zero_iff] at hz
  simp only [vary_zero,Matrix.mul_one,hM] at hz
  have h0 := hz.resolve_right (by positivity)
  rw [hpow] at h0
  have he : (if j = k then (r : ℝ) else 0) = (r : ℝ) * δ := by
    unfold δ
    split <;> simp
  rw [he]
  apply mul_left_cancel₀ (show 4 * B.det^4 * (r : ℝ) * ((r : ℝ)^2)^(r-1) ≠ 0 by
    positivity)
  linear_combination -h0

theorem lewis (A : Frame ι 3) (hf : full A) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.det ≠ 0 ∧
      ∀ j k, ∑ i, d i * ((A * B) i ⬝ᵥ (A * B) i) * (A * B) i j * (A * B) i k =
        if j = k then 3 else 0 := by
  simpa only [Nat.cast_ofNat] using lewisPosition (by decide) A hf d hd

end RA18.Fourth

