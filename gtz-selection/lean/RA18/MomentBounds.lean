module
public import RA18.FourthDefs
public import RA18.MomentMac
@[expose] public section
/-!
Bounds for the second and fourth moments in Lewis position.
The centered operator K is the Gram matrix of the residuals after
projection away from the scalar statistic ‖u‖²/3.
-/
open Matrix Finset
noncomputable section
namespace RA18.Fourth

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma cs (x y : κ → ℝ) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

private lemma weighted_cs (d f g : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ i, d i * f i * g i)^2 ≤ (∑ i, d i * (f i)^2) * (∑ i, d i * (g i)^2) := by
  let h (a : ι → ℝ) (i : ι) := Real.sqrt (d i) * a i
  have he (a b : ι → ℝ) : h a ⬝ᵥ h b = ∑ i, d i * a i * b i := by
    refine sum_congr rfl fun i _ => ?_
    unfold h
    calc
    _ = (Real.sqrt (d i))^2 * a i * b i := by ring
    _ = _ := by rw [Real.sq_sqrt (hd i).le]
  simpa only [he, sq, mul_assoc] using cs (h f) (h g)

private lemma outer_apply (V : ι → κ → ℝ) (d : ι → ℝ) (x y : κ → ℝ) :
    x ⬝ᵥ (Matrix.of (fun j k => ∑ i, d i * V i j * V i k) *ᵥ y) =
      ∑ i, d i * (V i ⬝ᵥ x) * (V i ⬝ᵥ y) := by
  have aux (j : κ) :
      ∑ k, (∑ i, d i * V i j * V i k) * y k = ∑ i, d i * V i j * (V i ⬝ᵥ y) := by
    simp only [dotProduct,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  change (∑ j, x j * ∑ k, (∑ i, d i * V i j * V i k) * y k) = _
  simp only [aux]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change _ = d i * (∑ j, V i j * x j) * (V i ⬝ᵥ y)
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma R_symm (A : Frame ι 3) (d : ι → ℝ) : (R A d).IsSymm := by
  ext j k
  simp only [R,transpose_apply,of_apply]
  exact sum_congr rfl (fun i _ => by ring)

private lemma R_psd (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (R A d).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun y => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact R_symm A d
  · rw [star_trivial]
    change 0 ≤ y ⬝ᵥ (Matrix.of (fun j k => ∑ i, d i * A i j * A i k) *ᵥ y)
    rw [outer_apply (fun i => A i) d y y]
    exact sum_nonneg fun i _ => by
      rw [mul_assoc]
      exact mul_nonneg (hd i).le (mul_self_nonneg _)

private lemma R_deviation (C : Mat) (hc : C.IsSymm) :
    xx C - usq C / 6 = (C.trace ^ 2 - (C * C).trace) / 6 := by
  have h (i j : J) : C j i = C i j :=
    congrArg (fun A : Mat => A i j) hc
  norm_num [xx,usq,bvec,dev,mean,flat,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
    trace,Matrix.one_apply,Fin.sum_univ_three]
  rw [h 0 1,h 0 2,h 1 2]
  ring

private def radius (A : Frame ι 3) (i : ι) := (A i ⬝ᵥ A i)/3

private def res (A : Frame ι 3) (x : Vec) (i : ι) :=
  vv (A i) ⬝ᵥ x - radius A i * (E ⬝ᵥ x)

private lemma E_self : E ⬝ᵥ E = 3 := by
  norm_num [E, flat, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Fin.sum_univ_three]

private lemma vv_E (z : J → ℝ) : vv z ⬝ᵥ E = z ⬝ᵥ z := by
  simp [dotProduct,vv,E,flat,Fintype.sum_prod_type,Matrix.one_apply]

private lemma identity_flat (C : Mat) : flat C ⬝ᵥ E = C.trace := by
  simp [dotProduct,E,flat,Fintype.sum_prod_type,Matrix.one_apply,trace]

private lemma balanced_test (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (x : Vec) :
    ∑ i, d i * radius A i * (vv (A i) ⬝ᵥ x) = E ⬝ᵥ x := by
  simp only [dotProduct,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun jk _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul]
  congr 1
  obtain ⟨j,k⟩ := jk
  calc
    _ = (∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i k) / 3 := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      unfold vv radius
      ring
    _ = _ := by rw [hb]; simp [E,flat,Matrix.one_apply]; split <;> norm_num

private lemma mean_test (A : Frame ι 3) (d : ι → ℝ) (x : Vec) :
    ∑ i, d i * (vv (A i) ⬝ᵥ x) = flat (R A d) ⬝ᵥ x := by
  simp only [dotProduct,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun jk _ => ?_
  simp only [flat,R,of_apply,sum_mul,vv,mul_assoc]

private lemma radius_mean (A : Frame ι 3) (d : ι → ℝ) :
    ∑ i, d i * radius A i = mean (R A d) := by
  have h := mean_test A d E
  simp only [vv_E, identity_flat] at h
  unfold mean radius
  rw [← h,Finset.sum_div]
  simp only [mul_div_assoc]

private lemma radius_norm (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) :
    ∑ i, d i * (radius A i)^2 = 1 := by
  have h := balanced_test A d hb E
  simp only [vv_E,E_self] at h
  calc
  _ = (∑ i, d i * radius A i * (A i ⬝ᵥ A i)) / 3 := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold radius
    ring
  _ = _ := by rw [h]; norm_num

private lemma residual_perp (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (x : Vec) :
    ∑ i, d i * radius A i * res A x i = 0 := by
  calc
  _ = (∑ i, d i * radius A i * (vv (A i) ⬝ᵥ x)) -
      (∑ i, d i * (radius A i)^2) * (E ⬝ᵥ x) := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold res
    ring
  _ = _ := by rw [balanced_test A d hb, radius_norm A d hb]; ring

private lemma residual_mean (A : Frame ι 3) (d : ι → ℝ) (x : Vec) :
    ∑ i, d i * res A x i = bvec (R A d) ⬝ᵥ x := by
  have h : bvec (R A d) = flat (R A d) - mean (R A d) • E := by
    ext j
    rfl
  calc
  _ = (∑ i, d i * (vv (A i) ⬝ᵥ x)) - (∑ i, d i * radius A i) * (E ⬝ᵥ x) := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold res
    ring
  _ = _ := by rw [mean_test, radius_mean,h,sub_dotProduct,smul_dotProduct,smul_eq_mul]

private lemma K_raw (A : Frame ι 3) (d : ι → ℝ) (x y : Vec) :
    x ⬝ᵥ K A d *ᵥ y =
      (∑ i, d i * (vv (A i) ⬝ᵥ x) * (vv (A i) ⬝ᵥ y)) - (E ⬝ᵥ x) * (E ⬝ᵥ y) := by
  have he : sqr E *ᵥ y = (E ⬝ᵥ y) • E := by
    ext i
    change (∑ j, E i * E j * y j) = (∑ j, E j * y j) * E i
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [K,sub_mulVec,dotProduct_sub,he,dotProduct_smul,smul_eq_mul,dotProduct_comm x E]
  congr 1
  · exact outer_apply (fun i => vv (A i)) d x y
  · ring

private lemma K_res (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (x y : Vec) :
    x ⬝ᵥ K A d *ᵥ y = ∑ i, d i * res A x i * res A y i := by
  rw [K_raw]
  calc
  _ = (∑ i, d i * radius A i * res A y i) * (E ⬝ᵥ x) +
      (∑ i, d i * res A x i * res A y i) := by
    rw [← balanced_test A d hb x, sum_mul, ← sum_sub_distrib]
    rw [balanced_test A d hb x, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold res
    ring
  _ = _ := by rw [residual_perp A d hb]; ring

lemma K_nonneg (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hb : Balanced A d) (x : Vec) : 0 ≤ x ⬝ᵥ K A d *ᵥ x := by
  rw [K_res A d hb]
  exact sum_nonneg fun i _ => by rw [mul_assoc]; exact mul_nonneg (hd i).le (mul_self_nonneg _)

private def scalarRes (A : Frame ι 3) (d : ι → ℝ) (i : ι) :=
  1 - mean (R A d) * radius A i

private lemma scalar_norm (A : Frame ι 3) (d : ι → ℝ)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) :
    ∑ i, d i * (scalarRes A d i)^2 = 1 - xx (R A d) := by
  calc
  _ = (∑ i, d i) - (∑ i, d i * radius A i) * (2*mean (R A d)) +
      (∑ i, d i * (radius A i)^2) * (mean (R A d))^2 := by
    rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold scalarRes
    ring
  _ = _ := by rw [hs, radius_mean, radius_norm A d hb,xx]; ring

private lemma scalar_corr (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (x : Vec) :
    ∑ i, d i * scalarRes A d i * res A x i = bvec (R A d) ⬝ᵥ x := by
  calc
  _ = (∑ i, d i * res A x i) - (∑ i, d i * radius A i * res A x i) * mean (R A d) := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold scalarRes
    ring
  _ = _ := by rw [residual_mean, residual_perp A d hb]; ring

private lemma K_low (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (x : Vec) :
    (bvec (R A d) ⬝ᵥ x)^2 ≤ (1 - xx (R A d)) * (x ⬝ᵥ K A d *ᵥ x) := by
  have h := weighted_cs d (scalarRes A d) (res A x) hd
  rw [scalar_corr A d hb, scalar_norm A d hs hb] at h
  simpa only [K_res A d hb, sq,mul_assoc] using h


private lemma balanced_gram (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (z : J → ℝ) :
    ∑ i, d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ z)^2 = 3 * (z ⬝ᵥ z) := by
  have hmat :
      Matrix.of (fun j k => ∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i k) = (3 : ℝ) • (1 : Mat) := by
    ext j k
    simp only [of_apply, hb j k, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> norm_num
  have h := outer_apply (fun i => A i) (fun i => d i * (A i ⬝ᵥ A i)) z z
  rw [hmat, smul_mulVec, one_mulVec,dotProduct_smul,smul_eq_mul] at h
  simpa only [sq,mul_assoc] using h.symm

private lemma vv_cs (x : Vec) (z : J → ℝ) :
    (vv z ⬝ᵥ x)^2 ≤ (z ⬝ᵥ z) * ∑ j, (z ⬝ᵥ unflat x j)^2 := by
  have h : vv z ⬝ᵥ x = z ⬝ᵥ (fun j => z ⬝ᵥ unflat x j) := by
    simp [vv,dotProduct,Fintype.sum_prod_type,unflat,mul_sum,mul_assoc]
  rw [h]
  simpa only [sq,dotProduct] using cs z (fun j => z ⬝ᵥ unflat x j)

private lemma K_cap (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hb : Balanced A d) (x : Vec) : x ⬝ᵥ K A d *ᵥ x ≤ 3 * (x ⬝ᵥ x) := by
  rw [K_raw]
  apply (sub_le_self _ (mul_self_nonneg _)).trans
  calc
  _ ≤ ∑ i, ∑ j, d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ unflat x j)^2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum,mul_assoc,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (vv_cs x (A i)) (hd i).le
  _ = _ := by
    rw [sum_comm]
    simp_rw [balanced_gram A d hb]
    rw [← mul_sum]
    simp only [dotProduct, Fintype.sum_prod_type, unflat, of_apply]

private lemma K_sq (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hb : Balanced A d) (x : Vec) :
    (K A d *ᵥ x) ⬝ᵥ (K A d *ᵥ x) ≤ 3 * (x ⬝ᵥ K A d *ᵥ x) := by
  let y := K A d *ᵥ x
  have h : (y ⬝ᵥ K A d *ᵥ x)^2 ≤ (y ⬝ᵥ K A d *ᵥ y)*(x ⬝ᵥ K A d *ᵥ x) := by
    simpa only [K_res A d hb,sq,mul_assoc] using weighted_cs d (res A y) (res A x) hd
  have hu := h.trans (mul_le_mul_of_nonneg_right (K_cap A d hd hb y) (K_nonneg A d hd hb x))
  change y ⬝ᵥ y ≤ _
  by_cases hy : y = 0
  · rw [hy,zero_dotProduct]
    exact mul_nonneg (by norm_num) (K_nonneg A d hd hb x)
  apply le_of_mul_le_mul_left _ (self_pos hy)
  change (y ⬝ᵥ y)^2 ≤ 3 * (y ⬝ᵥ y) * (x ⬝ᵥ K A d *ᵥ x) at hu
  linarith only [hu]

private lemma trace_rows (P Y : Op) (hy : Y.IsSymm) :
    (P * Y * Y).trace = ∑ i, Y i ⬝ᵥ P *ᵥ Y i := by
  rw [trace_mul_comm]
  change (Y * (P * Y)).trace = _
  rw [← Matrix.mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  change ∑ j, (Y * P) i j * Y j i = _
  calc
    _ = (Y i ᵥ* P) ⬝ᵥ Y i := by
      refine sum_congr rfl fun j _ => ?_
      rw [show Y j i = Y i j from congrArg (fun W : Op => W i j) hy]
      rfl
    _ = _ := (dotProduct_mulVec _ _ _).symm


private theorem abstract_bounds (P : Op) (C : Mat) (hp : C.PosSemidef)
    (hx : xx C ≤ 1)
    (hn : ∀ x, 0 ≤ x ⬝ᵥ P *ᵥ x)
    (hl : ∀ x, (bvec C ⬝ᵥ x)^2 ≤ (1 - xx C) * (x ⬝ᵥ P *ᵥ x))
    (hu : ∀ x, x ⬝ᵥ P *ᵥ x ≤ 3 * (x ⬝ᵥ x))
    (hq : ∀ x, (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ 3 * (x ⬝ᵥ P *ᵥ x)) :
    Bounds P C := by
  have h0 : 0 ≤ usq C := self_nn _
  have h1 : 0 ≤ 1 - xx C := sub_nonneg.mpr hx
  have h2 : 0 ≤ mm C := div_nonneg h0 h1
  have he : mm C * (1 - xx C) = usq C := by
    by_cases h : 1 - xx C = 0
    · have hb := hl (bvec C)
      rw [h,zero_mul] at hb
      have hu0 : usq C = 0 := by
        change (usq C)^2 ≤ 0 at hb
        nlinarith only [hb]
      rw [h,hu0,mul_zero]
    exact div_mul_cancel₀ _ h
  refine ⟨sq_nonneg _, hx, h2, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h0.eq_or_lt with h | h
    · simp [ell,mm,← h]
    rw [ell,le_div_iff₀ h]
    have ht := mul_le_mul_of_nonneg_left (hl (bvec C)) h2
    rw [← mul_assoc,he] at ht
    apply le_of_mul_le_mul_right _ h
    unfold usq at *
    linarith only [ht]
  · rcases h0.eq_or_lt with h | h
    · norm_num [ell,← h]
    rw [ell,div_le_iff₀ h]
    exact hu _
  · rcases h0.eq_or_lt with h | h
    · simp [ell,enn,← h]
    rw [ell,enn,div_pow,div_le_div_iff₀ (sq_pos_of_pos h) h]
    have t := mul_le_mul_of_nonneg_right (cs (bvec C) (P *ᵥ bvec C)) h.le
    unfold usq at *
    linarith only [t]
  · rw [ell,enn,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hq _) h0
  · have hc : C.IsSymm := by
      have h := hp.1
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
      exact h
    rw [R_deviation C hc]
    exact (maclaurin hp).2
  · intro Y hy
    rw [trace_rows P Y hy]
    change mm C * ∑ i, (Y i ⬝ᵥ bvec C)*(Y i ⬝ᵥ bvec C) ≤ _
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have t := mul_le_mul_of_nonneg_left (hl (Y i)) h2
    rw [← mul_assoc, he,dotProduct_comm (bvec C),sq] at t
    exact t
  · intro Y hy
    rw [trace_rows P Y hy]
    exact sum_nonneg fun _ _ => hn _

private lemma scale_bvec (C : Mat) (t : ℝ) : bvec (t • C) = t • bvec C := by
  have h : mean (t • C) = t * mean C := by
    rw [mean,mean,trace_smul,smul_eq_mul]; ring
  rw [bvec,dev,h,mul_smul,← smul_sub]
  rfl

theorem scaled_bounds (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Bounds (K A d) (t • R A d) := by
  have hx : xx (t • R A d) = t^2 * xx (R A d) := by
    simp only [xx,mean,trace_smul,smul_eq_mul]
    ring
  have h1 : t^2 ≤ 1 := by nlinarith only [ht0,ht1]
  have h2 : xx (R A d) ≤ 1 := by
    have h : 0 ≤ 1 - xx (R A d) := by
      rw [← scalar_norm A d hs hb]
      exact sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _)
    linarith only [h]
  apply abstract_bounds _ _ ((R_psd A d hd).smul ht0) _ (K_nonneg A d hd hb) _
    (K_cap A d hd hb) (K_sq A d hd hb)
  · rw [hx]
    exact (mul_le_of_le_one_right (sq_nonneg t) h2).trans h1
  · intro x
    rw [scale_bvec,smul_dotProduct,smul_eq_mul,mul_pow,hx]
    apply (mul_le_mul_of_nonneg_left (K_low A d hd hs hb x) (sq_nonneg t)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) (K_nonneg A d hd hb x)

theorem bounds (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d) :
    Bounds (K A d) (R A d) := by
  simpa only [one_smul] using scaled_bounds A d hd hs hb 1 zero_le_one le_rfl

end RA18.Fourth
#print axioms RA18.Fourth.scaled_bounds
#print axioms RA18.Fourth.bounds
