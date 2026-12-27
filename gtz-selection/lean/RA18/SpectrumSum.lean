module
public import RA18.Descent
public import RA18.SevenEighths
@[expose] public section
/-! Coefficients, positivity and the initial case of the rank induction. -/
open Matrix Finset Complex
noncomputable section
namespace RA18.Volume

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def profile (A : Frame ι r) (d : ι → ℝ) (z : ℂ) :=
  avg A (powersetCard r univ) (pmass A d) z

structure Laws (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : Prop where
  stable : ∀ (A : Frame ι r) (d : ι → ℝ), (∀ i, 0 < d i) → Hereditary r (pmass A d)
  marg : ∀ (A : Frame ι r) (d : ι → ℝ), isotropic A d → ∀ J : Finset ι,
    (∑ S ∈ powersetCard r (univ : Finset ι) with J ⊆ S, pmass A d S) =
      (∏ i ∈ J, d i) * (rowGram A J).det
  char : ∀ (A : Frame ι r) (S : Finset ι) (z : ℂ), S.card = r → sample A S z =
    ∑ j ∈ range (r+1), (-z)^(r-j) * ∑ J ∈ powersetCard j S, ((rowGram A J).det : ℂ)

lemma expanded (law : Laws ι r) (A : Frame ι r) (d : ι → ℝ) (ha : isotropic A d) (z : ℂ) :
    profile A d z = ∑ j ∈ range (r+1), (-z)^(r-j) * (coeff A d j:ℂ) := by
  have he (S : Finset ι) (hS : S ∈ powersetCard r (univ : Finset ι)) :
      (pmass A d S:ℂ) * sample A S z =
      ∑ j ∈ range (r+1), (-z)^(r-j) * ∑ J ∈ powersetCard j (univ : Finset ι),
        if J ⊆ S then (pmass A d S:ℂ) * ((rowGram A J).det:ℂ) else 0 := by
    rw [law.char A S z (mem_powersetCard.mp hS).2,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    have hflt : (powersetCard j (univ : Finset ι)).filter (· ⊆ S) = powersetCard j S := by
      ext T; simp [and_comm]
    rw [← Finset.sum_filter,hflt,← Finset.mul_sum]
    ring
  unfold profile avg
  rw [Finset.sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,coeff,ofReal_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro J _
  rw [← Finset.sum_filter,← Finset.sum_mul,← ofReal_sum,law.marg _ _ ha]
  simp only [sqmass,ofReal_mul,ofReal_pow]
  ring

lemma profile_real (law : Laws ι r) (A : Frame ι r) (d : ι → ℝ)
    (ha : isotropic A d) (x : ℝ) : profile A d x = (poly A d x:ℂ) := by
  simp only [expanded law A d ha,poly,ofReal_sum,ofReal_mul,ofReal_pow,ofReal_neg]

lemma supported (law : Laws ι r) (A : Frame ι r) (d : ι → ℝ) (ha : isotropic A d) :
    ∃ S ∈ powersetCard r univ, 0 < pmass A d S := by
  have hh := law.marg A d ha ∅
  simp at hh
  by_contra! hn
  have hx := sum_nonpos hn
  linarith

theorem poly_rooted (law : Laws ι r) (A : Frame ι r) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (z : ℂ) (hz : z.im ≠ 0) :
    ∑ j ∈ range (r+1), (-z)^(r-j) * (coeff A d j:ℂ) ≠ 0 := by
  rw [← expanded law A d ha]
  exact rooted _ _ _ (law.stable _ _ hd _ (supported law A d ha))
    (fun _ h => (mem_powersetCard.mp h).2) z hz

theorem poly_left (law : Laws ι r) (A : Frame ι r) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (x : ℝ) (hx : x ≤ 0) :
    0 < poly A d x := by
  obtain ⟨S,hS,hs⟩ := supported law A d ha
  have hn := pmass_nn A d (fun i => (hd i).le)
  have hs' (T : Finset ι) (ht : 0 < pmass A d T) : 0 < (sample A T x).re := by
    rcases hx.eq_or_lt with e|e
    · subst x
      rw [sample_real,ofReal_re,zero_smul,sub_zero]
      exact pos_of_mul_pos_right ht (prod_nonneg fun _ _ => (hd _).le)
    exact Fourth.sample_negative _ _ e
  rw [← ofReal_re (poly A d x),← profile_real law A d ha]
  simp only [profile,avg,Complex.re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  refine sum_pos' (fun T _ => ?_) ⟨S,hS,mul_pos hs (hs' S hs)⟩
  rcases (hn T).eq_or_lt with he|he
  · rw [← he,zero_mul]
  exact (mul_pos he (hs' T he)).le

omit [DecidableEq ι] in
theorem iso_full (A : Frame ι r) (d : ι → ℝ) (ha : isotropic A d) : full A := by
  intro x y h
  have hx := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M *ᵥ (x-y)) ha
  simp only [sum_mulVec,smul_mulVec,vecMulVec_mulVec,one_mulVec] at hx
  have he (i) : A i ⬝ᵥ (x-y) = 0 := by
    change (A *ᵥ (x-y)) i = 0
    rw [mulVec_sub,h,sub_self]; rfl
  simp_rw [he] at hx
  simpa [eq_comm,sub_eq_zero] using hx

omit [DecidableEq ι] in
theorem R_mul (A : Frame ι 3) (d : ι → ℝ) (B : Fourth.Mat) :
    Fourth.R (A*B) d = Bᵀ * Fourth.R A d * B := by
  rw [Fourth.R_sum,Fourth.R_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,Cubic.point,Cubic.point,mul_vecMulVec,vecMulVec_mul,
      mulVec_transpose]
  rfl

lemma profile_position (A : Frame ι 3) (d : ι → ℝ) (ha : isotropic A d)
    (B : Fourth.Mat) (x : ℝ) :
    Fourth.objective (Fourth.T (A * B) d) (Fourth.R (A * B) d) x =
    B.det^4 * (profile A d x).re := by
  have he : Fourth.R A d = 1 := by rw [Fourth.R_sum]; exact ha
  rw [← Fourth.average_det,profile,avg,re_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  have hh : realGram (A*B) S - x • Fourth.R (A * B) d =
      Bᵀ * (realGram A S - x • (1 : Fourth.Mat)) * B := by
    rw [Fourth.realGram_mul,R_mul,he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hh]
  simp only [mass,pmass,Fourth.realGram_mul,det_mul,det_transpose,sample_real,mul_re,
    ofReal_re,ofReal_im]
  ring

theorem base (law : Laws ι 3) (A : Frame ι 3) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1)
    (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 7/8) : 0 < poly A d x := by
  obtain ⟨B,_,hb⟩ := Fourth.lewis A (iso_full _ _ ha) d hd
  have h := Fourth.positive (A*B) d hd hs hb x hx hu
  rw [profile_position A d ha,profile_real law A d ha,ofReal_re] at h
  exact pos_of_mul_pos_right h (by positivity)

#print axioms base
end RA18.Volume
