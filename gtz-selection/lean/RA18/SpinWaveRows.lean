module
public import RA18.SpinWaveScore
public import RA18.SpinBeyondGram
@[expose] public section
/-! The six-line system associated with a Lewis normalization. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Wave
open Sharp (square_total gram_energy gram_error)
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 2500000

def wt (A : Frame ι 3) (d : ι → ℝ) (i : ι) := d i*(A i ⬝ᵥ A i)^2
def len (v : J → ℝ) := Real.sqrt (v ⬝ᵥ v)
def cosine (v w : J → ℝ) := (v ⬝ᵥ w)/(len v * len w)
def errLen (v : J → ℝ) := 3/(v ⬝ᵥ v)-1

lemma len_sq (v : J → ℝ) : (len v)^2 = v ⬝ᵥ v := Real.sq_sqrt (self_nn _)

lemma cos_bound (v w : J → ℝ) (hv : 0 < len v) (hw : 0 < len w) :
    |cosine v w| ≤ 1 := by
  rw [cosine,abs_div,abs_of_pos (mul_pos hv hw),div_le_iff₀ (mul_pos hv hw),one_mul]
  have h : (v ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v)*(w ⬝ᵥ w) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ v w
  have e := mul_pos hv hw
  rw [← len_sq,← len_sq,← mul_pow] at h
  nlinarith only [h,e,sq_abs (v ⬝ᵥ w)]

lemma weight_bounds (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hb : Balanced A d) (h6 : Fintype.card ι = 6) (hv : var (T A d) ≤ 3/25)
    (i : ι) : 1 ≤ wt A d i ∧ wt A d i ≤ 2 := by
  classical
  let f := fun i j => if i = j then (4/5*d i*(A i ⬝ᵥ A i)^2 - 6/5)^2 else
      d i*d j*((A j ⬝ᵥ A i)^2 - (A i ⬝ᵥ A i)*(A j ⬝ᵥ A j)/5)^2
  have hn (i j : ι) : 0 ≤ f i j := by
    dsimp [f]
    split
    · exact sq_nonneg _
    · exact mul_nonneg (mul_nonneg (hd i).le (hd j).le) (sq_nonneg _)
  have he (i j : ι) : f i j ≤ 3/25 := calc
    _ ≤ ∑ k, f i k := single_le_sum (fun k _ => hn i k) (mem_univ j)
    _ ≤ ∑ l, ∑ k, f l k :=
      single_le_sum (fun l _ => sum_nonneg (fun k _ => hn l k)) (mem_univ i)
    _ ≤ _ := (gram_error A d hb h6).le.trans hv
  have H : (4/5*wt A d i-6/5)^2 ≤ 3/25 := by
    simpa [f,wt,mul_assoc] using he i i
  constructor <;> nlinarith only [H]

omit [Fintype ι] in
lemma len_pos (A : Frame ι 3) (d : ι → ℝ) (h : ∀ i, 1 ≤ wt A d i) (i : ι) :
    0 < len (A i) := by
  have hh := h i
  apply Real.sqrt_pos.mpr
  rcases (self_nn (A i)).eq_or_lt with a|a
  · norm_num [wt,← a] at hh
  exact a

private lemma cross (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (v w : J → ℝ) :
    ∑ i, d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ v) * (A i ⬝ᵥ w) = 3*(v ⬝ᵥ w) := by
  have h := gram_energy A d hb (v+w)
  simp only [dotProduct_add,add_dotProduct,dotProduct_comm w v,add_sq,mul_add,
    sum_add_distrib,gram_energy A d hb] at h
  have he (i : ι) : d i * (A i ⬝ᵥ A i) * (2 * (A i ⬝ᵥ v) * (A i ⬝ᵥ w)) =
      2 * (d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ v) * (A i ⬝ᵥ w)) := by ring
  simp_rw [he,← mul_sum] at h
  linarith only [h]

lemma normalize_cross (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d)
    (hl : ∀ i, 0 < len (A i)) (i j : ι) :
    ∑ k, wt A d k * cosine (A i) (A k) * cosine (A j) (A k) =
      3 * cosine (A i) (A j) := by
  apply mul_right_cancel₀ (mul_pos (hl i) (hl j)).ne'
  conv_rhs =>
    unfold cosine
    rw [mul_assoc,div_mul_cancel₀ _ (mul_pos (hl i) (hl j)).ne',← cross A d hb]
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  unfold wt cosine
  rw [dotProduct_comm (A i) (A k),dotProduct_comm (A j) (A k),← len_sq]
  have ha := hl i
  have hc := hl j
  have hk := hl k
  field_simp

def toSystem (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d)
    (h6 : Fintype.card ι = 6) (hm : ∀ i, 1 ≤ wt A d i ∧ wt A d i ≤ 2) :
    System ι where
  m := wt A d
  p i j := cosine (A i) (A j)
  six := h6
  weights := square_total A d hb
  lo i := (hm i).1
  hi i := (hm i).2
  symm i j := by rw [cosine,cosine,dotProduct_comm,mul_comm]
  unit i := by
    rw [cosine,← sq,← len_sq]
    exact div_self (sq_pos_of_pos (len_pos A d (fun i => (hm i).1) i)).ne'
  cross := normalize_cross A d hb (len_pos A d fun i => (hm i).1)

private lemma edge (v w : J → ℝ) (hv : 0 < len v) (hw : 0 < len w) (a b : ℝ) :
    (a*(v ⬝ᵥ v)^2)*(b*(w ⬝ᵥ w)^2)*(err (cosine v w))^2 =
    a*b*((w ⬝ᵥ v)^2 - (v ⬝ᵥ v)*(w ⬝ᵥ w)/5)^2 := by
  unfold err cosine
  rw [←len_sq,←len_sq,dotProduct_comm w v]
  field_simp

lemma split_error [DecidableEq ι] (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d)
    (h6 : Fintype.card ι = 6) (hm : ∀ i, 1 ≤ wt A d i ∧ wt A d i ≤ 2) :
    let D := toSystem A d hb h6 hm
    16/25*D.spread + D.edges (fun i j => (err (D.p i j))^2) = var (T A d) := by
  have h := len_pos A d (fun i => (hm i).1)
  rw [← gram_error A d hb h6]
  simp only [System.spread,System.edges,mul_sum,← sum_add_distrib,System.v,toSystem,wt]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [ite_true]
  congr 1
  · ring
  exact sum_congr rfl fun j hj => by
    rw [ite_eq_right (mem_erase.mp hj).1.symm]
    exact edge _ _ (h i) (h j) _ _

lemma moments (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (hm : ∀ i, 1 ≤ wt A d i) (hx : 1 - xx (R A d) ≤ 1/50) :
    (∑ i, wt A d i * errLen (A i) ≤ 0) ∧
    (∑ i, wt A d i * (errLen (A i))^2 ≤ 10*(1-xx (R A d))) := by
  have ht : (R A d).trace = ∑ i, d i * (A i ⬝ᵥ A i) := by
    simp only [R,trace,diag_apply,of_apply,dotProduct,mul_sum,mul_assoc]
    rw [sum_comm]
  have ha : 0 ≤ (R A d).trace := by
    rw [ht]
    exact sum_nonneg fun i _ => mul_nonneg (hd i).le (self_nn _)
  have he (i) : 0 < (A i ⬝ᵥ A i) := by
    rw [← len_sq]
    exact sq_pos_of_pos (len_pos A d hm i)
  have h₁ (i : ι) : wt A d i * errLen (A i) =
      3*(d i*(A i ⬝ᵥ A i))-wt A d i := by
    have h := he i
    unfold wt errLen
    field_simp
  have h₂ (i : ι) : wt A d i * (errLen (A i))^2 =
      9*d i - 6*(d i*(A i ⬝ᵥ A i)) + wt A d i := by
    have h := he i
    unfold wt errLen
    field_simp
    ring
  have hw : ∑ i, wt A d i = 9 := square_total A d hb
  have hu := (bounds A d hd hs hb).xhi
  simp only [h₁,h₂,sum_add_distrib,sum_sub_distrib,← mul_sum,← ht,hs,hw]
  unfold xx mean at hx hu ⊢
  have hr : (R A d).trace ≤ 3 := by nlinarith only [hu]
  have hl : 12/5 ≤ (R A d).trace := by nlinarith only [ha,hx]
  constructor
  · linarith only [hr]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]

lemma deviation (A : Frame ι 3) (d : ι → ℝ)
    (hm : ∀ i, 1 ≤ wt A d i)
    (ht : ∑ i, wt A d i*(errLen (A i))^2 ≤ 10*(1-xx (R A d)))
    (hx : 1-xx (R A d) ≤ 1/50) (i : ι) : |errLen (A i)| ≤ 1/2 := by
  have hp (k : ι) : 0 ≤ wt A d k*(errLen (A k))^2 :=
    mul_nonneg (by linarith only [hm k]) (sq_nonneg _)
  have he := (single_le_sum (fun k _ => hp k) (mem_univ i)).trans ht
  nlinarith only [he,mul_le_mul_of_nonneg_right (hm i) (sq_nonneg (errLen (A i))),
    hx,sq_abs (errLen (A i))]

lemma good_triple (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (h : var (T A d)+6*(1-xx (R A d)) < 3/25) :
    (∀ i, 0 < len (A i)) ∧ (∀ i, |errLen (A i)| ≤ 1/2) ∧
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      0 < score (cosine (A j) (A k)) (cosine (A k) (A i)) (cosine (A i) (A j))
        (errLen (A i)) (errLen (A j)) (errLen (A k)) := by
  classical
  have hx : 1-xx (R A d) ≤ 1/50 := by
    linarith only [h,var_nonneg _ (T_normal A d hb)]
  have hv : var (T A d) ≤ 3/25 := by
    linarith only [h,(bounds A d hd hs hb).xhi]
  have hw := weight_bounds A d hd hb h6 hv
  have hm := fun i => (hw i).1
  obtain ⟨ha,hb'⟩ := moments A d hd hs hb hm hx
  exact ⟨len_pos A d hm,deviation A d hm hb' hx,
    (toSystem A d hb h6 hw).choose (fun i => errLen (A i)) ha _ _ hb'
      (split_error A d hb h6 hw) h⟩

#print axioms good_triple

end RA18.Fourth.Spin.Wave
