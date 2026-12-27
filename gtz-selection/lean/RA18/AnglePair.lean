module
public import RA18.AngleFrame
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! A rank-two positive-block test for a symmetric matrix with a
negative part orthogonal to the two positive eigenvectors. -/
noncomputable section
open Matrix Finset Real
namespace RA18.Angle

variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ}

/-- The positive part of a diagonal entry, including zero for an
index which cannot lie in a positive definite principal block. -/
def good (x y : ι → ℝ) (N : Matrix ι ι ℝ) (i : ι) :=
  max (plane x y i i - N i i) 0

theorem Data.good_sum (h : Data x y N) :
    2 - N.trace ≤ ∑ i, good x y N i := by
  have he : (∑ i, plane x y i i) = 2 := by
    simp only [plane_apply,Finset.sum_add_distrib]
    change x ⬝ᵥ x + y ⬝ᵥ y = (2:ℝ)
    rw [h.x_norm,h.y_norm]
    norm_num
  rw [← he,trace,← Finset.sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

theorem Data.row_sum (h : Data x y N) (i : ι) :
    ∑ j, (plane x y i j - N i j)^2 ≤ plane x y i i + size N * N i i := by
  have he (j : ι) : (plane x y i j - N i j)^2 =
      (plane x y i j)^2 - 2 * (plane x y i j * N i j) + N i j ^ 2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h.cross,h.proj]
  linarith only [row_bound h.neg i]

theorem Data.good_cap (h : Data x y N) (ht : N.trace ≤ 1)
    (hall : ∀ i j, good x y N i * good x y N j ≤ (plane x y i j - N i j)^2)
    (i : ι) :
    good x y N i ≤ (1 + size N) / (2 - N.trace + size N) * plane x y i i := by
  have hs := size_nn N
  have hp : 0 < 2 - N.trace + size N := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have hb : 0 ≤ good x y N i := le_max_right _ _
  have hf : good x y N i * (2-N.trace) ≤ plane x y i i + size N * N i i := (mul_le_mul_of_nonneg_left h.good_sum hb).trans
    (by rw [Finset.mul_sum]; exact (sum_le_sum fun j _ => hall i j).trans (h.row_sum i))
  rcases le_total (N i i) (plane x y i i) with ha|ha
  · rw [good,max_eq_left (sub_nonneg.mpr ha)] at hf ⊢
    linarith only [hf]
  · rw [good,max_eq_right (sub_nonpos.mpr ha),zero_mul]
    rw [plane_apply,← sq,← sq]
    positivity

theorem Data.necessary (h : Data x y N) (ht : N.trace ≤ 1)
    (hall : ∀ i j, good x y N i * good x y N j ≤ (plane x y i j - N i j)^2) :
    let a := 1 - N.trace
    let s := size N
    4*a*(2+a+s) ≤ (1+s)*(1+a+s)^2 := by
  let s := size N
  let t := 2 - N.trace
  let c := (1+s)/(t+s)
  have hs : 0 ≤ s := size_nn N
  have hp : 0 < t + s := by unfold t; linarith
  have hc : 0 ≤ c := div_nonneg (by positivity) hp.le
  obtain ⟨r,θ,hr,hd,hP,hθ⟩ := h.polar
  have hq (i : ι) : good x y N i ≤ c * r i ^ 2 := by
    rw [hd]
    exact h.good_cap ht hall i
  have hh : 2*c*(t-c) ≤ (1+s)^2/2 := by
    have lowerStep : 2*c*(t-c) ≤
        ∑ i, ∑ j, sin (θ i - θ j)^2 * (good x y N i * good x y N j) := by
      refine le_trans ?_ (lower _ _ _ _ hr hq hθ)
      exact mul_le_mul_of_nonneg_left (sub_le_sub h.good_sum (le_refl c)) (by positivity)
    refine lowerStep.trans ?_
    apply le_trans _ (wave_upper r θ (plane x y) N hr hP h.neg (by simp [h.cross]))
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hall i j) (sq_nonneg _)
  have hz : 4*(t-1)*(t+1+s) ≤ (1+s)*(t+s)^2 := by
    have ht' := mul_le_mul_of_nonneg_left hh (sq_nonneg (t+s))
    unfold c at ht'
    field_simp at ht'
    linarith only [ht']
  unfold t at hz
  dsimp only
  change _ ≤ (1+s)*(_+s)^2
  linarith only [hz]

#print axioms Data.necessary
end RA18.Angle
