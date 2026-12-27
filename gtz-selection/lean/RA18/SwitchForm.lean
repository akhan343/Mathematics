module
public import RA18.ProbeSpan
@[expose] public section
/-! Write the comparisons in coordinates adapted to one reference set.
The reference rows need not be independent. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

namespace Switch
variable {T U : Finset (Fin n)}

def Valid (w : Fin n → ℝ) := ∀ i, 0 < w i ∧ w i < 1

def factor (T : Finset (Fin n)) (w : Fin n → ℝ) (i : Fin n) :=
  Real.sqrt (if i ∈ T then 1-w i else w i)

def chart (T : Finset (Fin n)) (w : Fin n → ℝ) (A : Frame (Fin n) r) :=
  Matrix.of fun i j => factor T w i * A i j

def restore (T : Finset (Fin n)) (w : Fin n → ℝ) (B : Frame (Fin n) r) :=
  Matrix.of fun i j => B i j / factor T w i

lemma factor_pos (hw : Valid w) (T : Finset (Fin n)) (i) : 0 < factor T w i := by
  unfold factor
  rw [Real.sqrt_pos]
  split
  · exact sub_pos.mpr (hw i).2
  · exact (hw i).1

lemma chart_restore (hw : Valid w) (T : Finset (Fin n)) (A : Frame (Fin n) r) :
    chart T w (restore T w A) = A := by
  ext i j
  exact mul_div_cancel₀ _ (factor_pos hw T i).ne'

lemma restore_chart (hw : Valid w) (T : Finset (Fin n)) (A : Frame (Fin n) r) :
    restore T w (chart T w A) = A := by
  ext i j
  exact mul_div_cancel_left₀ _ (factor_pos hw T i).ne'

def sign (T : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ T then 1 else -1
def balance (T : Finset (Fin n)) (u : Fin n → ℝ) := ∑ i, sign T i * (u i)^2
def score (T U : Finset (Fin n)) (w u : Fin n → ℝ) :=
  balance T u + (∑ i ∈ U \ T, (u i)^2 / w i) -
    ∑ i ∈ T \ U, (u i)^2 / (1-w i)

lemma score_self (T : Finset (Fin n)) (w u : Fin n → ℝ) :
    score T T w u = balance T u := by simp [score]

lemma scaled_mul (T : Finset (Fin n)) (w : Fin n → ℝ) (A : Frame (Fin n) r)
    (x : Fin r → ℝ) (i) :
    (chart T w A *ᵥ x) i = factor T w i * (A *ᵥ x) i := by
  simp only [mulVec,dotProduct,chart,of_apply,mul_sum,mul_assoc]

lemma score_chart (hw : Valid w) (T U : Finset (Fin n)) (A : Frame (Fin n) r)
    (x : Fin r → ℝ) :
    score T U w (chart T w A *ᵥ x) = sample A U x - cost A w x := by
  have hs (s : Finset (Fin n)) (f : Fin n → ℝ) :
      ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
    rw [← sum_filter]
    congr 1
    ext; simp
  unfold score balance sample cost
  rw [hs (U \ T),hs (T \ U),hs U,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hw0 := (hw i).1
  have hw1 := sub_pos.mpr (hw i).2
  rw [scaled_mul]
  by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ U <;>
    simp [sign,h1,h2,factor,mul_pow,Real.sq_sqrt,hw0.le,hw1.le] <;>
    field_simp <;> ring

lemma score_restore (hw : Valid w) (T U : Finset (Fin n)) (B : Frame (Fin n) r)
    (x : Fin r → ℝ) :
    score T U w (B *ᵥ x) = sample (restore T w B) U x - cost (restore T w B) w x := by
  simpa only [chart_restore hw] using score_chart hw T U (restore T w B) x

lemma inactive (hw : Valid w) (b : Fin n → ℝ) (hb : balance T b ≤ 0)
    (hu : 0 ≤ score T U w b) (hh : ∀ i ∈ U \ T, b i = 0) :
    ∀ v : Fin n → ℝ, score T U v b = 0 := by
  have zero (v : Fin n → ℝ) : ∑ i ∈ U \ T, (b i)^2 / v i = 0 :=
    sum_eq_zero fun i hi => by simp [hh i hi]
  rw [score,zero,add_zero,sub_nonneg] at hu
  have h : ∀ i ∈ T \ U, 0 ≤ (b i)^2 / (1-w i) :=
    fun i _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hw i).2.le)
  have he := le_antisymm (hu.trans hb) (sum_nonneg h)
  have h0 (i) (hi : i ∈ T \ U) : b i = 0 := by
    have hx := (sum_eq_zero_iff_of_nonneg h).mp he i hi
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (sub_pos.mpr (hw i).2).ne')
  intro v
  have hz : balance T b = 0 := le_antisymm hb (he.symm.trans_le hu)
  rw [score,hz,zero,zero_add,zero_sub,neg_eq_zero]
  exact sum_eq_zero fun i hi => by simp [h0 i hi]

lemma active_anchor (h : full A) (hw : Valid w)
    {x : Fin r → ℝ} (hx : x ≠ 0) (hb : balance T (chart T w A *ᵥ x) ≤ 0) :
    ∃ i, i ∉ T ∧ (chart T w A *ᵥ x) i ≠ 0 := by
  by_contra! hn
  have hs : balance T (chart T w A *ᵥ x) = (chart T w A *ᵥ x) ⬝ᵥ (chart T w A *ᵥ x) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · simp [sign,hi,sq]
    simp [hn i hi]
  rw [hs] at hb
  have hh := dotProduct_self_eq_zero.mp (le_antisymm hb (self_nn _))
  apply hx
  apply h
  rw [mulVec_zero]
  ext i
  exact (mul_eq_zero.mp ((scaled_mul T w A x i).symm.trans (congrFun hh i))).resolve_left
    (factor_pos hw _ i).ne'

end Switch
end RA18.Contact
