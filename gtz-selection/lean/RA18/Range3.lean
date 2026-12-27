module
public import Mathlib
@[expose] public section

/-! Scalar estimates for a hypothetical bad weighted projection on six rows. -/
open Finset
noncomputable section
namespace RA18.Three

abbrev Ix := Fin 6
def tangent (a : ℝ) := 0.29243+0.603*a

lemma tangent_upper (a : ℝ) : 2*a*(1-a) ≤ tangent a*(0.22+3*a) := by
  unfold tangent
  nlinarith only [sq_nonneg (a-0.12996),sq_nonneg (a-0.13),sq_nonneg (a-0.12990),sq_nonneg (a-0.1301)]

lemma near_mean {a x : ℝ} (h : x*(0.22+3*a) < 2*a*(1-a))
    (ha : 0 < a) (hg : tangent a - x ≤ 0.00492) :
    0.103 < a ∧ a < 0.161 ∧ 0.349 < x ∧ x < 0.39 ∧
    0.45 < a+x ∧ a+x < 0.552 := by
  have hh : (tangent a-0.00492)*(0.22+3*a) < 2*a*(1-a) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h
  have hx := lt_of_mul_lt_mul_right (h.trans_le (tangent_upper a))
    (by positivity : 0 ≤ 0.22+3*a)
  unfold tangent at *
  have h1 : 0.103 < a := by nlinarith only [hh,sq_nonneg (a-0.103)]
  have h2 : a < 0.161 := by nlinarith only [hh,sq_nonneg (a-0.161)]
  exact ⟨h1,h2,by linarith,by linarith,by linarith,by linarith⟩

structure Near (w x : Ix → ℝ) : Prop where
  sumw : ∑ i, w i = 0.78
  sumx : ∑ i, x i = 2.22
  pos : ∀ i, 0 < w i
  cut : ∀ i, x i*(0.22+3*w i) < 2*w i*(1-w i)

variable {w x : Ix → ℝ}

lemma Near.slack (h : Near w x) (i : Ix) : 0 ≤ tangent (w i)-x i := by
  have h1 := h.pos i
  exact sub_nonneg.mpr (le_of_mul_le_mul_right ((h.cut i).le.trans (tangent_upper _))
    (by positivity))

lemma Near.total (h : Near w x) : ∑ i, (tangent (w i)-x i) = 0.00492 := by
  unfold tangent
  rw [sum_sub_distrib,sum_add_distrib,sum_const,← mul_sum,h.sumw,h.sumx]
  norm_num [Ix]

lemma Near.bounds (h : Near w x) (i : Ix) :
    0.103 < w i ∧ w i < 0.161 ∧ 0.349 < x i ∧ x i < 0.39 ∧
    0.45 < w i + x i ∧ w i + x i < 0.552 :=
  near_mean (h.cut i) (h.pos i) ((single_le_sum (fun j _ => h.slack j)
    (mem_univ i)).trans_eq h.total)

lemma Near.pair_slack (h : Near w x) {i j : Ix} (hij : i ≠ j) :
    (tangent (w i)-x i)+(tangent (w j)-x j) ≤ 0.00492 := by
  have h1 := sum_le_sum_of_subset_of_nonneg (s := {i,j}) (subset_univ _)
    (fun k _ _ => h.slack k)
  rw [sum_pair hij,h.total] at h1
  exact h1

lemma Near.offset (h : Near w x) (i : Ix) :
    w i*(1-w i)/x i ≤ (0.22+3*w i)/2 + 1.02*(tangent (w i)-x i) := by
  obtain ⟨_,ha,hx,_,_⟩ := h.bounds i
  rw [div_le_iff₀ (by linarith : 0 < x i)]
  have hl : 0.22+3*w i ≤ 2*1.02*x i := by linarith
  linarith only [tangent_upper (w i),mul_le_mul_of_nonneg_right hl (h.slack i)]

lemma Near.pair_bound (h : Near w x) {i j : Ix} (hij : i ≠ j) {y : ℝ}
    (hf : (0.22+2*(w i+w j))*(x i*x j-y^2) ≤
      x i*w j*(1-w j)+x j*w i*(1-w i)) :
    0.15*x i*x j ≤ y^2 := by
  obtain ⟨ha,_,hi,_,_⟩ := h.bounds i
  obtain ⟨hb,_,hj,_,_⟩ := h.bounds j
  have hxi : 0 < x i := by linarith
  have hxj : 0 < x j := by linarith
  have hc : 0 < 0.22+2*(w i+w j) := by linarith
  have hp : w i*(1-w i)/x i+w j*(1-w j)/x j ≤
      0.85*(0.22+2*(w i+w j)) := by
    linarith only [ha,hb,h.pair_slack hij,h.offset i,h.offset j]
  have he := mul_le_mul_of_nonneg_right hp (mul_pos hxi hxj).le
  rw [add_mul,← mul_assoc,div_mul_cancel₀ _ hxi.ne',mul_comm (x i) (x j),
    ← mul_assoc (_ / x j),div_mul_cancel₀ _ hxj.ne'] at he
  apply le_of_mul_le_mul_left _ hc
  linarith only [he,hf]

lemma reciprocal_line {a : ℝ} (h1 : 0.349 < a) (h2 : a < 0.39) :
    1/a^2 ≤ 22.3-40*a := by
  rw [div_le_iff₀ (sq_pos_of_pos (show 0 < a by linarith))]
  have h : 0 ≤ (a-0.349)*(0.39-a)*(40*a+7.26) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith only [h,h1,h2]

lemma Near.budget (h : Near w x) :
    ∑ i, 1/(x i)^2 ≤ 45 := by
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    reciprocal_line (h.bounds i).2.2.1 (h.bounds i).2.2.2.1)
  rw [sum_sub_distrib,sum_const,← mul_sum,h.sumx]
  norm_num [Ix]

end RA18.Three
