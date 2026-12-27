module
public import RA18.SpinWaveTriangle
@[expose] public section
/-! Marginals of the ordered distinct triples of a six-line frame. -/
open Finset
noncomputable section
namespace RA18.Fourth.Spin.Wave
set_option maxHeartbeats 2000000

structure System (ι : Type) [Fintype ι] where
  m : ι → ℝ
  p : ι → ι → ℝ
  six : Fintype.card ι = 6
  weights : ∑ i, m i = 9
  lo : ∀ i, 1 ≤ m i
  hi : ∀ i, m i ≤ 2
  symm : ∀ i j, p i j = p j i
  unit : ∀ i, p i i = 1
  cross : ∀ i j, ∑ k, m k * p i k * p j k = 3 * p i j

namespace System
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : System ι)

def v (i : ι) := D.m i - 3/2
def spread := ∑ i, (D.v i)^2
def cube := ∑ i, (D.v i)^3
def edges (f : ι → ι → ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, D.m i * D.m j * f i j
def total (f : ι → ι → ι → ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
    D.m i * D.m j * D.m k * f i j k

omit [DecidableEq ι] in
lemma mp (i : ι) : 0 < D.m i := lt_of_lt_of_le (by norm_num) (D.lo i)

omit [DecidableEq ι] in
lemma zero : ∑ i, D.v i = 0 := by
  simp [v,sum_sub_distrib,D.weights,D.six]
  norm_num

omit [DecidableEq ι] in
lemma squares : ∑ i, (D.m i)^2 = D.spread + 27/2 := by
  have h (i : ι) : (D.v i)^2 = (D.m i)^2 - 3*D.m i + 9/4 := by unfold v; ring
  unfold spread
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,D.weights,sum_const,card_univ,
    D.six,nsmul_eq_mul]
  norm_num
  ring

omit [DecidableEq ι] in
lemma vsup (i : ι) : |D.v i| ≤ 1/2 := by
  rw [abs_le]
  unfold v
  constructor <;> linarith only [D.lo i,D.hi i]

omit [DecidableEq ι] in
lemma spread_nn : 0 ≤ D.spread := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma cube_bound : |D.cube| ≤ D.spread/2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  unfold spread
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left (D.vsup i) (sq_nonneg (D.v i))]

omit [Fintype ι] in
private lemma erase_zero (s : Finset ι) (i : ι) (f : ι → ℝ) :
    ∑ j ∈ s.erase i, f j = ∑ j ∈ s, if i = j then 0 else f j := by
  have h : s.erase i = s.filter (fun j => i ≠ j) := by
    ext j; simp [ne_comm,and_comm]
  rw [h,sum_filter]
  simp

omit [Fintype ι] in
private lemma push (i j : ι) (s : Finset ι) (f : ι → ℝ) :
    (if i = j then 0 else ∑ k ∈ s, f k) = ∑ k ∈ s, if i = j then 0 else f k := by
  by_cases h : i = j <;> simp [h]

lemma rotate (f : ι → ι → ι → ℝ) :
    D.total (fun i j k => f j k i) = D.total f := by
  simp only [total,erase_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [push]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> grind

lemma swap (f : ι → ι → ℝ) : D.edges (fun i j => f j i) = D.edges f := by
  simp only [edges,erase_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]
  ring

lemma marginal (f : ι → ι → ι → ℝ) (g : ι → ι → ℝ)
    (h : ∀ i j, i ≠ j → ∑ k ∈ (univ.erase i).erase j, D.m k * f i j k = g i j) :
    D.total f = D.edges g := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [← h i j (mem_erase.mp hj).1.symm,mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma marginal_two (f : ι → ι → ℝ) :
    D.total (fun i j _ => f i j) = D.edges (fun i j => (9-D.m i-D.m j)*f i j) := by
  apply marginal
  intro i j h
  rw [← sum_mul,sum_erase_eq_sub (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    sum_erase_eq_sub (mem_univ _),D.weights]

lemma marginal_one (f : ι → ℝ) :
    D.total (fun i _ _ => f i) =
      ∑ i, D.m i * f i * (45-D.spread-12*D.v i+2*(D.v i)^2) := by
  rw [D.marginal_two (fun i _ => f i)]
  refine sum_congr rfl fun i _ => ?_
  have e (j : ι) : D.m i * D.m j * ((9-D.m i-D.m j)*f i) =
      D.m i*f i*((9-D.m i)*D.m j-(D.m j)^2) := by ring
  simp only [e,← mul_sum,sum_sub_distrib,sum_erase_eq_sub (mem_univ i),D.weights,D.squares]
  unfold v
  ring

lemma count :
    D.total (fun _ _ _ => 1) = 405 - 18*D.spread + 2*D.cube := by
  rw [D.marginal_one (fun _ => 1)]
  have e (i : ι) : D.m i*1*(45-D.spread-12*D.v i+2*(D.v i)^2) =
      (45-D.spread)*D.m i - 18*D.v i - 9*(D.v i)^2 + 2*(D.v i)^3 := by unfold v; ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,D.weights,D.zero]
  unfold spread cube
  ring

lemma centered (f : ι → ι → ℝ) (hs : ∀ i j, f i j = f j i) (a : ℝ) :
    D.edges (fun i j => (a-D.m i-D.m j)*f i j) =
      ∑ i, D.m i * (a-2*D.m i) * ∑ j ∈ univ.erase i, D.m j*f i j := by
  have e := D.swap (fun i j => D.m i*f i j)
  unfold edges at e ⊢
  have eq (i j : ι) : D.m i * D.m j * (D.m j * f j i) =
      D.m i * D.m j * (D.m j * f i j) := by rw [hs j i]
  simp only [eq] at e
  rw [← sub_eq_zero,←sub_eq_zero.mpr e.symm]
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma corr_row (i : ι) :
    ∑ j ∈ univ.erase i, D.m j * (D.p i j)^2 = 3-D.m i := by
  have e := D.cross i i
  simp only [mul_assoc,←sq,D.unit] at e
  rw [sum_erase_eq_sub (mem_univ _),e,D.unit]
  ring

lemma product :
    D.total (fun i j k => D.p j k * D.p k i * D.p i j) = 2*D.cube := by
  have h : D.total (fun i j k => D.p j k * D.p k i * D.p i j) =
      D.edges (fun i j => (3-D.m i-D.m j)*(D.p i j)^2) := by
    apply marginal
    intro i j h
    have e (k : ι) : D.m k * (D.p j k * D.p k i * D.p i j) =
        (D.m k * D.p i k * D.p j k) * D.p i j := by rw [D.symm k i]; ring
    simp only [e,← sum_mul]
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
      sum_erase_eq_sub (mem_univ _),D.cross,D.unit,D.unit,D.symm j i]
    ring
  rw [h,D.centered (fun i j => (D.p i j)^2) (fun i j => by rw [D.symm i j])]
  have e (i : ι) : D.m i * (3-2*D.m i) * (3-D.m i) = 2*(D.v i)^3-9/2*D.v i := by
    unfold v; ring
  simp only [D.corr_row,e,sum_sub_distrib,← mul_sum,D.zero,cube]
  ring

lemma error_sum :
    D.total (fun i j _ => err (D.p i j)) = -12/5*D.spread + 8/5*D.cube := by
  have E (i : ι) : ∑ j ∈ univ.erase i, D.m j * err (D.p i j) = -4/5*D.v i := by
    simp only [err,mul_sub,sum_sub_distrib,D.corr_row,← sum_mul]
    simp only [sum_erase_eq_sub (mem_univ i),D.weights,v]
    ring
  rw [D.marginal_two (fun i j => err (D.p i j)),
    D.centered (fun i j => err (D.p i j)) (fun i j => by rw [D.symm i j])]
  have e (i : ι) : D.m i*(9-2*D.m i)*(-4/5*D.v i) =
      -36/5*D.v i - 12/5*(D.v i)^2 + 8/5*(D.v i)^3 := by unfold v; ring
  simp only [E,e,sum_add_distrib,sum_sub_distrib,← mul_sum,D.zero,spread,cube]
  ring

lemma error_square :
    D.total (fun i j _ => (err (D.p i j))^2) ≤ 7*D.edges (fun i j => (err (D.p i j))^2) := by
  rw [D.marginal_two (fun i j => (err (D.p i j))^2)]
  simp only [edges,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_right
    (show 9-D.m i-D.m j ≤ 7 by linarith only [D.lo i,D.lo j])
    (mul_nonneg (mul_nonneg (D.mp i).le (D.mp j).le) (sq_nonneg (err (D.p i j))))]

end System
end RA18.Fourth.Spin.Wave
