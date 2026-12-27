module
public import RA18.SpinWaveTotals
@[expose] public section
/-! Positive total score implies the existence of a good triple. -/
open Finset
noncomputable section
namespace RA18.Fourth.Spin.Wave.System
set_option maxHeartbeats 2500000
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : System ι)

lemma cyclic (f : ι → ι → ι → ℝ) :
    D.total (fun i j k => f i j k + f j k i + f k i j) = 3 * D.total f := by
  have h : D.total (fun i j k => f k i j) = D.total f :=
    (D.rotate (fun i j k => f j k i)).trans (D.rotate f)
  have he := D.rotate f
  simp only [total,mul_add,sum_add_distrib] at h he ⊢
  linarith only [h,he]

def scores (t : ι → ℝ) :=
  D.total (fun i j k => score (D.p j k) (D.p k i) (D.p i j) (t i) (t j) (t k))

lemma expand (t : ι → ℝ) :
    D.scores t =
    D.total (fun i j k => D.p j k * D.p k i * D.p i j) +
    9/125*D.total (fun _ _ _ => 1) -
    3/20*D.total (fun i j _ => err (D.p i j)) -
    33*D.total (fun i j _ => (err (D.p i j))^2) -
    12/5*D.total (fun i _ _ => (t i)^2) -
    3/10*D.total (fun i _ _ => t i) := by
  have eq (f : ι → ι → ι → ℝ) : D.total f = (1/3) *
      D.total (fun i j k => f i j k + f j k i + f k i j) := by rw [D.cyclic]; ring
  rw [eq (fun i j _ => err (D.p i j)),eq (fun i j _ => (err (D.p i j))^2),
    eq (fun i _ _ => (t i)^2),eq (fun i _ _ => t i)]
  simp only [scores,total,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  unfold score
  ring

lemma second (t : ι → ℝ) :
    D.total (fun i _ _ => (t i)^2) ≤ 52 * ∑ i, D.m i * (t i)^2 := by
  rw [D.marginal_one (fun i => (t i)^2),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : 45-D.spread-12*D.v i+2*(D.v i)^2 ≤ 52 := by
    obtain ⟨a,b⟩ := abs_le.mp (D.vsup i)
    nlinarith only [a,b,D.spread_nn]
  rw [mul_comm 52]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (D.mp i).le (sq_nonneg _))

lemma first (t : ι → ℝ) (ht : ∑ i, D.m i * t i ≤ 0) (hs : D.spread ≤ 45) :
    D.total (fun i _ _ => t i) ≤ 32*D.spread + 3*∑ i, D.m i*(t i)^2 := by
  rw [D.marginal_one t]
  apply le_trans _ (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hs) ht))
  simp only [spread,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h : t i * (-12*D.v i+2*(D.v i)^2) ≤ 16*(D.v i)^2+3*(t i)^2 := by
    have hw : |-12+2*D.v i| ≤ 13 := by
      obtain ⟨a,b⟩ := abs_le.mp (D.vsup i)
      rw [abs_le]; constructor <;> linarith
    have he := mul_le_mul_of_nonneg_right hw (abs_nonneg (t i * D.v i))
    rw [← abs_mul] at he
    have hh := (le_abs_self _).trans he
    rcases le_total 0 (t i * D.v i) with h|h
    · rw [abs_of_nonneg h] at hh
      linarith only [hh,sq_nonneg (32*D.v i-13*t i),sq_nonneg (t i)]
    rw [abs_of_nonpos h] at hh
    linarith only [hh,sq_nonneg (32*D.v i+13*t i),sq_nonneg (t i)]
  linarith only [mul_le_mul_of_nonneg_left h (D.mp i).le,
    mul_le_mul_of_nonneg_right (D.hi i) (sq_nonneg (D.v i))]

lemma positive (t : ι → ℝ) (ht : ∑ i, D.m i*t i ≤ 0) (q V : ℝ)
    (hsq : ∑ i, D.m i*(t i)^2 ≤ 10*q)
    (he : 16/25*D.spread + D.edges (fun i j => (err (D.p i j))^2) = V)
    (h : V+6*q < 3/25) : 0 < D.scores t := by
  have hq : 0 ≤ q := by
    have hh : 0 ≤ ∑ i, D.m i*(t i)^2 :=
      sum_nonneg fun i _ => mul_nonneg (D.mp i).le (sq_nonneg _)
    linarith only [hh,hsq]
  have hs : D.spread ≤ 45 := by
    have hh : 0 ≤ D.edges (fun i j => (err (D.p i j))^2) :=
      sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (D.mp i).le (D.mp j).le) (sq_nonneg _)
    linarith only [hh,he,h,hq]
  rw [D.expand,D.product,D.count,D.error_sum]
  obtain ⟨a,b⟩ := abs_le.mp D.cube_bound
  linarith only [D.spread_nn,a,b,hq,hsq,he,h,D.first t ht hs,D.second t,D.error_square]

theorem choose (t : ι → ℝ) (ht : ∑ i, D.m i*t i ≤ 0) (q V : ℝ)
    (hsq : ∑ i, D.m i*(t i)^2 ≤ 10*q)
    (he : 16/25*D.spread + D.edges (fun i j => (err (D.p i j))^2) = V)
    (h : V+6*q < 3/25) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      0 < score (D.p j k) (D.p k i) (D.p i j) (t i) (t j) (t k) := by
  by_contra! hn
  apply (D.positive t ht q V hsq he h).not_ge
  refine sum_nonpos fun i _ => sum_nonpos fun j hj => sum_nonpos fun k hk => ?_
  have h1 := (mem_erase.mp hj).1
  obtain ⟨h2,h3⟩ := mem_erase.mp hk
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (D.mp i).le (D.mp j).le) (D.mp k).le)
    (hn i j k h1.symm (mem_erase.mp h3).1.symm h2.symm)

#print axioms choose
end RA18.Fourth.Spin.Wave.System
