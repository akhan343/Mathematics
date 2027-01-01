module

public import MF31.Form
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-!
# Balancing the determinant form

Minimize the sum of norms of the negative coordinates under equality of
all Gram entries. A two-coordinate isometry, followed by an elementary
quadratic upper bound on the change of this sum, forces each mixed moment
to vanish. The finite comparison avoids differentiation at zero entries.
-/
@[expose] public section
namespace MF31.Arc
noncomputable section

namespace Balancing

variable {ι : Type} [Fintype ι]

private theorem self (x : ℂ) : dot x x = ‖x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rfl

omit [Fintype ι] in
private theorem bounds {u w : ι → ℂ} (h : ∀ i, gram u w i i ≤ 0) (i : ι) :
    ‖u i‖ ≤ ‖w i‖ := by
  have hi := h i
  rw [gram, self, self] at hi
  exact le_of_sq_le_sq (sub_nonpos.mp hi) (norm_nonneg _)

/-- The initial tuple bounds the search inside a compact sublevel set. -/
private theorem minimum (u w : ι → ℂ) (h : ∀ i, gram u w i i ≤ 0) :
    ∃ a b : ι → ℂ, (∀ i j, gram a b i j = gram u w i j) ∧
      ∀ a' b' : ι → ℂ, (∀ i j, gram a' b' i j = gram a b i j) →
        ∑ i, ‖b i‖ ≤ ∑ i, ‖b' i‖ := by
  let E := (ι → ℂ) × (ι → ℂ)
  let L : E → ℝ := fun x => ∑ i, ‖x.2 i‖
  have hL : Continuous L := by
    unfold L E
    fun_prop
  let R := L (u, w)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let S := {x : E | (∀ i j, gram x.1 x.2 i j = gram u w i j) ∧ L x ≤ R}
  have closed : IsClosed S := by
    unfold S
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ (isClosed_le hL continuous_const)
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    unfold gram dot E
    fun_prop
  have compact : IsCompact S := by
    apply (isCompact_closedBall (0 : E) R).of_isClosed_subset closed
    intro x hx
    have hbx : ∀ i, ‖x.2 i‖ ≤ R := fun i =>
      (Finset.single_le_sum (f := fun j => ‖x.2 j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)).trans hx.2
    have hx' : ∀ i, gram x.1 x.2 i i ≤ 0 :=
      fun i => (hx.1 i i).trans_le (h i)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      pi_norm_le_iff_of_nonneg hR, pi_norm_le_iff_of_nonneg hR]
    exact ⟨fun i => (bounds hx' i).trans (hbx i), hbx⟩
  have ne : S.Nonempty := ⟨(u, w), fun _ _ => rfl, le_rfl⟩
  obtain ⟨x, hx, hm⟩ := compact.exists_isMinOn ne hL.continuousOn
  refine ⟨x.1, x.2, hx.1, ?_⟩
  intro a' b' hab
  rcases le_total (L (a', b')) R with hle | hle
  · exact hm (show (a', b') ∈ S from ⟨fun i j => (hab i j).trans (hx.1 i j), hle⟩)
  · exact hx.2.trans hle

private theorem move (x y e : ℂ) (he : ‖e‖ = 1) (r s : ℝ) :
    dot (x + r • e) (y + s • e) =
      dot x y + s * dot x e + r * dot y e + r * s := by
  have h := self e
  rw [he, one_pow] at h
  simp only [dot, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at h ⊢
  linear_combination r * s * h

private def shift (x y e f : ℂ) (c t : ℝ) : ℂ :=
  x + ((c - 1) * dot x e + t * dot y f) • e

omit [Fintype ι] in
private theorem boost (a b : ι → ℂ) (e f : ℂ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (c t : ℝ) (hc : c ^ 2 = 1 + t ^ 2) (i j : ι) :
    gram (fun k => shift (a k) (b k) e f c t)
      (fun k => shift (b k) (a k) f e c t) i j = gram a b i j := by
  unfold gram shift
  rw [move _ _ _ he, move _ _ _ hf]
  linear_combination
    (dot (a i) e * dot (a j) e - dot (b i) f * dot (b j) f) * hc

/-- The comparison is exact to first order. At a zero coordinate both
vectors vanish, so Lean's convention for division by zero applies. -/
private theorem compare (x y e f : ℂ) (hf : ‖f‖ = 1) (hxy : ‖x‖ ≤ ‖y‖)
    (c t : ℝ) (hc : c ^ 2 = 1 + t ^ 2) :
    2 * (‖shift y x f e c t‖ - ‖y‖) ≤
      t ^ 2 * ((dot x e ^ 2 + dot y f ^ 2) / ‖y‖) +
      2 * c * t * (dot x e * dot y f / ‖y‖) := by
  rcases (norm_nonneg y).eq_or_lt with h | h
  · have hx := norm_eq_zero.mp (le_antisymm (hxy.trans h.ge) (norm_nonneg x))
    have hy := norm_eq_zero.mp h.symm
    simp [hx, hy, shift, dot]
  have heq : ‖shift y x f e c t‖ ^ 2 - ‖y‖ ^ 2 =
      t ^ 2 * (dot x e ^ 2 + dot y f ^ 2) + 2 * c * t * (dot x e * dot y f) := by
    rw [← self, ← self, shift, move _ _ _ hf]
    linear_combination (dot y f ^ 2) * hc
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ h, ← heq]
  linarith only [sq_nonneg (‖shift y x f e c t‖ - ‖y‖)]

/-- A nonzero mixed term would give an explicit improving boost. -/
private theorem force_zero (S T : ℝ) (hS : 0 ≤ S)
    (h : ∀ c t : ℝ, c ^ 2 = 1 + t ^ 2 → 0 ≤ t ^ 2 * S + 2 * c * t * T) :
    T = 0 := by
  by_contra hT
  let t := -T / (S + 1)
  have hden : 0 < S + 1 := by positivity
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hT) hden.ne'
  have hTt : T = -t * (S + 1) := by
    unfold t
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hden.ne']
  let c := Real.sqrt (1 + t ^ 2)
  have hc : 1 ≤ c := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have he := h c t (Real.sq_sqrt (by positivity))
  rw [hTt] at he
  have hcoef : 0 < 2 * c * (S + 1) - S := by
    nlinarith only [hc, hS, mul_nonneg (sub_nonneg.mpr hc) hS]
  linarith only [he, mul_pos (sq_pos_of_ne_zero ht) hcoef]

private theorem project (a b : ι → ℂ) (h : ∀ i, gram a b i i ≤ 0)
    (hm : ∀ a' b' : ι → ℂ, (∀ i j, gram a' b' i j = gram a b i j) →
        ∑ i, ‖b i‖ ≤ ∑ i, ‖b' i‖)
    (e f : ℂ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    ∑ i, dot (a i) e * dot (b i) f / ‖b i‖ = 0 := by
  apply force_zero (∑ i, (dot (a i) e ^ 2 + dot (b i) f ^ 2) / ‖b i‖)
  · exact Finset.sum_nonneg fun _ _ => by positivity
  intro c t hc
  have hmin := hm _ _ (boost a b e f he hf c t hc)
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => compare (a i) (b i) e f hf (bounds h i) c t hc
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr hmin)) hsum

/-- Evaluate the mixed bilinear moment in the two standard real basis
directions, then extend to arbitrary directions by linearity. -/
private theorem arbitrary (a b : ι → ℂ)
    (hp : ∀ e f : ℂ, ‖e‖ = 1 → ‖f‖ = 1 →
      ∑ i, dot (a i) e * dot (b i) f / ‖b i‖ = 0) (x y : ℂ) :
    ∑ i, dot (a i) x * dot (b i) y / (‖b i‖ * ‖y‖) = 0 := by
  have rr := hp 1 1 norm_one norm_one
  have ri := hp 1 Complex.I norm_one Complex.norm_I
  have ir := hp Complex.I 1 Complex.norm_I norm_one
  have ii := hp Complex.I Complex.I Complex.norm_I Complex.norm_I
  simp [dot] at rr ri ir ii
  calc
    _ = ∑ i, ((a i).re * (b i).re / ‖b i‖ * (x.re * y.re / ‖y‖) +
        (a i).re * (b i).im / ‖b i‖ * (x.re * y.im / ‖y‖) +
        (a i).im * (b i).re / ‖b i‖ * (x.im * y.re / ‖y‖) +
        (a i).im * (b i).im / ‖b i‖ * (x.im * y.im / ‖y‖)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dot, div_eq_mul_inv, mul_inv]
      ring
    _ = 0 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, rr, ri, ir, ii, zero_mul, zero_add]

end Balancing

/-- Realize the same determinant pairings with zero mixed moment. -/
theorem balance {ι : Type} [Fintype ι] (u w : ι → ℂ) (h : ∀ i, gram u w i i ≤ 0) :
    ∃ a b : ι → ℂ, (∀ i j, gram a b i j = gram u w i j) ∧
      ∑ i, ∑ j, dot (a i) (a j) * dot (b i) (b j) / (‖b i‖ * ‖b j‖) = 0 := by
  obtain ⟨a, b, hab, hmin⟩ := Balancing.minimum u w h
  refine ⟨a, b, hab, ?_⟩
  have hp := Balancing.project a b (fun i => (hab i i).trans_le (h i)) hmin
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => Balancing.arbitrary a b hp (a j) (b j)

end
end MF31.Arc
