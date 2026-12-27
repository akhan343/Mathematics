module
public import RA18.FlagVarAngle
public import RA18.FlagVarRay
@[expose] public section

/-! A quantitative obstruction to matching the pair and singleton
masses of a size-20 sample to those of real unit vectors. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

theorem scalar_error (x z a b p q h : ℝ) (hx : -1 ≤ x) (hu : x ≤ 1)
    (hz : 0 ≤ z) (hb : 0 ≤ b) (hp : 0 ≤ p) (he : z*h ≤ a*b) :
    -(20*z^2 * (p*q*((1-x)*(1+19*x)))) ≤
      2*(|a-20*z*p| *b + (20*z*p)*|b-20*z*q|) +
      2*z*|h-380*z*(p*q*(1-x))| := by
  have ha := mul_le_mul_of_nonneg_right (le_abs_self (a-20*z*p)) hb
  have hc := mul_le_mul_of_nonneg_left (le_abs_self (b-20*z*q))
    (show 0 ≤ 20*z*p by positivity)
  have hd := mul_le_mul_of_nonneg_left (neg_le_abs (h-380*z*(p*q*(1-x)))) hz
  have hn : 0 ≤ |a-20*z*p| *b + (20*z*p)*|b-20*z*q| +
      z*|h-380*z*(p*q*(1-x))| := by positivity
  have hi : 0 ≤ 1-x := sub_nonneg.mpr hu
  have hj : 0 ≤ 1+x := by linarith
  linarith only [mul_le_mul_of_nonneg_left ha hi,mul_le_mul_of_nonneg_left hc hi,
    mul_le_mul_of_nonneg_left hd hi,mul_nonneg hj hn,mul_le_mul_of_nonneg_left he hi]

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def gap (B : Matrix κ κ ℝ) :=
  19*((2*(B^2).trace-1)^2 + 8/3*((B^2).trace^2 - (B^4).trace)) -
    (1 + 18*(2*(B^2).trace-1))

theorem distance (p : ι → ℝ) (u : ι → κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (a : ι → ℝ) (b : ι → ι → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (ha : ∀ i, 0 ≤ a i) (has : ∑ i, a i = 20*z)
    (he : ∀ i j, z * b i j ≤ a i * a j) :
    z * gap (cov p u) ≤ 4*(∑ i, |a i-20*z*p i|) +
       (∑ i, ∑ j, |b i j - 380*z*(p i*p j*(1-test u i j))|) / 10 := by
  rcases hz.eq_or_lt with hzero|hpos
  · rw [← hzero,zero_mul]
    positivity
  let F := fun i j => |b i j - 380*z*(p i*p j*(1-test u i j))|
  let e := fun i => |a i-20*z*p i|
  have hf : - (20*z^2) * (∑ i, ∑ j, p i*p j*((1-test u i j)*(1+19*test u i j))) ≤
      ∑ i, ∑ j, (2*(e i * a j + (20*z*p i)*e j) + 2*z*F i j) := by
    simp only [Finset.mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [neg_mul]
    apply scalar_error _ _ _ _ _ _ _ _ _ hz (ha _) (hn _) (he i j)
    · unfold test
      linarith only [sq_nonneg (u i ⬝ᵥ u j)]
    have h : (u i ⬝ᵥ u j)^2 ≤ (u i ⬝ᵥ u i)*(u j ⬝ᵥ u j) := by
      simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (u i) (u j)
    rw [hu i,hu j] at h
    unfold test
    linarith only [h]
  have hh := at_twenty p u hn hp
  have hgap : 20*z^2 * gap (cov p u) ≤ 80*z*(∑ i, e i)+2*z*(∑ i, ∑ j, F i j) := by
    have hg := mul_le_mul_of_nonneg_left hh (show 0 ≤ 20*z^2 by positivity)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,has,hp] at hf
    unfold gap
    linarith only [hf,hg]
  apply le_of_mul_le_mul_left _ (show 0 < 20*z by positivity)
  change _ ≤ 20*z * (4*(∑ i, e i)+(∑ i, ∑ j, F i j)/10)
  linarith only [hgap]

#print axioms distance
end RA18.Volume.FlagVar
