module
public import RA18.AngleStrong
@[expose] public section

/-! A circle transform for rank-two positive projections. -/
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace RA18.Angle.Circle

def dp (z w : ℂ) := z.re*w.re+z.im*w.im

theorem dp_eq (z w : ℂ) : dp z w = (z * conj w).re := by
  simp [dp,mul_re]

theorem dp_self (z : ℂ) : dp z z = normSq z := by
  simp only [dp,normSq_apply]

theorem dp_le (z w : ℂ) (hz : normSq z = 1) (hw : normSq w = 1) : dp z w ≤ 1 := by
  rw [normSq_apply] at hz hw
  unfold dp
  linarith only [hz,hw,sq_nonneg (z.re-w.re),sq_nonneg (z.im-w.im)]

theorem product (z w s t : ℂ) :
    2*dp z w*dp s t =
      dp (z*s) (w*t) + dp (conj z*s) (conj w*t) := by
  simp only [dp,mul_re,mul_im,conj_re,conj_im]
  ring

def Mob (a z s : ℂ) : Prop := s = z-a+conj a*z*s

theorem mob_identity (a b m c : ℂ)
    (hm : m = conj a*b-a) (hc : c = 1+conj a*m) :
    2*normSq m + normSq b + normSq c = 1 + normSq (b+a*m) := by
  rw [hc,hm]
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,sub_re,sub_im,conj_re,conj_im,
    one_re,one_im]
  ring

variable {ι : Type*} [Fintype ι]
def mean (w : ι → ℝ) (f : ι → ℂ) := ∑ i, (w i:ℂ) * f i

theorem mean_sq (w : ι → ℝ) (f : ι → ℂ) :
    normSq (mean w f) = ∑ i, ∑ j, w i*w j*dp (f i) (f j) := by
  simp only [mean,normSq_apply,re_sum,im_sum,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,
    sub_zero,add_zero,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold dp
  ring

theorem mob_mean (w : ι → ℝ) (z f : ι → ℂ) (a : ℂ)
    (hw : ∑ i, w i = 1) (hz : mean w z = 0)
    (hs : ∀ i, normSq (z i) = 1) (hf : ∀ i, Mob a (z i) (f i)) :
    mean w f = conj a * mean w (fun i => z i*f i) - a ∧
    mean w (fun i => conj (z i)*f i) = 1+conj a * mean w f := by
  have hw' : ∑ i, (w i:ℂ) = 1 := by rw [← ofReal_sum,hw,ofReal_one]
  have hc : ∑ i, (w i:ℂ)*conj (z i) = 0 := by
    simpa only [mean,map_sum,map_mul,conj_ofReal,map_zero] using congrArg conj hz
  constructor
  · calc
      _ = conj a * mean w (fun i => z i*f i) - a * ∑ i, (w i:ℂ) + mean w z := by
        simp only [mean,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have hfi : f i = z i-a+conj a*z i*f i := hf i
        linear_combination (w i:ℂ)*hfi
      _ = _ := by rw [hw',hz,mul_one,add_zero]
  calc
    _ = (∑ i, (w i:ℂ)) - a * (∑ i, (w i:ℂ)*conj (z i)) + conj a * mean w f := by
      simp only [mean,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hsi : z i * conj (z i) = 1 := by rw [mul_conj,hs,ofReal_one]
      have hfi : f i = z i-a+conj a*z i*f i := hf i
      linear_combination (w i:ℂ)*conj (z i)*hfi + (w i:ℂ)*(1+conj a*f i)*hsi
    _ = _ := by rw [hw',hc,mul_zero,sub_zero]

#print axioms mob_identity
#print axioms mob_mean
end RA18.Angle.Circle
