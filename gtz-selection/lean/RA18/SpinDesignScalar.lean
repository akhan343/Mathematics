module
public import RA18.Spectral
@[expose] public section
/-! Selecting from weighted real projective 2-designs in dimension three. -/
noncomputable section
open Matrix Finset
namespace RA18.Spin.Design
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

def plus (p : ℝ) := (1+p)*(1-3*p/2)
def minus (p : ℝ) := (1-p)*(1+3*p/2)

theorem easy (p a b : ℝ) (hp : 0 ≤ p) (h : p ≤ 1/3)
    (hl : plus p*a + minus p*b ≤ (plus p + minus p)/5) :
    plus p*a + minus p*b ≤ 4/9-p^2 := by
  refine hl.trans ?_
  unfold plus minus
  nlinarith only [h,hp]

private theorem estimate (p : ℝ) (h : 1/3 ≤ p) (hp : p ≤ 9/20) :
    0 ≤ -495*p^4-129*p^3+317*p^2+80*p-50 := by
  have hn : 0 ≤ p := by linarith only [h]
  have hg : 0 ≤ -165*p^3 - 98*p^2 + 73*p + 51 := by
    linarith only [hn,pow_le_pow_left₀ hn hp 2,pow_le_pow_left₀ hn hp 3]
  linarith only [mul_nonneg (show 0 ≤ 3*p-1 by linarith only [h]) hg]

private lemma abs_split (p q r : ℝ) (hp : 0 ≤ p) (hq : p ≤ |q|) (hr : p ≤ |r|)
    (ht : (q-r)^2 < 4*p^2) : |q-r|+2*p ≤ |q+r| := by
  have hd : |q-r| < 2*p := by
    nlinarith only [hp,abs_nonneg (q-r),sq_abs (q-r),ht]
  rw [abs_lt] at hd
  rcases le_total 0 q with ha|ha <;> rcases le_total 0 r with hb|hb
  · rw [abs_of_nonneg ha] at hq
    rw [abs_of_nonneg hb] at hr
    rw [abs_of_nonneg (add_nonneg ha hb),← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  · rw [abs_of_nonneg ha] at hq
    rw [abs_of_nonpos hb] at hr
    linarith
  · rw [abs_of_nonpos ha] at hq
    rw [abs_of_nonneg hb] at hr
    linarith
  · rw [abs_of_nonpos ha] at hq
    rw [abs_of_nonpos hb] at hr
    rw [abs_of_nonpos (add_nonpos ha hb),← le_sub_iff_add_le,abs_le]
    constructor <;> linarith

private lemma difference (p q r : ℝ) (h : 1/3 ≤ p) (hp : p ≤ 9/20)
    (hq : p ≤ |q|) (hr : p ≤ |r|) (hs : (q+r)^2 ≤ 1+p) (ht : (q-r)^2 < 4*p^2) :
    (q-r)^2 ≤ 1-3*p+11*p^2/5 := by
  have hn : 0 ≤ p := by linarith only [h]
  let m := Real.sqrt (1+p)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have he : m^2 = 1+p := Real.sq_sqrt (by positivity)
  have hx : 1+9*p/20 ≤ m := by
    nlinarith only [hn,hm,he,mul_le_mul_of_nonneg_left hp hn]
  have hy : |q+r| ≤ m := by nlinarith only [hm,he,hs,sq_abs (q+r),abs_nonneg (q+r)]
  have hz : |q-r| ≤ m-2*p :=
    le_sub_iff_add_le.mpr ((abs_split p q r hn hq hr ht).trans hy)
  linarith only [sq_abs (q-r),pow_le_pow_left₀ (abs_nonneg (q-r)) hz 2,he,
    mul_le_mul_of_nonneg_right hx hn]

theorem hard (p q r a b : ℝ) (h : 1/3 ≤ p) (hp : p ≤ 9/20)
    (hq : p ≤ |q|) (hr : p ≤ |r|)
    (ha : (q+r)^2 = 2*(1+p)*a) (hb : (q-r)^2 = 2*(1-p)*b)
    (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (hl : (10*p^2+p-1)*a + (1-p)*b ≤ 2*p^2) :
    plus p*a + minus p*b ≤ 4/9-p^2 := by
  have hn : 0 < p := by linarith only [h]
  have hk : 4*p^2 ≤ 10*p^2+p-1 := by nlinarith only [h]
  have hc : 0 < 10*p^2+p-1 := by linarith only [hk,sq_pos_of_pos hn]
  have hu : a ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    linarith only [hl,mul_le_mul_of_nonneg_right hk ha0.le,
      mul_nonneg (show 0 ≤ 1-p by linarith only [hp]) hb0]
  have hv : (q+r)^2 ≤ 1+p := by
    linarith only [ha,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+p by linarith only [hn])]
  have ht : (q-r)^2 < 4*p^2 := by linarith only [hl,hb,mul_pos hc ha0]
  have he := difference p q r h hp hq hr hv ht
  have ht' : 0 ≤ 3*p-1 := by linarith only [h]
  have hf : 0 ≤ plus p := mul_nonneg (by linarith only [hn]) (by linarith only [hp])
  have hb' : 2*(1-p)*b ≤ 1-3*p+11*p^2/5 := hb.symm.trans_le he
  have hx := mul_le_mul_of_nonneg_left hb'
    (mul_nonneg ht' (show 0 ≤ 5*p^2+6*p+2 by positivity))
  apply le_of_mul_le_mul_left _ hc
  have hy := mul_le_mul_of_nonneg_left hl hf
  unfold plus minus at *
  linarith only [hy,hx,mul_nonneg ht' (estimate p h hp)]

theorem quadratic (p q r a b : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 9/20)
    (ha : (q+r)^2 = 2*(1+p)*a) (hb : (q-r)^2 = 2*(1-p)*b)
    (hl : plus p*a + minus p*b ≤ 4/9-p^2) (x y z : ℝ) :
    x^2 + y^2 + z^2 ≤ 3 * (x^2 + y^2 + z^2 + 2*p*x*y + 2*q*x*z + 2*r*y*z) := by
  have hf : q^2+r^2-3*p*q*r = plus p*a + minus p*b := by
    unfold plus minus
    linarith only [ha,hb,congrArg (fun u => u*p) ha,congrArg (fun u => u*p) hb]
  have h : p^2+q^2+r^2-3*p*q*r ≤ 4/9 := by linarith only [hf,hl]
  have hs : 0 < 4-9*p^2 := by nlinarith only [hp,hp']
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_nonneg hs.le (sq_nonneg (2*x+3*p*y+3*q*z)),
    sq_nonneg ((4-9*p^2)*y+(6*r-9*p*q)*z),
    mul_le_mul_of_nonneg_right h (sq_nonneg z)]

#print axioms hard
#print axioms quadratic
end RA18.Spin.Design
