module
public import RA18.SpinWaveQuartic
@[expose] public section
/-! A triangle test for weighted lower spectral bounds. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave
set_option maxHeartbeats 2000000

def diag (x : ℝ) := 13/20-7/20*x
def err (p : ℝ) := p^2-1/5

def score (p q r X Y Z : ℝ) :=
  p*q*r + 9/125 - (err p + err q + err r)/20 -
    11*((err p)^2+(err q)^2+(err r)^2) -
    4/5*(X^2+Y^2+Z^2) - (X+Y+Z)/10

private def Delta (a b c p q r : ℝ) :=
  a*b*c - a*p^2 - b*q^2 - c*r^2 + 2*p*q*r

private lemma product (p q r X Y Z : ℝ) (h : 0 < score p q r X Y Z) : 0 < p*q*r := by
  by_contra! hh
  have hq := quartic (A:=9669/8000) (B:= -87/20) (C:=11) (D:=1) (u:=43/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p q r
  rw [abs_of_nonpos hh] at hq
  unfold score err at h
  linarith only [h,hq,sq_nonneg (8/5*X+1/10),sq_nonneg (8/5*Y+1/10),
    sq_nonneg (8/5*Z+1/10)]

private lemma triple_bound {X Y Z t : ℝ} (hX : |X| ≤ t) (hY : |Y| ≤ t)
    (hZ : |Z| ≤ t) : 3*X*Y*Z ≤ t*(X^2+Y^2+Z^2) := by
  have aux (x y z : ℝ) (a : |x| ≤ t) : 2*x*y*z ≤ t*(y^2+z^2) := by
    have ht := (abs_nonneg x).trans a
    have hv := le_abs_self (x*y*z)
    rw [abs_mul,abs_mul] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right a (show 0 ≤ |y| * |z| by positivity),
      mul_nonneg ht (sq_nonneg (|y|-|z|)),congrArg (fun a => t*a) (sq_abs y),
      congrArg (fun a => t*a) (sq_abs z)]
  linarith only [aux X Y Z hX,aux Y Z X hY,aux Z X Y hZ]

private lemma determinant (p q r X Y Z : ℝ)
    (hX : |X| ≤ 1/2) (hY : |Y| ≤ 1/2) (hZ : |Z| ≤ 1/2)
    (h : 0 < score p q r X Y Z) :
    0 < Delta (diag X) (diag Y) (diag Z) p q r := by
  have ht := product _ _ _ _ _ _ h
  have hq := quartic (A:=11874287/5876800) (B:= -469261/73460) (C:=37463/3673)
    (D:=7) (u:=12/25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p q r
  rw [abs_of_pos ht] at hq
  unfold Delta diag
  unfold score err at h
  linarith only [h,hq,sq_nonneg (X+Y+Z),triple_bound hX hY hZ,
    sq_nonneg (3673/3000*X+7/5*p^2-983/2000),
    sq_nonneg (3673/3000*Y+7/5*q^2-983/2000),
    sq_nonneg (3673/3000*Z+7/5*r^2-983/2000)]

private lemma pair (p q r X Y Z : ℝ)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1)
    (hX : |X| ≤ 1/2) (hY : |Y| ≤ 1/2) (hZ : |Z| ≤ 1/2)
    (h : 0 < score p q r X Y Z) :
    p^2 < diag Y * diag Z ∨ q^2 < diag Z * diag X ∨ r^2 < diag X * diag Y := by
  by_contra! hh
  obtain ⟨ha,hb,hc⟩ := hh
  have hE : 31/50 ≤ err p + err q + err r + 91/200*(X+Y+Z) := by
    unfold diag at ha hb hc
    unfold err
    have aux (x : ℝ) (a : |x| ≤ 1/2) : x^2 ≤ (1/2)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg x) a 2
    linarith only [ha,hb,hc,sq_nonneg (X+Y+Z),aux X hX,aux Y hY,aux Z hZ]
  have ht : 3*p*q*r ≤ err p + err q + err r + 3/5 := by
    unfold err
    linarith only [triple_bound hp hq hr]
  unfold score at h
  linarith only [ht,hE,h,sq_nonneg (22*err p-77/60),sq_nonneg (22*err q-77/60),
    sq_nonneg (22*err r-77/60),sq_nonneg (8/5*X-71/200),sq_nonneg (8/5*Y-71/200),
    sq_nonneg (8/5*Z-71/200)]

private lemma schur_pair (a b c p q r x y z : ℝ)
    (hb : 0 < b) (hm : p^2 < b*c) (hd : 0 < Delta a b c p q r) :
    0 ≤ a*x^2+b*y^2+c*z^2 + 2*(p*y*z+q*z*x+r*x*y) := by
  have hbc := sub_pos.mpr hm
  apply le_of_mul_le_mul_left _ (mul_pos hb hbc)
  unfold Delta at hd
  linarith only [mul_nonneg hbc.le (sq_nonneg (b*y+p*z+r*x)),
    sq_nonneg ((b*c-p^2)*z+(b*q-p*r)*x),mul_nonneg hb.le (mul_nonneg hd.le (sq_nonneg x))]

theorem triangle (p q r X Y Z : ℝ)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1)
    (hX : |X| ≤ 1/2) (hY : |Y| ≤ 1/2) (hZ : |Z| ≤ 1/2)
    (h : 0 < score p q r X Y Z) (x y z : ℝ) :
    0 ≤ diag X*x^2+diag Y*y^2+diag Z*z^2 + 2*(p*y*z+q*z*x+r*x*y) := by
  have aux {x : ℝ} (a : |x| ≤ 1/2) : 0 < diag x := by
    unfold diag; linarith only [(abs_le.mp a).2]
  have hd := determinant _ _ _ _ _ _ hX hY hZ h
  rcases pair _ _ _ _ _ _ hp hq hr hX hY hZ h with ha|ha|ha
  · exact schur_pair _ _ _ _ _ _ _ _ _ (aux hY) ha hd
  · have he : 0 < Delta (diag Y) (diag Z) (diag X) q r p := by
      unfold Delta at hd ⊢; linarith only [hd]
    linarith only [schur_pair _ _ _ _ _ _ y z x (aux hZ) ha he]
  have he : 0 < Delta (diag Z) (diag X) (diag Y) r p q := by
    unfold Delta at hd ⊢; linarith only [hd]
  linarith only [schur_pair _ _ _ _ _ _ z x y (aux hX) ha he]

#print axioms triangle
end RA18.Fourth.Spin.Wave
