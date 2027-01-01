module

public import MF31.Deletion
import all MF31.Deletion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A gap in the quintic coefficient ratio imposed by both Q tests.
The proof only uses positive coefficients of the polynomials of the two powers. -/
@[expose] public section
namespace MF31.Five
open Matrix Spectral Deletion Polynomial
noncomputable section

abbrev M := Matrix (Fin 5) (Fin 5) ℝ

def hur (a b c d e : ℝ) := (a*b-c)*(c*d-b*e)-(a*d-e)^2

structure Good (a b c d e : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  s1 : 2*b < a^2
  s2 : 2*a*c < b^2 + 2*d
  s3 : 2*b*d < c^2 + 2*a*e
  s4 : 2*c*e < d^2

variable {a b c d e : ℝ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem gap (g : Good a b c d e) (h : a*d ≤ b*c) :
    let t := a*d/(b*c)
    t^2 - 3*t + 1 > 0 ∧ t < 2/5 ∧ 3*c < a*b ∧ 3*b*e < c*d ∧ 0 < hur a b c d e := by
  have ⟨ha,hb,hc,hd,he,h1,h2,h3,h4⟩ := g
  let t := a*d/(b*c)
  have ht : 0 < t := by unfold t; positivity
  have heq : t * (b*c) = a*d := div_mul_cancel₀ _ (by positivity)
  have hle : t ≤ 1 := (div_le_one (by positivity : 0 < b*c)).mpr h
  have hu : (2-t)*(a*c) < b^2 := by
    have h' : 2*d < t*(a*c) := by
      apply (mul_lt_mul_iff_right₀ hb).mp
      linarith only [mul_lt_mul_of_pos_right h1 hd, congrArg (a * ·) heq]
    linarith only [h',h2]
  have hv : (2-t)*(b*d) < c^2 := by
    have h' : 2*a*e < t*(b*d) := by
      apply (mul_lt_mul_iff_right₀ hc).mp
      linarith only [mul_lt_mul_of_pos_left h4 ha, congrArg (d * ·) heq]
    linarith only [h',h3]
  have hm : 0 < 2-t := by linarith
  have hmul := mul_lt_mul hu hv.le (by positivity) (by positivity)
  have hf : t * (2-t)^2 < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < (b*c)^2 by positivity)).mp
    calc
      _ = (2-t)^2 * (t*(b*c)) * (b*c) := by ring
      _ < _ := by rw [heq]; nlinarith only [hmul]
  have hquad : t^2 - 3*t + 1 > 0 := by
    by_contra! h0
    nlinarith only [hf, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) h0]
  have hsmall : t < 2/5 := by
    by_contra! h0
    nlinarith only [hquad,mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hle),h0]
  have hab : 3*c < a*b := by
    apply (mul_lt_mul_iff_right₀ ha).mp
    nlinarith only [hu, mul_lt_mul_of_pos_right h1 hb,
      mul_lt_mul_of_pos_right (show t < 1/2 by linarith) (mul_pos ha hc)]
  have hcd : 3*b*e < c*d := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith only [mul_lt_mul_of_pos_right hv he, mul_lt_mul_of_pos_left h4 hc,
      mul_lt_mul_of_pos_right (show t < 1/2 by linarith) (mul_pos (mul_pos hb hd) he)]
  have hae : e < a*d := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [hcd, mul_lt_mul_of_pos_right hab hd, mul_pos hc hd]
  have hfin : 0 < hur a b c d e := by
    have h5 : 5*(a*d) < 2*(b*c) := by linarith only [heq, mul_lt_mul_of_pos_right hsmall (mul_pos hb hc)]
    have h6 := mul_lt_mul
      (show 2*(a*b) < 3*(a*b-c) by linarith)
      (show 2*(c*d) ≤ 3*(c*d-b*e) by linarith)
      (by positivity) (by linarith [mul_pos ha hb])
    unfold hur
    nlinarith only [h6, mul_lt_mul_of_pos_left h5 (mul_pos ha hd),
      mul_pos (sub_pos.mpr hae) he, sq_pos_of_pos he, sq_pos_of_pos (mul_pos ha hd)]
  exact ⟨hquad,hsmall,hab,hcd,hfin⟩

def value (a b c d e : ℝ) (z : ℂ) := z^5+a*z^4+b*z^3+c*z^2+d*z+e

private theorem resultant (u r p q s x y : ℝ) (hr : r = x^2+y^2) (hu : u = 2*x) :
    hur (p-u) (q-u*p+r) (s-u*q+r*p) (r*q-u*s) (r*s) =
    -u*(p*q-s)*(((r-u^2+p*u-q)*x+u*r-p*r+s)^2 + ((r-u^2+p*u-q)*y)^2) := by
  unfold hur
  rw [hr,hu]
  ring

theorem no_bad_root (g : Good a b c d e) (h : a*d ≤ b*c) (z : ℂ)
    (hx : 0 ≤ z.re) : value a b c d e z ≠ 0 := by
  intro hz
  obtain ⟨_,_,hab,_,hh⟩ := gap g h
  obtain ⟨ha,hb,hc,hd,he,_⟩ := g
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [value, pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hy : z.im ≠ 0 := by
    intro h
    have hp : 0 < z.re^5+a*z.re^4+b*z.re^3+c*z.re^2+d*z.re+e := by positivity
    rw [h] at hre
    linarith only [hp,hre]
  let u := 2*z.re
  let r := z.re^2 + z.im^2
  let p := a+u
  let q := b+u*p-r
  let s := c+u*q-r*p
  have hd' : d = r*q-u*s := by
    apply mul_right_cancel₀ hy
    unfold s q p u r
    linear_combination him
  have he' : e = r*s := by
    rw [hd'] at hre
    unfold s q p u r at hre ⊢
    linear_combination hre
  have hp : 0 < p*q-s := by
    have hpos : 0 ≤ u*(p*a+r) := by unfold p u r; positivity
    have hi : p*q-s = a*b-c+u*(p*a+r) := by unfold s q p; ring
    linarith only [hi,hpos,hab,hc]
  have heq := resultant u r p q s z.re z.im rfl rfl
  rw [show p-u = a by unfold p; ring, show q-u*p+r = b by unfold q; ring,
      show s-u*q+r*p = c by unfold s; ring, ← hd', ← he'] at heq
  rw [heq] at hh
  exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold u; positivity)) hp.le)
    (by positivity))

private theorem at_zero (h : hur a b c d e = 0) :
    ∃ z : ℂ, 0 ≤ z.re ∧ value a b c d e z = 0 := by
  have aux : ∃ t : ℂ, t^2-b*t+d = 0 ∧ ((a:ℂ)*b-c)*t = (a:ℂ)*d-e := by
    by_cases hz : a*b-c = 0
    · have hw : a*d-e = 0 := by
        unfold hur at h
        rw [hz] at h
        nlinarith
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((b:ℂ)^2-4*d) (by decide : 0 < 2)
      refine ⟨((b:ℂ)+x)/2, ?_, ?_⟩
      · linear_combination hx/4
      · rw [show (a:ℂ)*b-c = 0 by exact_mod_cast hz,
          show (a:ℂ)*d-e = 0 by exact_mod_cast hw, zero_mul]
    let t := (a*d-e)/(a*b-c)
    have ht : (a*b-c)*t = a*d-e := mul_div_cancel₀ _ hz
    have hs : t^2-b*t+d = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      unfold hur at h
      linear_combination -h + ((a*b-c)*t+(a*d-e)-b*(a*b-c))*ht
    exact ⟨t,by exact_mod_cast hs,by exact_mod_cast ht⟩
  obtain ⟨t,ht,hu⟩ := aux
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-t) (by decide : 0 < 2)
  have root (z : ℂ) (hz : z^2 = -t) : value a b c d e z = 0 := by
    unfold value
    rw [show z^5 = z*(z^2)^2 by ring, show z^4 = (z^2)^2 by ring,
      show z^3 = z*z^2 by ring, hz]
    linear_combination (z+(a:ℂ))*ht + hu
  rcases le_total 0 x.re with h1|h1
  · exact ⟨x,h1,root _ hx⟩
  · exact ⟨-x,by simpa,root _ (by rw [neg_sq,hx])⟩

private theorem shift_value (t w : ℝ) (hw : w ≠ 0) (z : ℂ) :
    (w:ℂ)^5 * value a b c d e ((z+t)/w) =
    value (5*t+w*a) (10*t^2+4*w*a*t+w^2*b) (10*t^3+6*w*a*t^2+3*w^2*b*t+w^3*c)
      (5*t^4+4*w*a*t^3+3*w^2*b*t^2+2*w^3*c*t+w^4*d)
      (t^5+w*a*t^4+w^2*b*t^3+w^3*c*t^2+w^4*d*t+w^5*e) z := by
  unfold value
  push_cast
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp
  ring

theorem hur_pos (hs : ∀ z : ℂ, 0 ≤ z.re → value a b c d e z ≠ 0) : 0 < hur a b c d e := by
  let f := fun t : ℝ =>
    let w := 1-t
    hur (5*t+w*a) (10*t^2+4*w*a*t+w^2*b) (10*t^3+6*w*a*t^2+3*w^2*b*t+w^3*c)
      (5*t^4+4*w*a*t^3+3*w^2*b*t^2+2*w^3*c*t+w^4*d)
      (t^5+w*a*t^4+w^2*b*t^3+w^3*c*t^2+w^4*d*t+w^5*e)
  have h1 : 0 < f 1 := by norm_num [f,hur]
  by_contra! h0
  have hlo : f 0 ≤ 0 := by simpa [f] using h0
  have hf : Continuous f := by unfold f hur; fun_prop
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hlo,h1.le⟩)
  have hw : 0 < 1-t := sub_pos.mpr (ht.2.lt_of_ne (by intro h; rw [h] at heq; exact h1.ne' heq))
  obtain ⟨z,hz,hroot⟩ := at_zero heq
  rw [← shift_value t (1-t) hw.ne'] at hroot
  have hw' : ((1-t:ℝ):ℂ)^5 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw.ne')
  refine hs _ ?_ ((mul_eq_zero.mp hroot).resolve_left hw')
  rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
  exact div_nonneg (add_nonneg hz ht.1) hw.le

theorem strict_ratio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h : 0 < hur a b c d e) : a*d < b*c := by
  unfold hur at h
  have hp : 0 < (a*b-c)*(c*d-b*e) := by linarith only [sq_nonneg (a*d-e), h]
  by_contra! hle
  have heq : b*c*(a*d-e)^2 = (a*d+e)*((a*b-c)*(c*d-b*e)) +
      d*e*(a*b-c)^2+a*(c*d-b*e)^2 := by ring
  linarith only [heq, mul_nonneg (mul_pos hd he).le (sq_nonneg (a*b-c)),
    mul_nonneg ha.le (sq_nonneg (c*d-b*e)), mul_pos he hp,
    mul_nonneg (sub_nonneg.mpr hle) hp.le, mul_pos (mul_pos hb hc) h]

def coef (A : M) (k : ℕ) := (-A).charpoly.coeff (5-k)

theorem eval_value (A : M) (z : ℂ) :
    aeval z (-A).charpoly = value (coef A 1) (coef A 2) (coef A 3) (coef A 4) (coef A 5) z := by
  have hm := (-A).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hm
  rw [aeval_eq_sum_range,charpoly_natDegree_eq_dim,Fintype.card_fin]
  simp [Finset.sum_range_succ, value, coef, hm, Complex.real_smul]
  ring

private theorem real_eval (A : M) (x : ℝ) :
    (x • (1:M) + A).det = x^5+coef A 1*x^4+coef A 2*x^3+coef A 3*x^2+coef A 4*x+coef A 5 := by
  have hm := (-A).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hm
  rw [smul_one_eq_diagonal, ← scalar_apply, ← sub_neg_eq_add, ← eval_charpoly,
      eval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin]
  simp [Finset.sum_range_succ, coef, hm]
  ring

private def even (a b c d e : ℝ) : ℝ[X] :=
  -X^10+C a*X^8-C b*X^6+C c*X^4-C d*X^2+C e

private theorem double (A : M) :
    let a := coef A 1
    let b := coef A 2
    let c := coef A 3
    let d := coef A 4
    let e := coef A 5
    even (coef (A*A) 1) (coef (A*A) 2) (coef (A*A) 3) (coef (A*A) 4) (coef (A*A) 5) =
      even (a^2-2*b) (b^2+2*d-2*a*c) (c^2+2*a*e-2*b*d) (d^2-2*c*e) (e^2) := by
  dsimp only
  apply Polynomial.funext
  intro x
  have hm : (-(x^2) • (1:M) + A*A) = (x • (1:M)+A)*((-x) • (1:M)+A) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, neg_smul,
      smul_smul, mul_neg, ← sq, neg_smul, neg_smul]
    simp only [sq]; abel
  have hv := real_eval (A*A) (-(x^2))
  rw [hm, Matrix.det_mul, real_eval, real_eval] at hv
  simp only [even, eval_add, eval_sub, eval_mul, eval_C, eval_neg, eval_pow, eval_X]
  linarith only [hv]

def BothQ (A : M) := (∀ i, i ≤ 5 → 0 < (-A).charpoly.coeff i) ∧
  (∀ i, i ≤ 5 → 0 < (-(A*A)).charpoly.coeff i)

theorem bothQ (A : M) (h : IsP2 A) : BothQ A :=
  ⟨coeff_pos h.1,coeff_pos h.2⟩

theorem goodQ (A : M) (h : BothQ A) :
    Good (coef A 1) (coef A 2) (coef A 3) (coef A 4) (coef A 5) := by
  have hp (k : ℕ) : 0 < coef A k := h.1 _ (Nat.sub_le _ _)
  have hs (k : ℕ) : 0 < coef (A*A) k := h.2 _ (Nat.sub_le _ _)
  have hc (i : ℕ) := congrArg (fun p : ℝ[X] => p.coeff i) (double A)
  refine ⟨hp _,hp _,hp _,hp _,hp _,?_,?_,?_,?_⟩
  · have hm := hc 8
    simp only [even, coeff_add, coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_X_pow, coeff_C] at hm
    norm_num at hm
    linarith only [hm, hs 1]
  · have hm := hc 6
    simp only [even, coeff_add, coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_X_pow, coeff_C] at hm
    norm_num at hm
    linarith only [hm, hs 2]
  · have hm := hc 4
    simp only [even, coeff_add, coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_X_pow, coeff_C] at hm
    norm_num at hm
    linarith only [hm, hs 3]
  · have hm := hc 2
    simp only [even, coeff_add, coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_X_pow, coeff_C] at hm
    norm_num at hm
    linarith only [hm, hs 4]

theorem stable_iff_ratioQ (A : M) (h : BothQ A) :
    Stable A ↔ coef A 1 * coef A 4 ≤ coef A 2 * coef A 3 := by
  have g := goodQ A h
  rw [stable_iff]
  constructor
  · intro hs
    refine (strict_ratio g.ha g.hb g.hc g.hd g.he (hur_pos ?_)).le
    intro z hz heq
    rw [← eval_value] at heq
    exact (hs.2 z heq).not_ge hz
  · intro hle
    refine ⟨(-A).charpoly_monic.ne_zero, ?_⟩
    intro z hz
    rw [eval_value] at hz
    exact lt_of_not_ge (fun hx => no_bad_root g hle z hx hz)

theorem dichotomyQ (A : M) (h : BothQ A) :
    let t := coef A 1 * coef A 4 / (coef A 2 * coef A 3)
    (Stable A ∧ t < 2/5 ∧ t^2 - 3*t + 1 > 0) ∨ (¬Stable A ∧ 1 < t) := by
  have g := goodQ A h
  by_cases hh : Stable A
  · obtain ⟨hv,hu,_⟩ := gap g ((stable_iff_ratioQ A h).mp hh)
    exact Or.inl ⟨hh,hu,hv⟩
  · exact Or.inr ⟨hh,(one_lt_div (mul_pos g.hb g.hc)).mpr
      (lt_of_not_ge (fun hle => hh ((stable_iff_ratioQ A h).mpr hle)))⟩

theorem good (A : M) (h : IsP2 A) :
    Good (coef A 1) (coef A 2) (coef A 3) (coef A 4) (coef A 5) := goodQ A (bothQ A h)

theorem stable_iff_ratio (A : M) (h : IsP2 A) :
    Stable A ↔ coef A 1 * coef A 4 ≤ coef A 2 * coef A 3 :=
  stable_iff_ratioQ A (bothQ A h)

theorem dichotomy (A : M) (h : IsP2 A) :
    let t := coef A 1 * coef A 4 / (coef A 2 * coef A 3)
    (Stable A ∧ t < 2/5 ∧ t^2 - 3*t + 1 > 0) ∨ (¬Stable A ∧ 1 < t) :=
  dichotomyQ A (bothQ A h)

end
end MF31.Five
