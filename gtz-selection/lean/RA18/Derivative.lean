module
public import Mathlib
@[expose] public section
/-!
One-step transfer for real-rooted polynomials.  The normalized polynomial
p(x)/xʳ is decreasing on the positive interval of the derivative test.
If it crosses zero early, factor out that root.  Every remaining root
lies beyond the interval, so its contribution to the logarithmic
derivative has the opposite sign.
-/
open Polynomial Finset
noncomputable section
namespace RA18.Volume

private lemma antipolynomial (r : ℕ) (hr : 2 ≤ r) (p : ℝ[X]) (s : ℝ)
    (hd : ∀ x : ℝ, 0 ≤ x → x ≤ s → 0 < (r : ℝ) * p.eval x - x * p.derivative.eval x) :
    StrictAntiOn (fun x : ℝ => p.eval x / x^r) (Set.Ioc 0 s) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact p.continuous.continuousOn.div (continuous_pow r).continuousOn
      (fun x hx => pow_ne_zero _ hx.1.ne')
  intro x hx
  rw [interior_Ioc] at hx
  have xpos : 0 < x := hx.1
  have h := (p.hasDerivAt x).div (hasDerivAt_pow r x) (pow_ne_zero _ xpos.ne')
  rw [show (fun y : ℝ => p.eval y / y^r) = ((fun y => p.eval y) / (fun y => y^r)) by rfl,
    h.deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have he : x^r = x * x^(r-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [he]
  linarith only [mul_pos (hd x xpos.le hx.2.le) (pow_pos xpos (r-1))]

private lemma sum_nonpos (m : Multiset ℝ) (h : ∀ x ∈ m, x ≤ 0) : m.sum ≤ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma derivative_sign (q : ℝ[X]) (s : ℝ) (hs : q.Splits)
    (hq : q.eval s < 0) (hn : ∀ x : ℝ, x ≤ s → q.eval x ≠ 0) :
    0 ≤ q.derivative.eval s := by
  rw [hs.eval_derivative_eq_eval_mul_sum hq.ne]
  apply mul_nonneg_of_nonpos_of_nonpos hq.le
  apply sum_nonpos
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  have h : s < z := lt_of_not_ge fun he => hn z he (isRoot_of_mem_roots hz)
  exact (div_neg_of_pos_of_neg one_pos (sub_neg.mpr h)).le

theorem early_root (r : ℕ) (hr : 2 ≤ r) (p : ℝ[X]) (s : ℝ)
    (hsplit : p.Splits) (hp : ∀ x : ℝ, x ≤ 0 → 0 < p.eval x)
    (hd : ∀ x : ℝ, 0 ≤ x → x ≤ s → 0 < (r : ℝ)*p.eval x - x * p.derivative.eval x)
    (x : ℝ) (hx0 : 0 < x) (xs : x < s) (he : p.eval x ≤ 0) :
    ∃ (a : ℝ) (q : ℝ[X]), 0 < a ∧ a ≤ x ∧ p = (X - C a) * q ∧
      q.Splits ∧ q.eval s < 0 ∧ ∀ z : ℝ, z ≤ s → q.eval z ≠ 0 := by
  have sp := hx0.trans xs
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' hx0.le p.continuous.continuousOn
    (show 0 ∈ Set.Icc (p.eval x) (p.eval 0) from ⟨he,(hp 0 le_rfl).le⟩)
  change p.eval a = 0 at hz
  have ap : 0 < a := lt_of_not_ge fun e => (hp a e).ne' hz
  have ast := ha.2.trans_lt xs
  have haI : a ∈ Set.Ioc 0 s := ⟨ap,ast.le⟩
  have hant := antipolynomial r hr p s hd
  have hn : p ≠ 0 := by
    intro h
    have := hp 0 le_rfl
    simp [h] at this
  obtain ⟨q,hpq⟩ := (dvd_iff_isRoot (a := a) (p := p)).mpr hz
  have eq (y : ℝ) : p.eval y = (y - a) * q.eval y := by simp [hpq]
  have ed (y : ℝ) : p.derivative.eval y = q.eval y + (y - a) * q.derivative.eval y := by
    simp [hpq,derivative_mul]
  have hq : q.Splits := hsplit.of_dvd hn ⟨X - C a,hpq.trans (mul_comm _ _)⟩
  have qn (z : ℝ) (hle : z ≤ s) : q.eval z ≠ 0 := by
    intro hzq
    have hzp : p.eval z = 0 := by rw [eq,hzq,mul_zero]
    have hpos : 0 < z := lt_of_not_ge fun e => (hp z e).ne' hzp
    have hza : z = a := by
      apply hant.injOn (show z ∈ Set.Ioc 0 s from ⟨hpos,hle⟩) haI
      simp [hzp,hz]
    subst z
    have hb := hd a ap.le ast.le
    simp [hz,ed,hzq] at hb
  have hqs : q.eval s < 0 := by
    have hb := hant haI (show s ∈ Set.Ioc 0 s from ⟨sp,le_rfl⟩) ast
    simp only [hz,zero_div] at hb
    rw [div_lt_iff₀ (pow_pos sp r),zero_mul] at hb
    rw [eq] at hb
    exact neg_of_mul_neg_right hb (sub_pos.mpr ast).le
  exact ⟨a,q,ap,ha.2,hpq,hq,hqs,qn⟩

theorem derivative_transfer_polynomial (r : ℕ) (hr : 2 ≤ r) (p : ℝ[X]) (s : ℝ)
    (hsplit : p.Splits) (hp : ∀ x : ℝ, x ≤ 0 → 0 < p.eval x)
    (hd : ∀ x : ℝ, 0 ≤ x → x ≤ s → 0 < (r : ℝ)*p.eval x - x * p.derivative.eval x) :
    ∀ x : ℝ, x ≤ ((r : ℝ)-1)/r*s → 0 < p.eval x := by
  intro x hx
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hp x hx0
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have rp : 0 < (r : ℝ) := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ rp] at hx
  have sp : 0 < s := by
    by_contra! e
    linarith only [hx, mul_pos hx0 rp,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (r:ℝ)-1 by linarith) e]
  have xs : x < s := by
    apply lt_of_mul_lt_mul_right _ rp.le
    linarith only [hx,sp]
  by_contra! he
  obtain ⟨a,q,ap,ha,hpq,hq,hqs,qn⟩ := early_root r hr p s hsplit hp hd x hx0 xs he
  have ast := ha.trans_lt xs
  have eq (y : ℝ) : p.eval y = (y - a) * q.eval y := by simp [hpq]
  have ed (y : ℝ) : p.derivative.eval y = q.eval y + (y - a) * q.derivative.eval y := by
    simp [hpq,derivative_mul]
  have hdq := derivative_sign q s hq hqs qn
  have hb := hd s sp.le le_rfl
  rw [eq,ed] at hb
  have hh : 0 ≤ (r-1 : ℝ)*s - r*a := by
    linarith only [hx,mul_le_mul_of_nonneg_right ha rp.le]
  linarith only [hb, mul_nonpos_of_nonneg_of_nonpos hh hqs.le,
    mul_nonneg (mul_nonneg sp.le (sub_pos.mpr ast).le) hdq]


def coeffPoly (r : ℕ) (M : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (r+1), (-X)^(r-j) * C (M j)

lemma coeff_eval (r : ℕ) (M : ℕ → ℝ) (x : ℝ) :
    (coeffPoly r M).eval x = ∑ j ∈ range (r+1), (-x)^(r-j) * M j := by
  simp only [coeffPoly,eval_finsetSum,eval_mul,eval_pow,eval_neg,eval_X,eval_C]

lemma coeff_map (r : ℕ) (M : ℕ → ℝ) (z : ℂ) :
    ((coeffPoly r M).map Complex.ofRealHom).eval z =
      ∑ j ∈ range (r+1), (-z)^(r-j) * (M j : ℂ) := by
  simp [coeffPoly,Polynomial.map_sum,eval_finsetSum]

lemma coeff_mul_deriv (k : ℕ) (a x : ℝ) :
    x * (derivative ((-X)^k * C a)).eval x = (k : ℝ) * (-x)^k * a := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [derivative_mul,derivative_pow,derivative_neg,derivative_X,derivative_C,
      mul_zero,add_zero,eval_mul,eval_pow,eval_neg,eval_X,eval_one,eval_C,Nat.succ_sub_one]
    rw [pow_succ]
    ring

lemma coeff_diff (r : ℕ) (M : ℕ → ℝ) (x : ℝ) :
    (r : ℝ) * (coeffPoly r M).eval x - x * (coeffPoly r M).derivative.eval x =
      ∑ j ∈ range (r+1), (j : ℝ) * (-x)^(r-j) * M j := by
  rw [coeff_eval,coeffPoly,derivative_sum,eval_finsetSum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [coeff_mul_deriv,Nat.cast_sub h]
  ring

theorem derivative_transfer (r : ℕ) (hr : 2 ≤ r) (M : ℕ → ℝ) (s : ℝ)
    (hreal : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j ∈ range (r+1), (-z)^(r-j) * (M j : ℂ)) ≠ 0)
    (hp : ∀ x : ℝ, x ≤ 0 → 0 < ∑ j ∈ range (r+1), (-x)^(r-j) * M j)
    (hd : ∀ x : ℝ, 0 ≤ x → x ≤ s →
      0 < ∑ j ∈ range (r+1), (j : ℝ) * (-x)^(r-j) * M j) :
    ∀ x : ℝ, x ≤ ((r : ℝ)-1)/r*s → 0 < ∑ j ∈ range (r+1), (-x)^(r-j) * M j := by
  have h : (coeffPoly r M).Splits := by
    apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
    intro z hz
    have hrz : ((coeffPoly r M).map Complex.ofRealHom).eval z = 0 := isRoot_of_mem_roots hz
    rw [coeff_map] at hrz
    have hi : z.im = 0 := by_contra fun hz' => hreal z hz' hrz
    exact ⟨z.re,Complex.ext rfl hi.symm⟩
  have h1 := derivative_transfer_polynomial r hr (coeffPoly r M) s h
  simp only [coeff_diff] at h1
  simp only [coeff_eval] at h1
  exact h1 hp hd

#print axioms derivative_transfer
end RA18.Volume
