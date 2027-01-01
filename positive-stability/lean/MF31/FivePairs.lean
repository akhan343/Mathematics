module

public import MF31.FiveGap

/-!
# The unstable factor of a quintic under the two coefficient tests

After removing any nonstable conjugate pair from the spectrum, the
remaining cubic satisfies the strict Hurwitz inequalities. Only the
first and last interior coefficients of the two tests are needed to
obtain the cubic inequalities.
-/

@[expose] public section
namespace MF31.Five
open Polynomial Spectral
noncomputable section

variable {u r p q s : ℝ}

/-- A normalized quadratic and a monic cubic multiply to a polynomial
satisfying the two coefficient tests. -/
def PairTest (u r p q s : ℝ) : Prop :=
  Good (p-u) (q-u*p+r) (s-u*q+r*p) (r*q-u*s) (r*s)

theorem residual (hu : 0 ≤ u) (hr : 0 < r) (h : PairTest u r p q s) :
    0 < p ∧ 0 < q ∧ 0 < s ∧ s < p*q := by
  obtain ⟨h1,_,_,h4,h5,h6,_,_,h9⟩ := h
  have hp := hu.trans_lt (sub_pos.mp h1)
  have hs := pos_of_mul_pos_right h5 hr.le
  have hq := pos_of_mul_pos_right
    ((mul_nonneg hu hs.le).trans_lt (sub_pos.mp h4)) hr.le
  refine ⟨hp,hq,hs,?_⟩
  by_contra! hle
  have hu2 : u^2 < r := by
    apply (mul_lt_mul_iff_of_pos_right hq).mp
    linarith only [h4, mul_le_mul_of_nonneg_left hle hu,
      mul_nonneg (mul_nonneg hu hq.le) h1.le]
  have hq1 : 2*q < p^2 := by linarith only [h6, hu2, hr]
  have hq2 : 2*p*s < q^2 := by
    apply (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hr)).mp
    linarith only [h9, mul_pos (show 0 < 2*r-u^2 by linarith only [hu2, hr])
      (sq_pos_of_pos hs)]
  linarith only [hq2, mul_lt_mul_of_pos_right hq1 hq,
    mul_le_mul_of_nonneg_left hle hp.le, sq_pos_of_pos hq]

/-- The boundary case of a purely imaginary pair is excluded directly
by the positive coefficients for the square. -/
private theorem boundary (hr : 0 < r) (h : PairTest 0 r p q s) : False := by
  obtain ⟨_,_,_,_,h5,h6,h7,h8,h9⟩ := h
  linarith only [pow_pos hr 5, mul_lt_mul_of_pos_right h6 (pow_pos hr 4),
    mul_lt_mul_of_pos_right h7 (pow_pos hr 3), mul_lt_mul_of_pos_right h8 (pow_pos hr 2),
    mul_lt_mul_of_pos_right h9 hr, sq_pos_of_pos h5]

/-- In particular, two bad pairs are impossible, even with repetitions. -/
theorem no_two_pairs (A : M) (h : IsP2 A) (u v r t l : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 < r) (_ht : 0 < t) (hl : 0 < l)
    (ha : coef A 1 = l-u-v)
    (hb : coef A 2 = r+t+u*v-l*(u+v))
    (hc : coef A 3 = l*(r+t+u*v)-u*t-v*r)
    (hd : coef A 4 = r*t-l*(u*t+v*r))
    (he : coef A 5 = l*r*t) : False := by
  have g := good A h
  rw [show coef A 1 = (l-v)-u by rw [ha]; ring,
    show coef A 2 = (t-v*l)-u*(l-v)+r by rw [hb]; ring,
    show coef A 3 = l*t-u*(t-v*l)+r*(l-v) by rw [hc]; ring,
    show coef A 4 = r*(t-v*l)-u*(l*t) by rw [hd]; ring,
    show coef A 5 = r*(l*t) by rw [he]; ring] at g
  obtain ⟨_,hq,_,hh⟩ := residual hu hr (p := l-v) (q := t-v*l) (s := l*t) g
  linarith only [hh, mul_nonneg hv hq.le, mul_nonneg (mul_nonneg hv hl.le) hl.le]

private theorem cubic (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : s < p*q)
    (z : ℂ) (hx : 0 ≤ z.re) : z^3 + p*z^2 + q*z + s ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hy : z.im ≠ 0 := by
    intro h
    rw [h] at hre
    have hv : 0 < z.re^3 + p*z.re^2 + q*z.re + s := by positivity
    linarith only [hre,hv]
  have h₁ : 3*z.re^2 + 2*p*z.re + q - z.im^2 = 0 := by
    apply mul_right_cancel₀ hy
    linear_combination him
  have h₂ : p*q + (8*z.re^3 + 8*p*z.re^2 + 2*q*z.re + 2*p^2*z.re) = s := by
    linear_combination (3*z.re+p)*h₁ - hre
  have hv : 0 ≤ 8*z.re^3 + 8*p*z.re^2 + 2*q*z.re + 2*p^2*z.re := by positivity
  linarith only [hh,h₂,hv]

/-- If positive stability fails, the reflected characteristic polynomial
has just one open-right-half-plane conjugate pair. The explicit splitting
shows simplicity, as the residual cubic has only left-half-plane roots. -/
theorem single_pair (A : M) (h : IsP2 A) (hs : ¬Stable A) :
    ∃ x y p q s : ℝ, 0 < x ∧ y ≠ 0 ∧ 0 < p ∧ 0 < q ∧ 0 < s ∧ s < p*q ∧
      (∀ z : ℂ, 0 ≤ z.re → z^3 + p*z^2 + q*z + s ≠ 0) ∧
      ∀ z : ℂ, aeval z (-A).charpoly =
        (z-(x+Complex.I*y)) * (z-(x-Complex.I*y)) * (z^3+p*z^2+q*z+s) := by
  obtain ⟨z,hx,hz⟩ := bad_root hs
  have hz' : aeval z (-A).charpoly = 0 := by
    rw [← eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    change (z • 1 - Complex.ofRealHom.mapMatrix (-A)).det = 0
    rw [map_neg, sub_neg_eq_add]
    exact hz
  rw [eval_value] at hz'
  let a := coef A 1
  let b := coef A 2
  let c := coef A 3
  let d := coef A 4
  let e := coef A 5
  change value a b c d e z = 0 at hz'
  have hre := congrArg Complex.re hz'
  have him := congrArg Complex.im hz'
  simp only [value, pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have g : Good a b c d e := good A h
  have hy : z.im ≠ 0 := by
    intro hi
    obtain ⟨ha,hb,hc,hd,he,_⟩ := g
    have hp : 0 < z.re^5+a*z.re^4+b*z.re^3+c*z.re^2+d*z.re+e := by positivity
    rw [hi] at hre
    linarith only [hp,hre]
  let u := 2*z.re
  let r := z.re^2+z.im^2
  let p := a+u
  let q := b+u*p-r
  let s := c+u*q-r*p
  have ha : a = p-u := by unfold p; ring
  have hb : b = q-u*p+r := by unfold q; ring
  have hc : c = s-u*q+r*p := by unfold s; ring
  have hd : d = r*q-u*s := by
    apply mul_right_cancel₀ hy
    unfold s q p u r
    linear_combination him
  have he : e = r*s := by
    rw [hd] at hre
    unfold s q p u r at hre ⊢
    linear_combination hre
  rw [ha,hb,hc,hd,he] at g
  have hr : 0 < r := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hu : 0 < u := (show 0 ≤ u by unfold u; positivity).lt_of_ne fun h₀ => by
    rw [← h₀] at g
    exact boundary hr g
  obtain ⟨hp,hq,hs',hh⟩ := residual hu.le hr g
  refine ⟨z.re,z.im,p,q,s,by unfold u at hu; linarith only [hu],hy,hp,hq,hs',hh,
    cubic hp hq hs' hh,?_⟩
  intro w
  rw [eval_value]
  change value a b c d e w = _
  rw [ha,hb,hc,hd,he]
  unfold value
  push_cast
  have hf : (w-((z.re:ℂ)+Complex.I*z.im))*(w-((z.re:ℂ)-Complex.I*z.im)) =
      w^2-(u:ℂ)*w+r := by
    unfold u r
    push_cast
    linear_combination (z.im:ℂ)^2 * Complex.I_sq.symm
  rw [hf]
  ring

end
end MF31.Five
