module
public import RA18.CompletePair
@[expose] public section
/-! Quantitative two-row exchange estimates for simplex clusters. -/
open Matrix Finset
noncomputable section
namespace RA18.Stable
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)

lemma cs (a x : V) : (a ⬝ᵥ x)^2 ≤ (a ⬝ᵥ a)*(x ⬝ᵥ x) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ a x

private lemma discriminant {s u a b g t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (hp : a^2+b^2 ≤ 4*t) (hn : 0 < s^2 + u^2)
    (h : (s*a+u*b)^2 ≤ (1+t)*(e*(s^2+u^2)+2*g*s*u)) :
    2*g*a*b ≤ g^2*(1+t)+4*e*(1+t) := by
  let c := a*b-g*(1+t)
  have hf : a^2*s^2+2*c*s*u+b^2*u^2 ≤ (1+t)*e*(s^2+u^2) := by
    unfold c
    linarith only [h]
  have hd : a^2*b^2-c^2 ≤ (a^2+b^2)*((1+t)*e) := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [sq_nonneg (a^2*s+c*u),sq_nonneg (c*s+b^2*u),
      mul_le_mul_of_nonneg_left hf (show 0 ≤ a^2+b^2 by positivity)]
  have hl := hd.trans (mul_le_mul_of_nonneg_right hp (show 0 ≤ (1+t)*e by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by positivity)
  unfold c at hl
  linarith only [hl,mul_nonneg he (show 0 ≤ 1+t by positivity)]

lemma exchange_bound {a b y : V} {e : ℝ} (he : 0 ≤ e) (hle : e ≤ 1)
    (ha : a ⬝ᵥ a ≤ 1+e) (hb : b ⬝ᵥ b ≤ 1+e)
    (hf : ∃ x : V, x ≠ 0 ∧ x ⬝ᵥ x + (y ⬝ᵥ x)^2 ≤ (a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2) :
    2*(a ⬝ᵥ b)*(a ⬝ᵥ y)*(b ⬝ᵥ y) ≤
      (a ⬝ᵥ b)^2*(1+y ⬝ᵥ y) + 4*e*(1+y ⬝ᵥ y) := by
  obtain ⟨x,hx,h⟩ := hf
  have hp : (a ⬝ᵥ y)^2+(b ⬝ᵥ y)^2 ≤ 4*(y ⬝ᵥ y) := by
    have hy := self_nn y
    linarith only [cs a y,cs b y,mul_le_mul_of_nonneg_right ha hy,
      mul_le_mul_of_nonneg_right hb hy,mul_le_mul_of_nonneg_right hle hy]
  let s := a ⬝ᵥ x
  let u := b ⬝ᵥ x
  have hn : 0 < s^2+u^2 := (add_pos_of_pos_of_nonneg (self_pos hx) (sq_nonneg _)).trans_le h
  apply discriminant (self_nn y) he hp hn
  have hq := Complete.square x (s • a+u • b) y
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm b a] at hq
  apply hq.trans
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [self_nn y])
  unfold s u
  linarith only [h,mul_le_mul_of_nonneg_left ha (sq_nonneg (a ⬝ᵥ x)),
    mul_le_mul_of_nonneg_left hb (sq_nonneg (b ⬝ᵥ x))]

lemma far {g a b t e m : ℝ} (ht : 1 < t) (hm : 0 < m) (hg : m^2 ≤ g^2)
    (he : 0 ≤ e) (hsmall : 8*e ≤ m^2)
    (hp : g^2*t ≤ g*a*b) (hb : 2*g*a*b ≤ g^2*(1+t)+4*e*(1+t)) :
    t ≤ 3 ∧ m^2*(t-1) ≤ 16*e := by
  have hf : m^2*(t-1) ≤ 4*e*(1+t) := by
    linarith only [hp,hb,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ht.le)]
  have ht3 : t ≤ 3 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    linarith only [hf,mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1+t by linarith)]
  exact ⟨ht3,by linarith only [hf,mul_le_mul_of_nonneg_left ht3 he]⟩


lemma near {q a b t e m d l u : ℝ}
    (hl : 0 ≤ l) (hle : l ≤ d*m^2/256) (hd : 0 < d) (hd1 : d ≤ 1)
    (hm : 0 < m) (hm1 : m ≤ 1) (ht : u < t) (ht3 : t ≤ 3)
    (hq : m ≤ q) (hq2 : q^2 ≤ 4) (hu : 1 ≤ u) (hu2 : u ≤ 2)
    (he : 0 ≤ e)
    (hproj : b^2 = u*(t-l^2))
    (hdet : b^2 ≤ 1+(u-1)*(1+t))
    (ha : m*l*|b| ≤ -a*b-q*(t-l^2))
    (hb : 2*(-q)*a*b ≤ (-q)^2*(1+t)+4*e*(1+t)) :
    t ≤ u + d*e/4 := by
  have hq0 := hm.trans_le hq
  have h0 : l ≤ m^2/256 := by linarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg m)]
  have hl' : l ≤ 1/256 := by nlinarith
  have ht' : 1/2 ≤ t-l^2 := by nlinarith
  have hb' : 1/2 ≤ |b| := by
    have h1 : 1/2 ≤ b^2 := by nlinarith
    nlinarith [sq_abs b,abs_nonneg b]
  have hk : m^2*l ≤ 8*l^2+16*e := by
    have h1 : m*l/2 ≤ -a*b-q*(t-l^2) := by
      linarith only [ha,mul_le_mul_of_nonneg_left hb' (mul_nonneg hm.le hl)]
    linarith only [mul_le_mul_of_nonneg_left h1 hq0.le,hb,
      mul_le_mul_of_nonneg_right hq2 (sq_nonneg l),
      mul_le_mul_of_nonneg_left ht3 he,
      mul_le_mul_of_nonneg_right hq (mul_nonneg hm.le hl),
      mul_nonneg (sq_nonneg q) (sub_nonneg.mpr (hu.trans ht.le))]
  have hl2 : m^2*l ≤ 32*e := by
    linarith only [hk,mul_le_mul_of_nonneg_left h0 hl,mul_nonneg (sq_nonneg m) hl]
  have hl3 : l^2 ≤ d*e/8 := by
    linarith only [mul_le_mul_of_nonneg_left hle hl,mul_le_mul_of_nonneg_left hl2 hd.le]
  linarith only [hdet,hproj,hl3,mul_le_mul_of_nonneg_right hu2 (sq_nonneg l)]

end RA18.Stable
