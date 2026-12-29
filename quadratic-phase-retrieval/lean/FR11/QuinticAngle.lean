module
public import Mathlib

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

abbrev Alg (z : ℂ) := IsAlgebraic ℚ z

def GoodAngle (c : ℂ) : Prop :=
  (c^2).re = 1 ∧ ∀ z : ℂ, z ≠ 0 → Alg z → (c^2 * z).im ≠ 0

theorem exists_angle : ∃ c, GoodAngle c := by
  let S := ((fun z : ℂ => -z.im / z.re) '' {z | IsAlgebraic ℚ z})
  have h : S.Countable := (Algebraic.countable ℚ ℂ).image _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ S := by
    by_contra! h'
    exact Set.not_countable_univ (h.mono fun x _ => h' x)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (r : ℂ) * I) (show 0 < 2 by decide)
  refine ⟨c, ?_, ?_⟩
  · simp [hc]
  intro z hz ha he
  simp [hc] at he
  by_cases h' : z.re = 0
  · exact hz (Complex.ext (by simpa using h') (by simpa [h'] using he))
  apply hr
  refine ⟨z,ha,?_⟩
  exact (div_eq_iff h').mpr (by linarith)

theorem GoodAngle.ne {c : ℂ} (hc : GoodAngle c) : c ≠ 0 := by
  intro h
  have := hc.1
  simp [h] at this

theorem GoodAngle.avoid {c : ℂ} (hc : GoodAngle c) {t z w : ℂ}
    (ht : t ≠ 0) (hk : t*w = conj t) (hz : z ≠ 0) (ha : Alg (z^2/w)) :
    (c^2 * (t*z)).im ≠ 0 := by
  have hw : w ≠ 0 := right_ne_zero_of_mul (a := t) (by rw [hk]; simpa using ht)
  have hn : (‖t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)
  have he : (t*z/(‖t‖ : ℂ))^2 = z^2/w := by
    have h : (‖t‖ : ℂ)^2 = t*(t*w) := by rw [hk, mul_conj, normSq_eq_norm_sq, ofReal_pow]
    rw [div_pow, h]
    field_simp
  have hq := hc.2 _ (div_ne_zero (mul_ne_zero ht hz) hn)
    (IsAlgebraic.of_pow (by decide : 0 < 2) (he.symm ▸ ha))
  intro h
  apply hq
  rw [← mul_div_assoc, div_ofReal_im, h, zero_div]

theorem alg_int (k : ℕ) [k.AtLeastTwo] : Alg (OfNat.ofNat k) := by
  rw [← Nat.cast_ofNat]
  exact isAlgebraic_natCast k

theorem alg_div {a b : ℂ} (ha : Alg a) (hb : Alg b) : Alg (a/b) := by
  rw [div_eq_mul_inv]; exact ha.mul hb.inv

theorem alg_quadratic {q J K : ℂ} (hJ : Alg J) (hK : Alg K)
    (hq : -q^2 + J*q + K = 0) : Alg q := by
  have h : (2*q-J)^2 = J^2 + 4*K := by linear_combination -4*hq
  have h' : Alg (2*q-J) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [h]
    exact (hJ.pow _).add ((alg_int 4).mul hK)
  rw [show q = (2*q-J+J)/2 by ring]
  exact alg_div (h'.add hJ) (alg_int 2)

end FR11.Quintic

