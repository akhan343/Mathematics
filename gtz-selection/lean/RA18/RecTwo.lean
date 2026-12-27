module
public import Mathlib
@[expose] public section

/-!
Algebraic transfer for two real components of a phased complex block.
The three nonnegative real parameters x,y,z are the squared Fourier moduli.
The lifted threshold has odds h. The function phi is written after clearing
the inner denominators in the manuscript.
-/
noncomputable section
namespace RA18.RecTwo

def phi (h K : ℝ) : ℝ :=
  1 + (K - 1) * (h + K) * (h - 1)^2 / (h * (h - 1 + 2*K)^2)

def poly (δ x y z t : ℝ) : ℝ :=
  x * (1 - 2*δ)^2 * (t - 1 + δ) * (t + δ) +
    y * ((1 - 2*δ) * t + 2*δ*(1-δ))^2 -
    z * (4*δ*(1-δ)) * (t - (1-2*δ)/2)^2

lemma phi_expand {h K : ℝ} (hh : 1 < h) (hk : 1 ≤ K) :
    phi h K = 1 + (K - 1) * (1 + K/h) / (1 + 2*K/(h-1))^2 := by
  have h0 : 0 < h := by linarith
  have hk0 : 0 < K := by linarith
  have h1 : 0 < h-1 := by linarith
  unfold phi
  field_simp

lemma poly_bounds {h K x y z : ℝ} (hh : 1 < h) (hk : 1 ≤ K)
    (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 1 + max y z / x ≤ phi h K) :
    poly (1/(1+h)) x y z ((1-1/(1+h))/K) ≤ 0 ∧
    0 ≤ poly (1/(1+h)) x y z (-(1/(1+h))*K) := by
  have h0 : 0 < h := by linarith
  have hk0 : 0 < K := by linarith
  have h1 : 0 < h-1 := by linarith
  have den : 0 < h * (h - 1 + 2*K)^2 := by positivity
  unfold phi at hc
  have bound := (div_le_div_iff₀ hx den).mp (le_of_add_le_add_left hc)
  have ub (r : ℝ) (hr : r ≤ max y z) :
      r * (h * (h - 1 + 2*K)^2) ≤ (K - 1) * (h + K) * (h - 1)^2 * x :=
    (mul_le_mul_of_nonneg_right hr den.le).trans bound
  have hδ : 0 < 1 - 1/(1+h) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  constructor
  · unfold poly
    apply sub_nonpos.mpr
    refine le_trans ?_ (show 0 ≤ z * (4 * (1 / (1 + h)) * (1 - 1 / (1 + h))) *
      ((1-1/(1+h))/K - (1-2*(1/(1+h)))/2)^2 from by positivity)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (ub y (le_max_left ..)) h0.le]
  · unfold poly
    rw [sub_nonneg]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    field_simp
    linarith only [ub z (le_max_right ..)]

/-- A polynomial with the indicated factorization compares both eigenvalues
to the claimed coefficients in the preferred pair of perpendicular axes. -/
theorem schur_transfer {h K x y z P u v : ℝ} (hh : 1 < h) (hk : 1 ≤ K)
    (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 1 + max y z / x ≤ phi h K) (hp : 0 < P) (hv : v ≤ u)
    (factor : ∀ t, poly (1/(1+h)) x y z t = P * (t-u) * (t-v)) :
    (1-1/(1+h))/K ≤ u ∧ -(1/(1+h))*K ≤ v := by
  have h0 : 0 < h := by linarith
  have hk0 : 0 < K := by linarith
  have hδ : 0 < 1 - 1/(1+h) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨plus,minus⟩ := poly_bounds hh hk hx hy hz hc
  rw [factor] at plus minus
  have hu : (1-1/(1+h))/K ≤ u := by
    by_contra! ht
    exact plus.not_gt (mul_pos (mul_pos hp (sub_pos.mpr ht)) (sub_pos.mpr (hv.trans_lt ht)))
  refine ⟨hu,?_⟩
  by_contra! ht
  have hneg : -(1/(1+h))*K < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hk0
  have hpos : 0 < u := lt_of_lt_of_le (by positivity) hu
  exact minus.not_gt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp
    (sub_neg.mpr (hneg.trans hpos))) (sub_pos.mpr ht))

/-- The transfer is closed under composition without an additive loss. -/
lemma composition {h K L : ℝ} (hh : 1 < h) (hk : 1 ≤ K) (hl : 1 ≤ L) :
    let δ := 1/(1+h)
    let δ' := 1/(1+h/K^2)
    let m := (1-δ)/K + δ*K
    m * ((1-δ')/L) = (1-δ)/(K*L) ∧ m * (δ'*L) = δ*(K*L) := by
  have h0 : 0 < h := by linarith
  have hk0 : 0 < K := by linarith
  have hl0 : 0 < L := by linarith
  dsimp only
  constructor <;> field_simp <;> ring

#print axioms schur_transfer
#print axioms composition

end RA18.RecTwo
