module
public import MF31.SevenRepeated

/-! # Scalar inequalities for a repeated pair below the angle of the cube roots -/
@[expose] public section
namespace MF31.SevenParameters
noncomputable section

private theorem polynomial (w : ℝ) (hw : 0 < w) (hw' : w < 1/2) :
    2*(2-23*w/16)*(1+2*w-w^2/4)^2 < 7*(1 + w/4 + w^2/4)^2 := by
  linarith only [sq_nonneg (w-1/2),hw,pow_pos hw 5,pow_pos hw 3,
    mul_nonneg (sq_nonneg (w-9/20)) (show 0 ≤ w+9/10 by linarith),
    mul_pos (pow_pos hw 3) (show 0 < 1/2-w by linarith)]

/-- The first threshold bounds all diagonal entries from below. The second
bounds diagonals at endpoints of pairs with nonpositive product. -/
theorem thresholds (r u : ℝ) (hr : 1 ≤ r) (hu : 0 < u) (hu' : u < 1)
    (ht : r^2 * (2-u^2) < 3/2) (ht' : 0 < r^2-(2-u^2))
    (he : (r-u)^2 ≤ 1-u^2) :
    let R := r^2
    let v := 2-u^2
    let L := 2*R-v
    let G := R*v-1
    let H := 3*(R-v)^2+2*(1-v^2)
    ∃ z b : ℝ, 0 < z ∧ 0 < b ∧ L*z < G ∧ L*b - b^2 < G ∧ 2*b < L ∧
      2*H < 7*z^2 ∧ H < 3*b^2 ∧ 2*(R-v) < 5*z := by
  dsimp only
  let w := r^2 - 1
  let e := 1-u^2
  have he0 : 0 < e := by unfold e; nlinarith
  have hew : e < w := by unfold e w; linarith
  have hw : 0 < w := he0.trans hew
  have hw' : w < 1/2 := by
    unfold w
    unfold e at he0
    nlinarith [mul_pos (show 0 < r^2 by nlinarith) he0]
  have hsq : w^2/4 < e := by
    have h1 : r-u > 0 := by linarith
    have h2 : w < 2*(r-u) := by
      unfold w
      nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ 1-u by linarith)]
    unfold e
    nlinarith
  let l := 1+2*w-w^2/4
  let g := 1+w/4+w^2/4
  let a := 5/6-w/4
  have hl : 1 < l := by unfold l; nlinarith
  have hg : 1 < g := by unfold g; nlinarith
  have ha : 0 < a := by unfold a; linarith
  have hl0 : 0 < l := by linarith
  have hg0 : 0 < g := by linarith
  have hl' : 2*r^2-(2-u^2) < l := by
    unfold l
    unfold e at hsq
    unfold w at *
    linarith
  have hg' : w*g < r^2*(2-u^2)-1 := by
    have haux := mul_lt_mul_of_pos_left hsq (show 0 < 1+w by linarith)
    unfold g
    unfold e w at *
    linarith
  have hH : 3*(r^2-(2-u^2))^2+2*(1-(2-u^2)^2) < w^2*(2-23*w/16) := by
    have ha1 : 3*(w-e)^2+2*(1-(1+e)^2) <
        3*(w-w^2/4)^2+2*(1-(1+w^2/4)^2) := by
      linarith only [mul_pos (show 0 < e-w^2/4 by linarith)
        (show 0 < 2+3*w-e/2-w^2/8 by nlinarith)]
    have ha2 : 3*(w-w^2/4)^2+2*(1-(1+w^2/4)^2) < w^2*(2-23*w/16) := by
      linarith only [mul_pos (pow_pos hw 3) (show 0 < 1-w by linarith)]
    have := ha1.trans ha2
    unfold w e at *
    linarith
  have hz := div_pos (mul_pos hw hg0) hl0
  have hb := mul_pos hw ha
  refine ⟨w*g/l, w*a, hz, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply lt_trans _ hg'
    rw [← mul_div_assoc,div_lt_iff₀ hl0]
    linarith only [mul_lt_mul_of_pos_right hl' (mul_pos hw hg0)]
  · have ha' : a*l-w*a^2 < g := by
      unfold a l g
      linarith only [sq_nonneg (w-9/20),hw]
    linarith only [mul_lt_mul_of_pos_left ha' hw,mul_lt_mul_of_pos_right hl' hb,hg']
  · unfold a
    unfold w at *
    nlinarith
  · rw [div_pow, ← mul_div_assoc,lt_div_iff₀ (pow_pos hl0 2)]
    have hpoly : 2*(2-23*w/16)*l^2 < 7*g^2 := polynomial w hw hw'
    linarith only [mul_lt_mul_of_pos_right hH (pow_pos hl0 2),
      mul_lt_mul_of_pos_left hpoly (pow_pos hw 2)]
  · have : 2-23*w/16 < 3*a^2 := by unfold a; nlinarith
    linarith only [hH,mul_lt_mul_of_pos_left this (pow_pos hw 2)]
  · rw [← mul_div_assoc,lt_div_iff₀ hl0]
    have h1 : r^2-(2-u^2) < w := by unfold w; nlinarith
    have h2 : 2*l < 5*g := by unfold l g; nlinarith
    linarith only [mul_lt_mul_of_pos_right h1 hl0,mul_lt_mul_of_pos_left h2 hw]

end
end MF31.SevenParameters

