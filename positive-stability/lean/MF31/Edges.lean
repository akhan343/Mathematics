module

public import MF31.Cycle

/-! # Estimates for the two ways triangles can meet along an edge -/
@[expose] public section

namespace MF31

variable {a b c d p r q t w U V W Z : ℝ}

namespace Triangle

/-- Contribution of one triple to the square's two-row Cauchy–Binet sum. -/
theorem loss (h : Triangle a b c p r q U V) (hp : 0 < p) :
    (a*b-p)*((a*c-r)+(b*c-q)) -
      (a+b)*(a*b*c-a*q-b*r-c*p+U+V) < -(a*b-p)^2 := by
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have h1 := sub_pos.mpr h.hp
  have h2 := sub_pos.mpr h.hr
  have h3 := sub_pos.mpr h.hq
  have h4 : a*b-p < (a+b)*(a+b+c) := by
    linarith [mul_pos ha hb, mul_pos ha hc, mul_pos hb hc, sq_nonneg a, sq_nonneg b]
  have h5 := mul_lt_mul_of_pos_right h4 (add_pos h1 (add_pos h2 h3))
  linarith only [h5, mul_lt_mul_of_pos_left h.large (add_pos ha hb)]

theorem share_part {D : ℝ} (h : Triangle a b c p r q U V)
    (hr : r < 0) (hd : 0 < d) (hbd : d ≤ b) (hD : D ≤ a*(a+b+d)+r) :
    b*(D/(a*(a+b+d))) ≤ b + r*q/U := by
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hu := h.pos
  have hm := mul_pos (add_pos ha hb) (sub_pos.mpr h.hp)
  have hu' : (b*c)*(a*(a+b+d)) < b*U := by
    have u : a*c*(a+b+d) < U := by
      linarith only [(h.chord hr).1, hm, mul_nonneg (mul_pos ha hc).le
        (sub_nonneg.mpr hbd), mul_pos ha (mul_pos hc hc)]
    linarith only [mul_lt_mul_of_pos_left u hb]
  have hq' := mul_lt_mul_of_pos_right h.hq (show 0 < a*(a+b+d) by positivity)
  have h1 := mul_lt_mul_of_neg_left (hq'.trans hu') hr
  have h2 := mul_le_mul_of_nonneg_left hD (mul_pos hb hu).le
  field_simp
  linarith only [h1, h2]

theorem shared {D E X Y : ℝ} (h : Triangle a b c p r q U V)
    (g : Triangle a b d p t w W Z) (hr : r < 0) (hw : w < 0)
    (hac : c ≤ a) (hbd : d ≤ b) (hd : 0 < D) (he : 0 < E)
    (hD : D ≤ a*(a+b+d)+r) (hE : E ≤ b*(b+a+c)+w)
    (hx : X = (b + r*q/U) + (a + w*t/W))
    (hy : Y = (a+b)*p+U+W) : D*E < X*Y := by
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hd' := g.hc
  let L := D/(a*(a+b+d))
  let R := E/(b*(b+a+c))
  have hl : 0 < L := by unfold L; positivity
  have hj : 0 < R := by unfold R; positivity
  have kl : L ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have kj : R ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hX : (a+b)*L*R ≤ X := by
    rw [hx]
    have u : b*L ≤ b+r*q/U := h.share_part hr hd' hbd hD
    have v : a*R ≤ a+w*t/W := g.flip.share_part hw hc hac hE
    linarith only [u,v,mul_le_mul_of_nonneg_left kj (mul_pos hb hl).le,
      mul_le_mul_of_nonneg_left kl (mul_pos ha hj).le]
  have hY : (a*(a+b+d))*(b*(b+a+c)) < (a+b)*Y := by
    have hY' : a*b*((a+b)+2*c+2*d) < Y := by
      linarith only [hy, (h.chord hr).1, (g.flip.chord hw).1,
        mul_pos (add_pos ha hc) (mul_pos ha hc), mul_pos (add_pos hb hd') (mul_pos hb hd'),
        mul_pos (add_pos ha hb) (sub_pos.mpr h.hp)]
    linarith only [mul_lt_mul_of_pos_left hY' (add_pos ha hb),
      mul_nonneg (show 0 ≤ a*b*d by positivity) (sub_nonneg.mpr hac),
      show 0 < a*b*a*c by positivity, show 0 < a*b*b*c by positivity,
      show 0 < a*b*b*d by positivity]
  have hYpos : 0 < Y := pos_of_mul_pos_right (lt_trans (by positivity) hY) (by positivity)
  calc
    D*E = (a*(a+b+d))*(b*(b+a+c))*(L*R) := by unfold L R; field_simp
    _ < (a+b)*Y*(L*R) := mul_lt_mul_of_pos_right hY (mul_pos hl hj)
    _ = (a+b)*L*R*Y := by ring
    _ ≤ X*Y := mul_le_mul_of_nonneg_right hX hYpos.le

end Triangle
end MF31
