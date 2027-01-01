module

public import MF31.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The two directed products on an unstable triple

Write p, r, q for the opposite-entry products on 12, 13, 23.
U and V are the two directed triangle products, U the larger one.
-/
@[expose] public section

namespace MF31

variable {a b c p r q U V : ℝ}

structure Triangle (a b c p r q U V : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hp : p < a*b
  hr : r < a*c
  hq : q < b*c
  prod : U*V = p*r*q
  large : 2*a*b*c + (a+b)*(a*b-p) + (a+c)*(a*c-r) + (b+c)*(b*c-q) < U+V
  order : V ≤ U

namespace Triangle

theorem base (t : Triangle a b c p r q U V) : a*b*c < U := by
  obtain ⟨ha,hb,hc,hp,hr,hq,_,h,o⟩ := t
  linarith [mul_pos (add_pos ha hb) (sub_pos.mpr hp), mul_pos (add_pos ha hc) (sub_pos.mpr hr),
    mul_pos (add_pos hb hc) (sub_pos.mpr hq)]

theorem pos (t : Triangle a b c p r q U V) : 0 < U :=
  lt_trans (mul_pos (mul_pos t.ha t.hb) t.hc) t.base

theorem flip (t : Triangle a b c p r q U V) : Triangle b a c p q r U V := by
  obtain ⟨ha,hb,hc,hp,hr,hq,e,h,o⟩ := t
  exact ⟨hb,ha,hc,by linarith,hq,hr,by linarith,by linarith,o⟩

private theorem between {x y : ℝ} (hx : 0 < x) (hs : x+y < U+V)
    (hp : U*V ≤ x*y) (ho : V ≤ U) : V < x ∧ x < U := by
  have h : (U-x)*(V-x) < 0 := by linarith [mul_lt_mul_of_pos_left hs hx]
  rcases mul_neg_iff.mp h with hh|hh
  · exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  · linarith [hh.1, hh.2]

/-- A negative chord forces extra room on the dominant cycle. -/
theorem chord (t : Triangle a b c p r q U V) (hneg : r < 0) :
    2*a*b*c + (a+b)*(a*b-p) + (a+c)*(a*c) < U ∧ a*(-r) < U := by
  obtain ⟨ha,hb,hc,hp,hr,hq,e,h,o⟩ := t
  have h1 := mul_pos (add_pos ha hb) (sub_pos.mpr hp)
  have h2 := mul_pos (add_pos hb hc) (sub_pos.mpr hq)
  have h3 := mul_pos (add_pos ha hc) (mul_pos ha hc)
  have h4 : 0 < 2*a*b*c := by positivity
  have ar := mul_pos ha (neg_pos.mpr hneg)
  have cr := mul_pos hc (neg_pos.mpr hneg)
  by_cases hv : V ≤ 0
  · constructor <;> linarith
  have huv : 0 < U*V := mul_pos (by linarith) (by linarith)
  have pq : p*q < 0 := by
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos h' hneg.le]
  rcases mul_neg_iff.mp pq with ⟨pp,qn⟩|⟨pn,qp⟩
  · have w := mul_pos hb (mul_pos hb hc)
    have z := mul_pos hc (sub_pos.mpr hq)
    have f := between ar (y := b*(-q)) (by linarith)
      (by linarith [mul_lt_mul_of_pos_right hp (mul_pos_of_neg_of_neg hneg qn)]) o
    exact ⟨by linarith [f.1], f.2⟩
  · have w := mul_pos hb (mul_pos ha hb)
    have z := mul_pos ha (sub_pos.mpr hp)
    have f := between cr (y := b*(-p)) (by linarith)
      (by linarith [mul_lt_mul_of_pos_right hq (mul_pos_of_neg_of_neg pn hneg)]) o
    constructor <;> linarith [f.1]

/-- Along oppositely oriented triples, each of the two matching products
is too small to reverse the sign of the cross term. -/
theorem match_bound {d t w W Z : ℝ} (h : Triangle a b c p r q U V)
    (g : Triangle a b d p t w W Z) (hp : 0 < p) :
    p * (r*w) < U*W := by
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hd := g.hc
  rcases lt_or_ge 0 (r*w) with hw | hw
  · rcases mul_pos_iff.mp hw with ⟨hr,hw⟩|⟨hr,hw⟩
    · calc
        _ < (a*b)*((a*c)*(b*d)) := mul_lt_mul h.hp
            (mul_lt_mul h.hr g.hq.le hw (by positivity)).le (by positivity) (by positivity)
        _ = (a*b*c)*(a*b*d) := by ring
        _ < _ := mul_lt_mul h.base g.base.le (by positivity) h.pos.le
    · calc
        _ < (a*b)*(r*w) := mul_lt_mul_of_pos_right h.hp (mul_pos_of_neg_of_neg hr hw)
        _ = (a*(-r))*(b*(-w)) := by ring
        _ < _ := mul_lt_mul (h.chord hr).2 (g.flip.chord hw).2.le
          (mul_pos hb (neg_pos.mpr hw)) h.pos.le
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hp.le hw) (mul_pos h.pos g.pos)

end Triangle
end MF31
