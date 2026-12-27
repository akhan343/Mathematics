module
public import Mathlib
@[expose] public section
/-!
A contradiction for the scalar system near the regular tetrahedron.
All constants are rational and the final contradiction uses only the
upper half of the normalized-energy estimate.
-/
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1000000
set_option linter.style.longLine false

def F (x y z : ℝ) := x^2+y^2+z^2-3*x*y*z

def U (x : ℝ) := (1-x)/2

structure Tiny (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/2000

structure Band (d x : ℝ) : Prop where
  lo : 1/3-201/100*d ≤ x
  hi : x ≤ 1/3+d

structure Cone (d x y z : ℝ) : Prop where
  tiny : Tiny d
  first : x = 1/3+d
  order : z ≤ y ∧ y ≤ x
  upper : x+y+z ≤ 1
  lower : 1-4*d^2 < x+y+z

variable {x y z t u v d : ℝ}

lemma Tiny.sq (hd : Tiny d) : d^2 ≤ d/2000 := by
  linarith only [mul_le_mul_of_nonneg_right hd.small hd.pos.le]

lemma Band.bounds (hd : Tiny d) (hx : Band d x) :
    332/1000 ≤ x ∧ x ≤ 334/1000 ∧ 33308/100000 ≤ U x ∧ U x ≤ 33384/100000 := by
  unfold U
  constructor
  · linarith only [hx.lo,hd.small]
  constructor
  · linarith only [hx.hi,hd.small]
  constructor
  · linarith only [hx.hi,hd.small]
  · linarith only [hx.lo,hd.small]

lemma Band.radius (hx : Band d x) : |x-1/3| ≤ 201/100*d := by
  rw [abs_le]
  constructor <;> linarith only [hx.lo,hx.hi]

lemma Cone.bands (h : Cone d x y z) : Band d x ∧ Band d y ∧ Band d z := by
  have := h.tiny.sq
  have hx := h.first
  obtain ⟨hz,hy⟩ := h.order
  have hlo := h.lower
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [h.tiny.pos]

lemma u_pos (hd : Tiny d) (hx : Band d x) : 0 < U x :=
  lt_of_lt_of_le (by norm_num) (hx.bounds hd).2.2.1

/-- The failure test for a maximal-volume triple implies the narrow band,
without assuming that the smallest signed correlation is nonnegative. -/
theorem cone_entry (hy : y ≤ x) (hz : |z| ≤ y) (hc : x ≤ 1/3+1/2000)
    (hx : 1/3 < x) (hf : 4/9 ≤ F (-x) (-y) (-z)) :
    Tiny (x-1/3) ∧ 0 < z ∧ 1-4*(x-1/3)^2 < x+y+z := by
  have y0 : 0 ≤ y := (abs_nonneg z).trans hz
  have x0 := y0.trans hy
  have z2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at z2
  have y2 := pow_le_pow_left₀ y0 hy 2
  have h1 : x^2+y^2+z^2 ≤ 3*x^2 := by linarith
  have zz : z ≤ y := (le_abs_self _).trans hz
  unfold F at hf
  have z0 : 0 < z := by
    by_contra! hn
    linarith only [hf,h1,pow_le_pow_left₀ x0 hc 2,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg x0 y0) hn]
  let d := x-1/3
  have hd : Tiny d := ⟨sub_pos.mpr hx,by unfold d; linarith⟩
  refine ⟨hd,z0,?_⟩
  by_contra! hn
  let w := 1-2*x-4*d^2
  have h0 : 0 ≤ w := by unfold w; linarith only [hc,hd.sq,hd.small]
  have hs : y+z ≤ x+w := by unfold w d; linarith
  have ht : x^2+y^2+z^2+3*x*y*z ≤ x^2+x^2+w^2+3*x*x*w := by
    rcases le_total z w with hw|hw
    · have xyz := mul_le_mul (mul_le_mul le_rfl hy y0 x0) hw z0.le (mul_nonneg x0 x0)
      linarith only [xyz,y2,pow_le_pow_left₀ z0.le hw 2]
    · let a := x+w-z
      have ha : y ≤ a := by unfold a; linarith
      have hw' : 0 ≤ a-w := by unfold a; linarith
      have xyz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha x0) z0.le
      have haux : 0 ≤ (z-w)*(a-w)*(2-3*x) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) hw') (by linarith)
      have he : x^2+x^2+w^2+3*x*x*w - (x^2+a^2+z^2+3*x*a*z) =
          (z-w)*(a-w)*(2-3*x) := by unfold a; ring
      linarith only [xyz,haux,he,pow_le_pow_left₀ y0 ha 2]
  have he : x^2+x^2+w^2+3*x*x*w = 4/9 - d^2*(1-2*d-4*d^2) := by
    unfold w d
    ring
  have haux : 0 < 1-2*d-4*d^2 := by linarith only [hd.sq,hd.small]
  linarith only [hf,ht,he,mul_pos (sq_pos_of_pos hd.pos) haux]

def Test (d x t u v : ℝ) := 4/9-130*d^2 ≤ (2+3*x)*t^2+(2-3*x)*(u-v)^2+x^2

lemma unweight (hd : Tiny d) (hx : Band d x) (t : ℝ) :
    t^2 ≤ (1/3+201/200*d)*(t^2/U x) := by
  have h : U x ≤ 1/3+201/200*d := by unfold U; linarith only [hx.lo]
  have h0 := u_pos hd hx
  exact (le_of_eq (mul_div_cancel₀ _ h0.ne').symm).trans
    (mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) h0.le))

lemma count_total (h : Cone d x y z) (hn : t^2/U x + u^2/U y + v^2/U z ≤ 1+7*d^2) :
    t^2+u^2+v^2 ≤ 1/3+101/100*d ∧ t^2+u^2+v^2 ≤ 334/1000 := by
  obtain ⟨hx,hy,hz⟩ := h.bands
  have hc : 1/3+201/200*d ≤ 334/1000 := by linarith only [h.tiny.small]
  have hn' := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 1/3+201/200*d by linarith only [h.tiny.pos])
  have ha : t^2+u^2+v^2 ≤ 1/3+101/100*d := by
    linarith only [unweight h.tiny hx t,unweight h.tiny hy u,unweight h.tiny hz v,
      hn',mul_le_mul_of_nonneg_right hc (sq_nonneg d),h.tiny.sq,h.tiny.pos]
  exact ⟨ha,by linarith only [ha,h.tiny.small]⟩

lemma crossing (hd : Tiny d) (hx : Band d x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : t^2+u^2+v^2 ≤ 1/3+101/100*d) (he : Test d x t u v) :
    u*v-t^2 ≤ 5/2*d := by
  have hl : t^2+u^2+v^2 ≤ 334/1000 := by linarith only [ht,hd.small]
  obtain ⟨hxl,hxu,_⟩ := hx.bounds hd
  have hc : |3*(t^2-(u-v)^2)+x+1/3| ≤ 168/100 := by
    rw [abs_le]
    constructor <;>
      linarith only [hl,hxl,hxu,sq_nonneg t,sq_nonneg (u-v),sq_nonneg u,sq_nonneg v,mul_nonneg hu hv]
  have hb := mul_le_mul (hx.radius) hc (abs_nonneg _)
    (show 0 ≤ 201/100*d by linarith only [hd.pos])
  rw [← abs_mul] at hb
  unfold Test at he
  linarith only [he,ht,hd.sq,(le_abs_self _).trans hb,hd.pos]


lemma split_cross (hd : Tiny d) (ht : 333/1000 ≤ t) (hu : 0 ≤ u)
    (hl : u ≤ v) (hc : t*v-u^2 ≤ 5/2*d) :
    v ≤ 8*d ∨ 328/1000 ≤ u := by
  have h1 := mul_le_mul_of_nonneg_right ht (hu.trans hl)
  by_cases h : u ≤ 4/1000
  · have h2 := mul_le_mul h hl hu (by norm_num)
    left
    linarith only [h1,h2,hc,hd.pos]
  · right
    by_contra! h'
    have h2 := mul_pos (sub_pos.mpr (lt_of_not_ge h))
      (show 0 < 329/1000-u by linarith)
    linarith only [h1,h2,hc,hd.small,hl]

lemma small_fails (h : Cone d x y z) (ht : 333/1000 ≤ t) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h1 : u ≤ 8*d) (h2 : v ≤ 8*d) (hp : t^2 ≤ U x + 3*d^2)
    (he : Test d y u v t) : False := by
  obtain ⟨hy,hY,_⟩ := h.bands.2.1.bounds h.tiny
  have hm : (v-t)^2 ≤ t^2 := by
    linarith only [mul_nonneg hv (show 0 ≤ 2*t-v by linarith only [ht,h2,h.tiny.small])]
  have hb : (2+3*y)*u^2 ≤ 4*(8*d)^2 :=
    mul_le_mul (by linarith only [hY]) (pow_le_pow_left₀ hu h1 2) (sq_nonneg _) (by norm_num)
  have ha := mul_le_mul_of_nonneg_left (hm.trans hp) (show 0 ≤ 2-3*y by linarith)
  have hδ := mul_le_mul_of_nonneg_right (show 2-3*y ≤ 2 by linarith) (sq_nonneg d)
  have hz : -(d/2)-2*d^2 ≤ y-1/3 := by linarith only [h.lower,h.order.1,h.first]
  have hv' : |y-1/3| ≤ d := by
    rw [abs_le]
    constructor <;> linarith only [hz,h.tiny.sq,h.tiny.pos,h.first,h.order.2]
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hv' 2
  rw [sq_abs] at hy'
  have hy'' := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hv') h.tiny.pos.le
  unfold Test at he
  rw [h.first,U] at ha
  linarith only [ha,hδ,hb,hz,hy',hy'',he,h.tiny.sq,h.tiny.pos]

lemma large_fails {q r : ℝ} (hd : Tiny d) (hx : Band d x)
    (hq : 73/100*d ≤ q) (hQ : q ≤ 5/100)
    (hr : r^2 = 1-q) (ht : t=U x*r)
    (hv : |u-v| ≤ 54/100*q+152/100*d) (he : Test d x t u v) : False := by
  obtain ⟨hxl,hxu,hul,_⟩ := hx.bounds hd
  have h0 : 0 < q := by linarith only [hq,hd.pos]
  have h1 := mul_le_mul (show 2-3*x ≤ 101/100 by linarith)
    (pow_le_pow_left₀ (abs_nonneg _) hv 2) (sq_nonneg _) (by norm_num)
  rw [sq_abs] at h1
  have h2 : 33/100 ≤ (2+3*x)*(U x)^2 := by
    have hh := mul_le_mul (show 299/100 ≤ 2+3*x by linarith only [hxl])
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 33308/100000) hul 2)
      (by positivity) (by linarith)
    exact le_trans (by norm_num) hh
  have h3 : (2+3*x)*(U x)^2+x^2-4/9 ≤ 4*d^2 := by
    have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx.radius 2)
      (show 1+(x-1/3) ≤ 101/100 by linarith only [hxu]) (by linarith only [hxl]) (sq_nonneg _)
    rw [sq_abs] at hh
    unfold U
    linarith only [hh,sq_nonneg d]
  unfold Test at he
  rw [ht,mul_pow,hr] at he
  have h4 := mul_le_mul_of_nonneg_right h2 h0.le
  have h5 : 0 ≤ 134*d^2-33/100*q+101/100*(54/100*q+152/100*d)^2 := by
    linarith only [h1,h3,h4,he]
  have h6 : 0 ≤ 139*d^2-33/100*q+60/100*q^2 := by
    linarith only [h5,sq_nonneg (54/100*q-152/100*d),sq_nonneg q,sq_nonneg d]
  linarith only [h6,hd.sq,hq,hd.pos,mul_le_mul_of_nonneg_right hQ h0.le]


def ratio (x t : ℝ) := t / U x

lemma ratio_id (hd : Tiny d) (hx : Band d x) (t : ℝ) :
    U x * ratio x t = t ∧ U x * (ratio x t)^2 = t^2/U x := by
  have h := u_pos hd hx
  unfold ratio
  constructor <;> field_simp

lemma ratio_lb (hd : Tiny d) (hx : Band d x) (ht : 328/1000 ≤ t) :
    98/100 ≤ ratio x t := by
  unfold ratio
  apply (le_div_iff₀ (u_pos hd hx)).mpr
  linarith only [ht,(hx.bounds hd).2.2.2]

lemma ratio_gap {r q : ℝ} (hd : Tiny d) (hx : Band d x)
    (hr : 98/100 ≤ r) (hrr : r ≤ ratio x t)
    (hq : 73/100*d ≤ q) (ht : t^2/U x - U x * r^2 ≤ q+7*d^2) :
    0 ≤ t-U x*r ∧ t-U x*r ≤ 54/100*q := by
  have h0 : 0 < q := by linarith only [hq,hd.pos]
  have h1 := mul_le_mul_of_nonneg_left hrr (u_pos hd hx).le
  rw [(ratio_id hd hx t).1] at h1
  have h2 : (ratio x t+r)*(t-U x*r) = t^2/U x - U x*r^2 := by
    rw [← (ratio_id hd hx t).2]
    linear_combination - (ratio x t+r) * (ratio_id hd hx t).1
  refine ⟨sub_nonneg.mpr h1,?_⟩
  linarith only [ht,h2,h0,hq,hd.sq,mul_le_mul_of_nonneg_right
    (show 196/100 ≤ ratio x t+r by linarith only [hr,hrr]) (sub_nonneg.mpr h1)]

lemma near_difference {r q : ℝ} (hd : Tiny d) (hy : Band d y) (hz : Band d z)
    (hr : 98/100 ≤ r) (hr' : r ≤ 1)
    (hu : 0 ≤ u-U y*r ∧ u-U y*r ≤ 54/100*q)
    (hv : 0 ≤ v-U z*r ∧ v-U z*r ≤ 54/100*q) :
    |u-v| ≤ 54/100*q+152/100*d := by
  have h1 : |U y-U z| ≤ 152/100*d := by
    rw [abs_le]
    unfold U
    constructor <;> linarith only [hy.hi,hy.lo,hz.hi,hz.lo,hd.pos]
  have h2 := mul_le_mul h1 hr' (show 0 ≤ r by linarith) (by linarith only [hd.pos])
  rw [← abs_of_nonneg (show 0 ≤ r by linarith),← abs_mul] at h2
  rw [abs_le] at h2 ⊢
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,h2.1,h2.2]

lemma high_conflict (h : Cone d x y z) (ht : 328/1000 ≤ t)
    (hu : 328/1000 ≤ u) (hv : 328/1000 ≤ v)
    (hp : U x/3 ≤ t^2) (hn : t^2/U x + u^2/U y + v^2/U z ≤ 1+7*d^2)
    (ha : Test d x t u v) (hb : Test d y u v t) (hc : Test d z v t u) : False := by
  obtain ⟨hx,hy,hz⟩ := h.bands
  have hd := h.tiny
  let r := min (ratio x t) (min (ratio y u) (ratio z v))
  let q := 1-r^2
  have hr : 98/100 ≤ r := le_min (ratio_lb hd hx ht)
    (le_min (ratio_lb hd hy hu) (ratio_lb hd hz hv))
  have hr1 : r ≤ ratio x t := min_le_left _ _
  have hr2 : r ≤ ratio y u := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ ratio z v := (min_le_right _ _).trans (min_le_right _ _)
  have aux {a b : ℝ} (he : Band d a) (hh : r ≤ ratio a b) :
      U a*r^2 ≤ b^2/U a := by
    rw [← (ratio_id hd he b).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hh 2) (u_pos hd he).le
  have hu1 := aux hx hr1
  have hu2 := aux hy hr2
  have hu3 := aux hz hr3
  have hi : 1 ≤ U x+U y+U z := by unfold U; linarith only [h.upper]
  have hq1 : (U y+U z)*q ≥ d/2-7*d^2 := by
    have hi' : U x+d/2 ≤ t^2/U x := by
      rw [← show 1/3=U x+d/2 by unfold U; linarith only [h.first]]
      exact (le_div_iff₀ (u_pos hd hx)).mpr (by linarith only [hp])
    unfold q
    linarith only [hi,hi',hu2,hu3,hn]
  have hq0 : 0 < q := by
    by_contra! hq
    linarith only [hq1,hd.pos,hd.sq,mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg (u_pos hd hy).le (u_pos hd hz).le) hq]
  have hq : 73/100*d ≤ q := by
    have ha : U y+U z ≤ 668/1000 := by
      linarith only [(hy.bounds hd).2.2.2,(hz.bounds hd).2.2.2]
    linarith only [hq1,hd.sq,hd.pos,mul_le_mul_of_nonneg_right ha hq0.le]
  have hr' : r ≤ 1 := by unfold q at hq0; nlinarith only [hq0]
  have hQ : q ≤ 5/100 := by
    unfold q
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 98/100) hr 2]
  have hs : r^2 ≤ U x*r^2 + U y*r^2 + U z*r^2 := by
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg r)]
  have g1 := ratio_gap hd hx hr hr1 hq (by unfold q; linarith only [hs,hn,hu2,hu3])
  have g2 := ratio_gap hd hy hr hr2 hq (by unfold q; linarith only [hs,hn,hu1,hu3])
  have g3 := ratio_gap hd hz hr hr3 hq (by unfold q; linarith only [hs,hn,hu1,hu2])
  have hrq : r^2 = 1-q := by unfold q; ring
  rcases min_choice (ratio x t) (min (ratio y u) (ratio z v)) with h1|h1
  · have he : t=U x*r := by rw [show r=ratio x t from h1,(ratio_id hd hx t).1]
    exact large_fails hd hx hq hQ hrq he (near_difference hd hy hz hr hr' g2 g3) ha
  · rcases min_choice (ratio y u) (ratio z v) with h2|h2
    · have he : u=U y*r := by rw [show r=ratio y u from h1.trans h2,(ratio_id hd hy u).1]
      exact large_fails hd hy hq hQ hrq he (near_difference hd hz hx hr hr' g3 g1) hb
    · have he : v=U z*r := by rw [show r=ratio z v from h1.trans h2,(ratio_id hd hz v).1]
      exact large_fails hd hz hq hQ hrq he (near_difference hd hx hy hr hr' g1 g2) hc

/-- Scalar exclusion. The lower bound on the normalized energy and
the auxiliary two-sided estimate on the total are unnecessary. -/
theorem scalar_conflict (h : Cone d x y z) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : U x/3 ≤ t^2) (hn : t^2/U x + u^2/U y + v^2/U z ≤ 1+7*d^2)
    (ha : Test d x t u v) (hb : Test d y u v t) (hc : Test d z v t u) : False := by
  have hd := h.tiny
  obtain ⟨hx,hy,hz⟩ := h.bands
  have ht' : 333/1000 ≤ t := by
    by_contra! hn'
    linarith only [hp,(hx.bounds hd).2.2.1,pow_lt_pow_left₀ hn' ht (show 2 ≠ 0 by decide)]
  have hu' : t^2 ≤ U x+3*d^2 := by
    have hu'' : 0 ≤ u^2/U y := div_nonneg (sq_nonneg _) (u_pos hd hy).le
    have hv'' : 0 ≤ v^2/U z := div_nonneg (sq_nonneg _) (u_pos hd hz).le
    have ha' : t^2/U x ≤ 1+7*d^2 := by linarith
    linarith only [(div_le_iff₀ (u_pos hd hx)).mp ha',
      mul_le_mul_of_nonneg_right (hx.bounds hd).2.2.2 (sq_nonneg d),sq_nonneg d]
  have hT := (count_total h hn).1
  rcases le_total u v with h0|h0
  · have h1 := crossing hd hy hv ht (by linarith only [hT]) hb
    rw [mul_comm v t] at h1
    rcases split_cross hd ht' hu h0 h1 with h2|h2
    · exact small_fails h ht' hu hv (h0.trans h2) h2 hu' hb
    · exact high_conflict h (by linarith only [ht']) h2 (h2.trans h0) hp hn ha hb hc
  · have h1 := crossing hd hz ht hu (by linarith only [hT]) hc
    rcases split_cross hd ht' hv h0 h1 with h2|h2
    · exact small_fails h ht' hu hv h2 (h0.trans h2) hu' hb
    · exact high_conflict h (by linarith only [ht']) (h2.trans h0) h2 hp hn ha hb hc

#print axioms cone_entry
#print axioms scalar_conflict
end RA18.NearTetra

