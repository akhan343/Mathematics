module
public import RA18.SphereRanges
@[expose] public section

/-! Dyadic Gram boxes, deletions and metric controls. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

noncomputable def seg (u : I) : Segment := ⟨val u.lo,val u.hi⟩

structure IB where
  x : I
  y : I
  z : I

noncomputable def box (r : IB) : Box := ⟨seg r.x,seg r.y,seg r.z⟩

def material (r : IB) : IM :=
  ![![lit 1,-r.x,-r.y],![-r.x,lit 1,-r.z],![-r.y,-r.z,lit 1]]
def ss (r : IB) := square r.x+square r.y+square r.z
def xyz (r : IB) := r.x*r.y*r.z
def cutRange (u v : I) := I.mk u.lo v.hi
def delta (r : IB) :=
  meet (lit 1-ss r-lit 2*xyz r) (cutRange (ratio 12 25) (ratio 16 27))
def necessary (r : IB) := ss r + lit 3*xyz r

def alive (r : IB) : Bool :=
  decide ((ratio 2003 6000).lo < r.x.hi ∧ r.y.lo ≤ r.x.hi ∧ r.z.lo ≤ r.y.hi ∧
    -r.z.hi ≤ r.y.hi ∧ (delta r).lo ≤ (delta r).hi ∧ threshold.lo ≤ (necessary r).hi)

def capRad (r : IB) := lit 3 * invI (delta r)
def capI (r : IB) := meet (lit 3 - sqrtI (capRad r)) (cutRange half (ratio 3 4))

abbrev ISite := I × I
def plain (x : I) : ISite := (x,square x)
def ctrl (x : I) : Idx → ISite :=
  let u := exactI x.lo
  let v := exactI x.hi
  ![plain u,(half*(u+v),u*v),plain v]

def denI (p q r : ISite) := lit 1-p.2-q.2-r.2-lit 2*p.1*q.1*r.1
def adjI (p q r : ISite) : IM :=
  let a := p.1+q.1*r.1
  let b := q.1+p.1*r.1
  let c := r.1+p.1*q.1
  ![![lit 1-r.2,a,b],![a,lit 1-q.2,c],![b,c,lit 1-p.2]]

def adjBox (r : IB) := adjI (plain r.x) (plain r.y) (plain r.z)
def inverseI (r : IB) := scale (invI (delta r)) (adjBox r)

def all3 (f : Idx → Bool) := (List.finRange 3).all f
def controlsI (r : IB) (test : IM → Bool) : Bool :=
  all3 fun i => all3 fun j => all3 fun k =>
    let a := ctrl r.x i
    let b := ctrl r.y j
    let c := ctrl r.z k
    let d := denI a b c
    decide (0 < d.lo) && test (scale (invI d) (adjI a b c))

def FitsSite (A : ISite) (p : Site) := Holds A.1 p.1 ∧ Holds A.2 p.2

variable {x y z : ℝ} {r : IB} {p q w : Site} {u v t : ISite} {X Y : I}

lemma all3_iff {f : Idx → Bool} : all3 f=true ↔ ∀ i, f i=true := by
  simp [all3,List.all_eq_true]

lemma Holds.interval (hx : Holds X x) (hy : Holds Y y) (h : x ≤ y) : X.lo ≤ Y.hi :=
  val_le.mp (hx.1.trans (h.trans hy.2))

lemma Holds.strict (hx : Holds X x) (hy : Holds Y y) (h : x < y) : X.lo < Y.hi :=
  val_lt.mp (hx.1.trans_lt (h.trans_le hy.2))

lemma Holds.mono {a b : ℝ} (ha : Holds X a) (hb : Holds Y b) (h : a ≤ x) (g : x ≤ b) :
    Holds (cutRange X Y) x := ⟨ha.1.trans h,g.trans hb.2⟩

structure Within (r : IB) (x y z : ℝ) : Prop where
  hx : Holds r.x x
  hy : Holds r.y y
  hz : Holds r.z z
  hd : Domain x y z

lemma inside (hb : (box r).has x y z) (hd : Domain x y z) : Within r x y z :=
  ⟨hb.1,hb.2.1,hb.2.2,hd⟩

lemma Within.gram (h : Within r x y z) : Fits (material r) (G x y z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h1 | exact h.hx.neg | exact h.hy.neg | exact h.hz.neg

lemma Within.ss (h : Within r x y z) : Holds (ss r) (x^2+y^2+z^2) :=
  (h.hx.square.add h.hy.square).add h.hz.square

lemma Within.d (h : Within r x y z) : Holds (delta r) (D x y z) := by
  have ha : Holds (ratio 12 25) (12/25) := by simpa using hold_ratio 12 25 (by decide)
  have hb : Holds (ratio 16 27) (16/27) := by simpa using hold_ratio 16 27 (by decide)
  apply Holds.meet _ (ha.mono hb h.hd.lo h.hd.hi.le)
  have he : D x y z=1-(x^2+y^2+z^2)-2*(x*y*z) := by unfold D; ring
  rw [he]
  exact (h1.sub h.ss).sub (h2.mul ((h.hx.mul h.hy).mul h.hz))

theorem Within.alive (h : Within r x y z) : alive r = true := by
  have hh : Holds (ratio 2003 6000) (2003/6000) := by simpa using hold_ratio 2003 6000 (by decide)
  have hn : Holds (necessary r) (x^2+y^2+z^2+3*x*y*z) := by
    rw [show 3*x*y*z=3*(x*y*z) by ring]
    exact h.ss.add (h3.mul ((h.hx.mul h.hy).mul h.hz))
  have he := abs_le.mp h.hd.third
  exact decide_eq_true ⟨hh.strict h.hx (by linarith only [h.hd.big]),
    h.hy.interval h.hx h.hd.order,h.hz.interval h.hy he.2,h.hz.neg.interval h.hy (by linarith only [he]),
    h.d.interval h.d le_rfl,hfour.interval hn h.hd.fail⟩

lemma Within.cap (h : Within r x y z) (hd : 0 < (delta r).lo) (hr : 0 ≤ (capRad r).lo) :
    Holds (capI r) (cap x y z) := by
  have ha : Holds half (1/2) := by simpa using hhalf
  have hb : Holds (ratio 3 4) (3/4) := by simpa using hold_ratio 3 4 (by decide)
  apply Holds.meet _ (ha.mono hb h.hd.caps.1 h.hd.caps.2)
  rw [Sphere.cap,div_eq_mul_inv]
  exact h3.sub ((h3.mul (h.d.inv hd)).sqrt hr)

lemma holds_plain (h : Holds X x) : FitsSite (plain X) (pt x) := ⟨h,h.square⟩

lemma ctrl_ok (X : I) (i : Idx) : FitsSite (ctrl X i) (node (seg X) i) := by
  fin_cases i
  · exact holds_plain (hold_exact X.lo)
  · constructor
    · change Holds _ ((val X.lo+val X.hi)/2)
      rw [div_eq_inv_mul]
      exact hhalf.mul ((hold_exact _).add (hold_exact _))
    · exact (hold_exact _).mul (hold_exact _)
  · exact holds_plain (hold_exact X.hi)

lemma den_ok (h : FitsSite u p) (g : FitsSite v q) (f : FitsSite t w) :
    Holds (denI u v t) (den p q w) :=
  (((h1.sub h.2).sub g.2).sub f.2).sub (((h2.mul h.1).mul g.1).mul f.1)

lemma adj_ok (h : FitsSite u p) (g : FitsSite v q) (f : FitsSite t w) :
    Fits (adjI u v t) (adj p q w) := by
  have h0 := h.1.add (g.1.mul f.1)
  have h1' := g.1.add (h.1.mul f.1)
  have h2' := f.1.add (h.1.mul g.1)
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1' | exact h2' | exact h1.sub h.2 | exact h1.sub g.2 | exact h1.sub f.2

lemma Within.inverse (h : Within r x y z) (hd : 0 < (delta r).lo) :
    Fits (inverseI r) (H x y z) := by
  rw [inverse_H h.hd]
  exact (adj_ok (holds_plain h.hx) (holds_plain h.hy) (holds_plain h.hz)).scale (h.d.inv hd)

theorem controlsI_sound {test : IM → Bool} {P : Mat → Prop} (hc : controlsI r test=true)
    (hs : ∀ N M, Fits N M → Mᵀ=M → test N=true → P M) : AtControls (box r) P := by
  simp only [controlsI,all3_iff,Bool.and_eq_true,decide_eq_true_eq] at hc
  intro i j k
  obtain ⟨hd,ht⟩ := hc i j k
  have hf := ctrl_ok r.x i
  have hg := ctrl_ok r.y j
  have hh := ctrl_ok r.z k
  have he := den_ok hf hg hh
  refine ⟨(val_pos.mpr hd).trans_le he.1,hs _ _ ((adj_ok hf hg hh).scale (he.inv hd)) ?_ ht⟩
  rw [transpose_smul,adj_symm]

#print axioms Within.alive
#print axioms controlsI_sound
end RA18.Sphere.Fixed
