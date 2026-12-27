module
public import RA18.SharpPath
@[expose] public section
/-! Sharp five-direction threshold. Scalar inequalities for signed triangles. -/
open Matrix Finset
noncomputable section
namespace RA18.Coherence
namespace Sharp

def c : ℝ := Real.sqrt 3 / 3
abbrev d : ℝ := 1/3
abbrev k : ℝ := 3*c-1
lemma csq : 3*c^2 = 1 := by
  unfold c
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
lemma clo : 57/100 < c := by
  have h : 0 ≤ c := by unfold c; positivity
  nlinarith only [h,csq]
lemma chi : c < 7/12 := by nlinarith only [csq]
lemma clo' : d ≤ c := by unfold d; linarith only [clo]
lemma cpos : 0 < c := by linarith only [clo]
lemma kpos : 1/2 < k := by unfold k; linarith only [clo]

private lemma q1 {x a b l h : ℝ} (hx : l ≤ x) (hx' : x ≤ h)
    (hl : defect l a b ≤ 4/9) (hr : defect h a b ≤ 4/9) :
    defect x a b ≤ 4/9 := by
  rcases (hx.trans hx').eq_or_lt with he|he
  · rwa [show x = l by linarith only [hx,hx',he]]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  have h1 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx')
  have h2 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx)
  have h3 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  have h4 := mul_nonneg (sub_nonneg.mpr he.le) h3
  unfold defect at *
  linarith only [h1,h2,h4]

private lemma q2 {x a b l h : ℝ} (hx : l ≤ x) (hx' : x ≤ h)
    (hl : defect a l b ≤ 4/9) (hr : defect a h b ≤ 4/9) :
    defect a x b ≤ 4/9 := by
  have he (u v w : ℝ) : defect u v w = defect v u w := by unfold defect; ring
  rw [he] at hl hr ⊢
  exact q1 hx hx' hl hr

private lemma q3 {x a b l h : ℝ} (hx : l ≤ x) (hx' : x ≤ h)
    (hl : defect a b l ≤ 4/9) (hr : defect a b h ≤ 4/9) :
    defect a b x ≤ 4/9 := by
  have he (u v w : ℝ) : defect u v w = defect w v u := by unfold defect; ring
  rw [he] at hl hr ⊢
  exact q1 hx hx' hl hr

lemma big_box {x y z : ℝ} (a : d ≤ x) (a' : x ≤ c) (b : d ≤ y)
    (b' : y ≤ c) (h : d ≤ z) (h' : z ≤ c) : defect x y z ≤ 4/9 := by
  have h3 := congrArg (fun x => c*x) csq
  apply q1 a a' <;> apply q2 b b' <;> apply q3 h h' <;>
    unfold defect <;> (try unfold d) <;> linarith only [csq,h3,clo,chi]

lemma mixed_box {x y z : ℝ} (a : 0 ≤ x) (a' : x ≤ d) (b : 0 ≤ y)
    (b' : y ≤ d) (h : d ≤ z) (h' : z ≤ c) : defect x y z ≤ 4/9 := by
  apply q1 a a' <;> apply q2 b b' <;> apply q3 h h' <;>
    unfold defect <;> (try unfold d) <;> linarith only [csq,clo,chi]

lemma small_box {x y z : ℝ} (a : |x| ≤ d) (b : |y| ≤ d) (h : |z| ≤ d) :
    defect x y z ≤ 4/9 := by
  have h1 := sq_le_sq.mpr (a.trans (le_abs_self _))
  have h2 := sq_le_sq.mpr (b.trans (le_abs_self _))
  have h3 := sq_le_sq.mpr (h.trans (le_abs_self _))
  have hd : 0 ≤ d := by norm_num [d]
  have hm : |x*y*z| ≤ d*d*d := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul a b (abs_nonneg _) hd) h (abs_nonneg _) (mul_nonneg hd hd)
  have hn := (neg_le_abs (x*y*z)).trans hm
  unfold defect
  unfold d at h1 h2 h3 hn
  linarith only [h1,h2,h3,hn]

lemma better {a b z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ d)
    (hb : d ≤ b) (hb' : b ≤ c) (hz : d ≤ z) (hz' : z ≤ c)
    (h : 4/9 < defect a b z) : c+d+k*a < b+z := by
  by_contra! hn
  let y := b+z-c
  have hy : 0 ≤ y := by unfold y; unfold d at *; linarith only [hb,hz,chi]
  have hy' : y ≤ d+k*a := by unfold y; linarith only [hn]
  have he : defect a c y ≤ 4/9 := by
    apply q3 hy hy'
    · apply q1 ha ha' <;> unfold defect <;> (try unfold d) <;> linarith only [csq]
    have h0 := mul_nonneg ha (sub_nonneg.mpr ha')
    have hc := congrArg (fun x => x*a) csq
    have hh := mul_nonneg (show 0 ≤ 2-3*c by linarith only [chi]) h0
    unfold defect k d at *
    linarith only [csq,hc,hh]
  have h1 := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hz')
  have h2 := mul_nonneg (show 0 ≤ 2+3*a by linarith only [ha]) h1
  unfold defect at h he
  unfold y at he
  linarith only [h2,h,he]

lemma lower {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : d ≤ e) (he' : e ≤ c) (h : 4/9 < defect (-a) (-b) (-e)) :
    c+d < a+b+e := by
  by_contra! hn
  have hh := mul_nonneg (show 0 ≤ 2-3*e by linarith only [he',chi]) (mul_nonneg ha hb)
  have h1 := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he')
  have h2 := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ c+d-e+(a+b) by linarith only [hn,ha,hb])
  unfold defect at h
  unfold d at h1 h2
  linarith only [h,hh,h1,h2,csq]

abbrev V := Fin 3 → ℝ
abbrev U := Fin 5 → V
abbrev gram (u : U) (i j : Fin 5) := u i ⬝ᵥ u j

structure Bad (u : U) : Prop where
  unit : ∀ i, gram u i i = 1
  bound : ∀ i j, i ≠ j → |gram u i j| ≤ c
  fail : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    4/9 < defect (gram u i j) (gram u i l) (gram u j l)

def negIf (s : Bool) (v : V) := if s then -v else v
def transform (u : U) (p : Fin 5 → Fin 5) (f : Fin 5 → Bool) : U := fun i => negIf (f i) (u (p i))

lemma abs_flip (a b : Bool) (u v : V) : |negIf a u ⬝ᵥ negIf b v| = |u ⬝ᵥ v| := by
  cases a <;> cases b <;> simp [negIf]

lemma inv_flip (a b r : Bool) (u v w : V) :
    defect (negIf a u ⬝ᵥ negIf b v) (negIf a u ⬝ᵥ negIf r w) (negIf b v ⬝ᵥ negIf r w) =
    defect (u ⬝ᵥ v) (u ⬝ᵥ w) (v ⬝ᵥ w) := by
  cases a <;> cases b <;> cases r <;> simp [negIf,defect]

variable {u : U}

lemma Bad.shift (h : Bad u) {p : Fin 5 → Fin 5} (hp : Function.Injective p) (s : Fin 5 → Bool) :
    Bad (transform u p s) := by
  constructor
  · intro i
    have hz := h.unit (p i)
    unfold gram transform
    cases s i <;> simp [negIf] <;> exact hz
  · intro i j hij
    rw [gram,transform,transform,abs_flip]
    exact h.bound _ _ (hp.ne hij)
  intro i j l hij hil hjl
  simp only [gram,transform,inv_flip]
  exact h.fail _ _ _ (hp.ne hij) (hp.ne hil) (hp.ne hjl)

inductive Tag where
  | M | m | P | p
  deriving DecidableEq, Repr
open Tag
def Tag.pos : Tag → Bool
  | M | m => false
  | P | p => true
def Tag.big : Tag → Bool
  | M | P => true
  | m | p => false
def Tag.rev : Tag → Tag
  | M => P
  | P => M
  | p => m
  | m => p

structure Mark (t : Tag) (x : ℝ) : Prop where
  cap : |x| ≤ c
  sign : (if t.pos then x else -x) = |x|
  side : if t.big then d ≤ |x| else |x| ≤ d

variable {t t' t'' : Tag} {x y z : ℝ}

lemma Mark.upper (h : Mark t x) : |x| ≤ c := h.cap
lemma Mark.nonneg (h : Mark t x) (hp : t.pos = true) : 0 ≤ x := by
  have hh := h.sign
  rw [hp] at hh
  exact (show x = |x| from hh) ▸ abs_nonneg x
lemma Mark.nonpos (h : Mark t x) (hp : t.pos = false) : x ≤ 0 := by
  have hh := h.sign
  rw [hp] at hh
  have he : -x = |x| := hh
  linarith only [he,abs_nonneg x]
lemma Mark.large (h : Mark t x) (hp : t.big = true) : d ≤ |x| := by
  simpa only [hp,ite_true] using h.side
lemma Mark.small (h : Mark t x) (hp : t.big = false) : |x| ≤ d := by
  simpa only [hp,Bool.false_eq_true,ite_false] using h.side

lemma Mark.reverse (h : Mark t x) : Mark t.rev (-x) := by
  refine ⟨by simpa using h.cap,?_,?_⟩
  · have hh := h.sign
    cases t <;> simp [Tag.pos,Tag.rev] at hh ⊢ <;> assumption
  have hh := h.side
  cases t <;> simpa [Tag.big,Tag.rev] using hh

lemma Mark.sym {v w : V} (h : Mark t (v ⬝ᵥ w)) : Mark t (w ⬝ᵥ v) := by
  rw [dotProduct_comm]; exact h

lemma Mark.flip {v w : V} (h : Mark t (v ⬝ᵥ w)) (a b : Bool) :
    Mark (if a = b then t else t.rev) (negIf a v ⬝ᵥ negIf b w) := by
  cases a <;> cases b <;> simp [negIf] <;> first | exact h | exact h.reverse

lemma split_edge (h : |x| ≤ c) : Mark M x ∨ Mark m x ∨ Mark P x ∨ Mark p x := by
  rcases le_total x 0 with hs|hs
  · rcases le_total d |x| with ht|ht
    · exact Or.inl ⟨h,(abs_of_nonpos hs).symm,ht⟩
    · exact Or.inr (Or.inl ⟨h,(abs_of_nonpos hs).symm,ht⟩)
  rcases le_total d |x| with ht|ht
  · exact Or.inr (Or.inr (Or.inl ⟨h,(abs_of_nonneg hs).symm,ht⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h,(abs_of_nonneg hs).symm,ht⟩))

lemma split_minus (h : |x| ≤ c) (hs : x ≤ 0) : Mark M x ∨ Mark m x := by
  rcases le_total d |x| with ht|ht
  · exact Or.inl ⟨h,(abs_of_nonpos hs).symm,ht⟩
  · exact Or.inr ⟨h,(abs_of_nonpos hs).symm,ht⟩

lemma pos_defect (a : Mark t x) (b : Mark t' y) (f : Mark t'' z)
    (hs : ((t.pos == t'.pos) == t''.pos) = true) :
    defect x y z = defect |x| |y| |z| := by
  rw [← a.sign,← b.sign,← f.sign]
  cases hx : t.pos <;> cases hy : t'.pos <;> cases hz : t''.pos <;>
    simp [hx,hy,hz,defect] at hs ⊢

lemma all_small (h : 4/9 < defect x y z) (a : Mark t x) (b : Mark t' y) (f : Mark t'' z)
    (hx : t.big = false) (hy : t'.big = false) (hz : t''.big = false) : False :=
  h.not_ge (small_box (a.small hx) (b.small hy) (f.small hz))

lemma all_large (h : 4/9 < defect x y z) (a : Mark t x) (b : Mark t' y) (f : Mark t'' z)
    (hx : t.big = true) (hy : t'.big = true) (hz : t''.big = true)
    (hs : ((t.pos == t'.pos) == t''.pos) = true) : False := by
  rw [pos_defect a b f hs] at h
  exact h.not_ge (big_box (a.large hx) a.cap (b.large hy) b.cap (f.large hz) f.cap)

lemma mixed (h : 4/9 < defect x y z) (a : Mark t x) (b : Mark t' y) (f : Mark t'' z)
    (hx : t.big = false) (hy : t'.big = false) (hz : t''.big = true)
    (hs : ((t.pos == t'.pos) == t''.pos) = true) : False := by
  rw [pos_defect a b f hs] at h
  exact h.not_ge (mixed_box (abs_nonneg _) (a.small hx) (abs_nonneg _) (b.small hy) (f.large hz) f.cap)


lemma Bad.nonpositive (h : Bad u) (hs : ∀ i j, i ≠ j → gram u i j ≤ 0) : False := by
  let cost i j := (gram u i j)^2 + c * gram u i j
  have row (i) : ∑ j, cost i j ≤ 1+c := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hd : cost i i = 1+c := by simp [cost,h.unit]
    rw [hd]
    apply add_le_of_le_of_nonpos le_rfl
    refine sum_nonpos fun j hj => ?_
    have hij := (mem_erase.mp hj).1.symm
    have hh := (abs_le.mp (h.bound i j hij)).1
    unfold cost
    linarith only [mul_nonpos_of_nonpos_of_nonneg (hs i j hij)
      (show 0 ≤ gram u i j + c by linarith only [hh])]
  have he := sum_le_sum (s := univ) fun i _ => row i
  simp only [cost,gram,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num at he
  linarith only [he,chi,welch u h.unit,mul_nonneg cpos.le (pair_sum u)]

lemma Mark.large_neg (h : Mark M x) : x ≤ -d := by
  have he := h.large rfl
  rw [abs_of_nonpos (h.nonpos rfl)] at he
  linarith only [he]

lemma Mark.large_lo (h : Mark M x) : -c ≤ x := (abs_le.mp h.cap).1

lemma strong (h : 4/9 < defect x y z) (a : Mark p x) (b : Mark M y) (f : Mark M z) :
    c+d+k*x < -y-z := by
  rw [pos_defect a b f rfl] at h
  have hh := better (abs_nonneg _) (a.small rfl) (b.large rfl) b.cap (f.large rfl) f.cap h
  simpa only [abs_of_nonneg (a.nonneg rfl),abs_of_nonpos (b.nonpos rfl),
    abs_of_nonpos (f.nonpos rfl),sub_eq_add_neg] using hh

lemma strong' (h : 4/9 < defect x y z) (a : Mark m x) (b : Mark M y) (f : Mark P z) :
    c+d+k*(-x) < -y+z := by
  rw [pos_defect a b f rfl] at h
  have hh := better (abs_nonneg _) (a.small rfl) (b.large rfl) b.cap (f.large rfl) f.cap h
  simpa only [abs_of_nonpos (a.nonpos rfl),abs_of_nonpos (b.nonpos rfl),
    abs_of_nonneg (f.nonneg rfl)] using hh

lemma Bad.sum5 (h : Bad u) (w : Fin 5 → ℝ) :
    0 ≤ (∑ i, (w i)^2) + 2 * (w 0*w 1*gram u 0 1 + w 0*w 2*gram u 0 2 +
      w 0*w 3*gram u 0 3 + w 0*w 4*gram u 0 4 + w 1*w 2*gram u 1 2 +
      w 1*w 3*gram u 1 3 + w 1*w 4*gram u 1 4 + w 2*w 3*gram u 2 3 +
      w 2*w 4*gram u 2 4 + w 3*w 4*gram u 3 4) := by
  have hc := self_nn (∑ i, w i • u i)
  rw [sum_dotProduct] at hc
  have hn (i) : (w i • u i) ⬝ᵥ (∑ j, w j • u j) =
      ∑ j, w i * w j * gram u i j := by
    rw [dotProduct_sum]
    exact sum_congr rfl fun j _ => by rw [smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  have sym (i j) : gram u j i = gram u i j := dotProduct_comm _ _
  simp only [hn] at hc
  simp only [Fin.sum_univ_succ,h.unit] at hc ⊢
  norm_num only [Fin.reduceSucc] at hc ⊢
  rw [sym 0 1,sym 0 2,sym 0 3,sym 0 4,sym 1 2,sym 1 3,sym 1 4,
    sym 2 3,sym 2 4,sym 3 4] at hc
  linarith only [hc]

lemma Bad.sum4 (h : Bad u) :
    -2 ≤ gram u 0 1+gram u 0 2+gram u 0 3+gram u 1 2+gram u 1 3+gram u 2 3 := by
  have hh := h.sum5 ![1,1,1,1,0]
  norm_num [Fin.sum_univ_succ] at hh
  linarith only [hh]

lemma Bad.sum_all (h : Bad u) :
    -(5/2) ≤ gram u 0 1+gram u 0 2+gram u 0 3+gram u 0 4+
      gram u 1 2+gram u 1 3+gram u 1 4+gram u 2 3+gram u 2 4+gram u 3 4 := by
  have hh := h.sum5 ![1,1,1,1,1]
  norm_num [Fin.sum_univ_succ] at hh
  linarith only [hh]


lemma clique (h : Bad u)
    (a : Mark M (gram u 0 1)) (b : Mark M (gram u 0 2)) (g : Mark M (gram u 0 3))
    (l : Mark M (gram u 1 2)) (e : Mark M (gram u 1 3)) (f : Mark M (gram u 2 3)) : False := by
  have hs := h.sum4
  have h1 := a.large_neg
  have h2 := b.large_neg
  have h3 := g.large_neg
  have h4 := l.large_neg
  have h5 := e.large_neg
  have h6 := f.large_neg
  unfold d at h1 h2 h3 h4 h5 h6
  apply (h.fail 0 1 2 (by decide) (by decide) (by decide)).not_ge
  apply small_box <;> rw [abs_le] <;> unfold d <;> constructor <;>
    linarith only [hs,h1,h2,h3,h4,h5,h6]

lemma single (h : Bad u)
    (a : Mark p (gram u 0 1)) (b : Mark M (gram u 0 2)) (g : Mark M (gram u 0 3))
    (l : Mark M (gram u 1 2)) (e : Mark M (gram u 1 3)) (f : Mark M (gram u 2 3)) : False := by
  have h1 := strong (h.fail 0 1 2 (by decide) (by decide) (by decide)) a b l
  have h2 := strong (h.fail 0 1 3 (by decide) (by decide) (by decide)) a g e
  have h3 := f.large_neg
  unfold d at h1 h2 h3
  linarith only [h1,h2,h3,clo,h.sum4,mul_le_mul_of_nonneg_right kpos.le (a.nonneg rfl)]

lemma path (h : Bad u)
    (a : Mark p (gram u 0 1)) (b : Mark M (gram u 0 2)) (g : Mark M (gram u 0 3))
    (l : Mark p (gram u 1 2)) (e : Mark M (gram u 1 3)) (f : Mark p (gram u 2 3)) : False := by
  have pos {x} (hx : Mark p x) : 0 ≤ 12*x ∧ 12*x ≤ 4 := by
    have hh := (abs_le.mp (hx.small rfl)).2
    unfold d at hh
    constructor <;> linarith only [hh,hx.nonneg rfl]
  have neg {x} (hx : Mark M x) : -7 ≤ 12*x ∧ 12*x ≤ -4 := by
    have hh := hx.large_neg
    unfold d at hh
    constructor <;> linarith only [hh,hx.large_lo,chi]
  have hp := quartic_pos (pos a) (neg b) (neg g) (pos l) (neg e) (pos f)
  have he := gram_quartic (u := fun i => u i.castSucc) (fun i => h.unit i.castSucc)
  have hh := hp.trans_eq he
  norm_num at hh

lemma two (h : Bad u)
    (a : Mark M (gram u 0 1)) (b : Mark p (gram u 0 2)) (g : Mark M (gram u 0 3))
    (l : Mark M (gram u 0 4)) (e : Mark p (gram u 1 2)) (f : Mark M (gram u 1 3))
    (r : Mark M (gram u 1 4)) (s : Mark M (gram u 2 3)) (t : Mark M (gram u 2 4))
    (z : Mark m (gram u 3 4)) : False := by
  have h1 := strong (h.fail 0 2 3 (by decide) (by decide) (by decide)) b g s
  have h2 := strong (h.fail 0 2 4 (by decide) (by decide) (by decide)) b l t
  have h3 := strong (h.fail 1 2 3 (by decide) (by decide) (by decide)) e f s
  have h4 := strong (h.fail 1 2 4 (by decide) (by decide) (by decide)) e r t
  have h5 := a.large_neg
  unfold d at h1 h2 h3 h4 h5
  linarith only [h.sum_all,h1,h2,h3,h4,h5,s.large_lo,t.large_lo,z.nonpos rfl,clo,
    mul_le_mul_of_nonneg_right kpos.le (b.nonneg rfl),mul_le_mul_of_nonneg_right kpos.le (e.nonneg rfl)]


lemma cycle (h : Bad u)
    (a : Mark M (gram u 0 1)) (b : Mark p (gram u 0 2)) (g : Mark p (gram u 0 3))
    (l : Mark M (gram u 0 4)) (e : Mark p (gram u 1 2)) (f : Mark p (gram u 1 3))
    (r : Mark M (gram u 1 4)) (s : Mark M (gram u 2 3)) (t : Mark M (gram u 2 4))
    (z : Mark M (gram u 3 4)) : False := by
  have h1 := strong (h.fail 0 2 4 (by decide) (by decide) (by decide)) b l t
  have h2 := strong (h.fail 0 3 4 (by decide) (by decide) (by decide)) g l z
  have h3 := strong (h.fail 1 2 4 (by decide) (by decide) (by decide)) e r t
  have h4 := strong (h.fail 1 3 4 (by decide) (by decide) (by decide)) f r z
  let T := gram u 0 2 + gram u 0 3 + gram u 1 2 + gram u 1 3
  have ht : T ≤ 4*d := by
    unfold T
    linarith only [(abs_le.mp (b.small rfl)).2,(abs_le.mp (g.small rfl)).2,
      (abs_le.mp (e.small rfl)).2,(abs_le.mp (f.small rfl)).2]
  have hh : 4*(c+d)+k*T < -2*(gram u 0 4+gram u 1 4+gram u 2 4+gram u 3 4) := by
    unfold T
    linarith only [h1,h2,h3,h4]
  have hc : 0 < 2-4*c*k := by unfold k; linarith only [csq,clo]
  have hb := mul_le_mul_of_nonneg_left ht hc.le
  have ha := a.large_neg
  have hs := s.large_neg
  have hw := h.sum5 ![1,1,1,1,4*c]
  norm_num [Fin.sum_univ_succ] at hw
  have hu := mul_lt_mul_of_pos_left hh cpos
  unfold k d T at hb hu
  unfold d at ha hs
  linarith only [hw,hb,hu,ha,hs,csq]

lemma oneLarge (h : Bad u)
    (a : Mark M (gram u 0 1)) (b : Mark m (gram u 0 2)) (g : Mark M (gram u 0 3))
    (l : Mark M (gram u 0 4)) (e : Mark m (gram u 1 2)) (f : Mark M (gram u 1 3))
    (r : Mark M (gram u 1 4)) (s : Mark M (gram u 2 3)) (t : Mark P (gram u 2 4))
    (z : Mark m (gram u 3 4)) : False := by
  have h1 := strong' (h.fail 0 2 4 (by decide) (by decide) (by decide)) b l t
  have h2 := strong' (h.fail 1 2 4 (by decide) (by decide) (by decide)) e r t
  have h3 := strong' (h.fail 3 4 2 (by decide) (by decide) (by decide)) z s.sym t.sym
  rw [show gram u 3 2 = gram u 2 3 from dotProduct_comm _ _,
      show gram u 4 2 = gram u 2 4 from dotProduct_comm _ _] at h3
  have hh := h.fail 2 0 1 (by decide) (by decide) (by decide)
  rw [show gram u 2 0 = gram u 0 2 from dotProduct_comm _ _,
      show gram u 2 1 = gram u 1 2 from dotProduct_comm _ _] at hh
  have h4 := lower (a := -(gram u 0 2)) (b := -(gram u 1 2)) (e := -(gram u 0 1))
    (neg_nonneg.mpr (b.nonpos rfl)) (neg_nonneg.mpr (e.nonpos rfl))
    (by linarith only [a.large_neg]) (by linarith only [a.large_lo]) (by simpa using hh)
  let T := -gram u 0 2 - gram u 1 2 - gram u 3 4
  have ht : T ≤ 1 := by
    unfold T
    apply le_trans (b := 3*d) _ (by norm_num [d])
    linarith only [(abs_le.mp (b.small rfl)).1,(abs_le.mp (e.small rfl)).1,
      (abs_le.mp (z.small rfl)).1]
  have hk : 0 ≤ 8-12*c := by linarith only [chi]
  have hm := mul_le_mul_of_nonneg_left ht hk
  have hw := h.sum5 ![2,2,1,2,1]
  norm_num [Fin.sum_univ_succ] at hw
  have hg := g.large_neg
  have hf := f.large_neg
  unfold d k at h1 h2 h3
  unfold d at h4 hg hf
  unfold T at hm
  linarith only [h1,h2,h3,h4,hm,hw,hg,hf,z.nonpos rfl,(abs_le.mp t.cap).2,clo]

end Sharp
end RA18.Coherence

