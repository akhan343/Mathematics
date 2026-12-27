module
public import RA18.NearTetraAxis
public import RA18.Descent
@[expose] public section

/-! Moving between the scalar inequalities and vectors in a unit frame. -/
open Matrix Finset
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1000000
set_option linter.style.longLine false

abbrev Vec := Fin 3 → ℝ

def Lin (a b c : Vec) (x y z : ℝ) : Vec := x • a + y • b + z • c

def tri (a b c : Vec) : Frame (Fin 3) 3 := Matrix.of ![a,b,c]

def Vol (a b c : Vec) := (tri a b c).det ^ 2

def unitVec (a : Vec) := a ⬝ᵥ a = 1

def Members {ι : Type} (A : Frame ι 3) (a : Vec) := ∃ i, a=A i ∨ a= -(A i)

def UnitFamily {ι : Type} (A : Frame ι 3) := ∀ i, unitVec (A i)

def Top {ι : Type} (A : Frame ι 3) (a b c : Vec) :=
  ∀ i j k, Vol (A i) (A j) (A k) ≤ Vol a b c

def Winner {ι : Type} (A : Frame ι 3) := ∃ e : Fin 3 ↪ ι, floorAt 3 (rows A e)

def Miss {ι : Type} (A : Frame ι 3) := ∀ a b c : Vec,
  Members A a → Members A b → Members A c → |a ⬝ᵥ b| < 2/3 →
    4/9 < F (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c)

def WeakMiss {ι : Type} (A : Frame ι 3) := ∀ a b c : Vec,
  Members A a → Members A b → Members A c → |a ⬝ᵥ b| < 2/3 →
    4/9 ≤ F (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c)

def Tight {ι : Type} (A : Frame ι 3) := ∃ a b c : Vec,
  Members A a ∧ Members A b ∧ Members A c ∧ |a ⬝ᵥ b| ≤ 1/3 ∧
    |a ⬝ᵥ c| ≤ 1/3 ∧ |b ⬝ᵥ c| ≤ 1/3

variable {ι : Type} {A : Frame ι 3} {a b c v : Vec} {x y z d : ℝ}

lemma Miss.weak (h : Miss A) : WeakMiss A :=
  fun a b c ha hb hc hx => (h a b c ha hb hc hx).le

lemma member (A : Frame ι 3) (i : ι) : Members A (A i) := ⟨i,Or.inl rfl⟩

lemma Members.neg (h : Members A a) : Members A (-a) := by
  obtain ⟨i,h|h⟩ := h
  · exact ⟨i,Or.inr (by rw [h])⟩
  · exact ⟨i,Or.inl (by rw [h,neg_neg])⟩

lemma Members.unit (h : Members A a) (hu : UnitFamily A) : unitVec a := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact hu i
  · unfold unitVec
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact hu i

lemma cs (a b : Vec) : (a ⬝ᵥ b)^2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ a b

lemma corr_bound (ha : unitVec a) (hb : unitVec b) : |a ⬝ᵥ b| ≤ 1 := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by norm_num) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h1
  have h2 := cs a b
  rw [show a ⬝ᵥ a=1 from ha,show b ⬝ᵥ b=1 from hb] at h2
  linarith

lemma lin_dot (a b c v : Vec) (x y z : ℝ) :
    Lin a b c x y z ⬝ᵥ v = x*(a ⬝ᵥ v)+y*(b ⬝ᵥ v)+z*(c ⬝ᵥ v) := by
  simp only [Lin,add_dotProduct,smul_dotProduct,smul_eq_mul]

lemma lin_square (a b c : Vec) (x y z : ℝ) :
    Lin a b c x y z ⬝ᵥ Lin a b c x y z =
      x^2*(a ⬝ᵥ a)+y^2*(b ⬝ᵥ b)+z^2*(c ⬝ᵥ c) +
        2*(x*y*(a ⬝ᵥ b)+x*z*(a ⬝ᵥ c)+y*z*(b ⬝ᵥ c)) := by
  simp only [Lin,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm b a,dotProduct_comm c b,dotProduct_comm c a]
  ring

lemma tri_trans (a b c v : Vec) :
    (tri a b c)ᵀ *ᵥ v = Lin a b c (v 0) (v 1) (v 2) := by
  funext i
  simp [tri,mulVec,Lin,dotProduct,Fin.sum_univ_three]
  ring

lemma tri_energy (a b c v : Vec) :
    ((tri a b c) *ᵥ v) ⬝ᵥ ((tri a b c) *ᵥ v) =
      (a ⬝ᵥ v)^2+(b ⬝ᵥ v)^2+(c ⬝ᵥ v)^2 := by
  simp [tri,mulVec,dotProduct,Fin.sum_univ_three,pow_two]

lemma schur (hx : |x| < 2/3) (hf : F x y z ≤ 4/9) (p q r : ℝ) :
    p^2+q^2+r^2 ≤ 3*(p^2+q^2+r^2+2*(p*q*x+p*r*y+q*r*z)) := by
  have h := pow_lt_pow_left₀ hx (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h
  have hd : 0 < 4-9*x^2 := by linarith
  have hf' : 0 ≤ 16-36*F x y z := by linarith
  apply le_of_mul_le_mul_left _ hd
  have h1 := mul_nonneg hd.le (sq_nonneg (2*p+3*x*q+3*y*r))
  have h2 := sq_nonneg ((4-9*x^2)*q+(6*z-9*x*y)*r)
  have h3 := mul_nonneg hf' (sq_nonneg r)
  unfold F at h3
  linarith only [h1,h2,h3]

lemma good_triple (ha : unitVec a) (hb : unitVec b) (hc : unitVec c)
    (hx : |a ⬝ᵥ b| < 2/3) (hf : F (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c) ≤ 4/9) :
    floorAt 3 (tri a b c) := by
  rw [← transpose_transpose (tri a b c)]
  apply floor_transpose
  intro w
  unfold unitVec at ha hb hc
  rw [tri_trans,lin_square,ha,hb,hc]
  have hw : w ⬝ᵥ w=(w 0)^2+(w 1)^2+(w 2)^2 := by simp [dotProduct,Fin.sum_univ_three,pow_two]
  rw [hw]
  push_cast
  linarith only [schur hx hf (w 0) (w 1) (w 2)]

lemma winner_of_members (ha : Members A a) (hb : Members A b) (hc : Members A c)
    (hw : floorAt 3 (tri a b c)) : Winner A := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  have ht : floorAt 3 (tri (A i) (A j) (A k)) := by
    intro w
    specialize hw w
    rw [tri_energy] at hw ⊢
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      simpa only [neg_dotProduct,neg_sq] using hw
  let f := ![i,j,k]
  have he (l : Fin 3) : (tri (A i) (A j) (A k)) l = A (f l) := by fin_cases l <;> rfl
  have hinj : Function.Injective f := by
    intro m n hmn
    by_contra h
    have h' : (tri (A i) (A j) (A k)) m = (tri (A i) (A j) (A k)) n := by rw [he,hmn,he]
    exact (floor_iff_inverse.mp ht).1 (Matrix.det_zero_of_row_eq h h')
  let e : Fin 3 ↪ ι := ⟨f,hinj⟩
  exact ⟨e,by rw [show rows A e = tri (A i) (A j) (A k) by ext l m; exact (congrFun (he l) m).symm]; exact ht⟩

lemma missing (hu : UnitFamily A) (hw : ¬Winner A) : Miss A := by
  intro a b c ha hb hc hx
  by_contra! h
  exact hw (winner_of_members ha hb hc
    (good_triple (ha.unit hu) (hb.unit hu) (hc.unit hu) hx h))

lemma small_wins (hu : UnitFamily A) (ha : Members A a) (hb : Members A b) (hc : Members A c)
    (h1 : |a ⬝ᵥ b| ≤ 1/3) (h2 : |a ⬝ᵥ c| ≤ 1/3) (h3 : |b ⬝ᵥ c| ≤ 1/3) :
    Winner A := by
  apply winner_of_members ha hb hc
  apply good_triple (ha.unit hu) (hb.unit hu) (hc.unit hu) (by linarith)
  have h := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
      h3 (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at h
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hq := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hr := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at hp hq hr
  unfold F
  linarith only [hp,hq,hr,(abs_le.mp h).1]


lemma tight_wins (hu : UnitFamily A) (ht : Tight A) : Winner A := by
  obtain ⟨_,_,_,ha,hb,hc,h1,h2,h3⟩ := ht
  exact small_wins hu ha hb hc h1 h2 h3

lemma tight_iff {p q r : ℝ} (hp : |p| ≤ 1/3) (hq : |q| ≤ 1/3) (hr : |r| ≤ 1/3)
    (hf : 4/9 ≤ F p q r) :
    |p|=1/3 ∧ |q|=1/3 ∧ |r|=1/3 ∧ p*q*r= -(1/27) := by
  have h := mul_le_mul (mul_le_mul hp hq (abs_nonneg _) (by norm_num))
      hr (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at h
  have hp' := pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hq' := pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hp' hq' hr'
  unfold F at hf
  have hp'' : p^2=(1/3:ℝ)^2 := by linarith only [hf,hp',hq',hr',(abs_le.mp h).1]
  have hq'' : q^2=(1/3:ℝ)^2 := by linarith only [hf,hp',hq',hr',(abs_le.mp h).1]
  have hr'' : r^2=(1/3:ℝ)^2 := by linarith only [hf,hp',hq',hr',(abs_le.mp h).1]
  have aux {x : ℝ} (hx : x^2=(1/3:ℝ)^2) : |x|=1/3 := by
    have h1 := congrArg Real.sqrt hx
    simpa [Real.sqrt_sq_eq_abs] using h1
  exact ⟨aux hp'',aux hq'',aux hr'',by linarith only [hf,hp',hq',hr',(abs_le.mp h).1]⟩

lemma WeakMiss.forbid (h : WeakMiss A) (ha : Members A a) (hb : Members A b)
    (hc : Members A c) (h1 : |a ⬝ᵥ b| < 1/3) (h2 : |a ⬝ᵥ c| ≤ 1/3)
    (h3 : |b ⬝ᵥ c| ≤ 1/3) : False := by
  exact h1.ne (tight_iff h1.le h2 h3 (h _ _ _ ha hb hc (by linarith))).1

lemma vol_gram (ha : unitVec a) (hb : unitVec b) (hc : unitVec c) :
    Vol a b c = 1-(a ⬝ᵥ b)^2-(a ⬝ᵥ c)^2-(b ⬝ᵥ c)^2+
      2*(a ⬝ᵥ b)*(a ⬝ᵥ c)*(b ⬝ᵥ c) := by
  have h : Vol a b c = ((tri a b c)*(tri a b c)ᵀ).det := by
    rw [det_mul,det_transpose,Vol,pow_two]
  rw [h,det_fin_three]
  have he (i j : Fin 3) : ((tri a b c)*(tri a b c)ᵀ) i j =
      (tri a b c) i ⬝ᵥ (tri a b c) j := by rfl
  simp only [he]
  unfold unitVec at ha hb hc
  simp only [show tri a b c 0=a from rfl,show tri a b c 1=b from rfl,show tri a b c 2=c from rfl,
    ha,hb,hc,dotProduct_comm b a,dotProduct_comm c b,dotProduct_comm c a]
  ring

lemma vol_swap (a b c : Vec) : Vol a b c=Vol b a c := by
  simp [Vol,tri,det_fin_three]
  ring

lemma vol_rot (a b c : Vec) : Vol a b c=Vol b c a := by
  simp [Vol,tri,det_fin_three]
  ring

lemma vol_flip (a b c : Vec) : Vol (-a) b c=Vol a b c := by
  simp [Vol,tri,det_fin_three]
  ring

lemma members_max (ht : Top A a b c) {e f g : Vec} (he : Members A e)
    (hf : Members A f) (hg : Members A g) : Vol e f g ≤ Vol a b c := by
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  have he' : Vol e f g = Vol (A i) f g := by rcases hi with rfl|rfl; rfl; exact vol_flip _ _ _
  rw [he',vol_rot]
  have hf' : Vol f g (A i) = Vol (A j) g (A i) := by rcases hj with rfl|rfl; rfl; exact vol_flip _ _ _
  rw [hf',vol_rot]
  rcases hk with rfl|rfl
  · exact ht k i j
  · rw [vol_flip]; exact ht k i j

lemma vol_lin (a b c : Vec) (x y z : ℝ) :
    Vol (Lin a b c x y z) b c = x^2*Vol a b c ∧
    Vol a (Lin a b c x y z) c = y^2*Vol a b c ∧
    Vol a b (Lin a b c x y z) = z^2*Vol a b c := by
  have h1 : (tri (Lin a b c x y z) b c).det = x*(tri a b c).det := by
    simp [Lin,tri,det_fin_three]
    ring
  have h2 : (tri a (Lin a b c x y z) c).det = y*(tri a b c).det := by
    simp [Lin,tri,det_fin_three]
    ring
  have h3 : (tri a b (Lin a b c x y z)).det = z*(tri a b c).det := by
    simp [Lin,tri,det_fin_three]
    ring
  simp only [Vol,h1,h2,h3,mul_pow,and_self]

lemma repr (h : 0 < Vol a b c) (v : Vec) : ∃ x y z, v=Lin a b c x y z := by
  have hn : (tri a b c)ᵀ.det ≠ 0 := by
    rw [det_transpose]
    intro he
    simp [Vol,he] at h
  let w := (tri a b c)ᵀ⁻¹ *ᵥ v
  refine ⟨w 0,w 1,w 2,?_⟩
  rw [← tri_trans]
  unfold w
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mulVec]

lemma coeffs (ha : Members A a) (hb : Members A b) (hc : Members A c)
    (ht : Top A a b c) (hv : Members A v) (h : 0 < Vol a b c)
    (hl : v=Lin a b c x y z) : |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 := by
  obtain ⟨h1,h2,h3⟩ := vol_lin a b c x y z
  rw [← hl] at h1 h2 h3
  have aux {r : ℝ} (hr : r^2 * Vol a b c ≤ Vol a b c) : |r| ≤ 1 := by
    have hs : r^2 ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact hr) h
    by_contra! he
    have he' := pow_lt_pow_left₀ he (by norm_num) (show 2 ≠ 0 by decide)
    rw [sq_abs] at he'
    linarith
  exact ⟨aux (h1.symm.le.trans (members_max ht hv hb hc)),
    aux (h2.symm.le.trans (members_max ht ha hv hc)),aux (h3.symm.le.trans (members_max ht ha hb hv))⟩

structure Main (A : Frame ι 3) (a b c : Vec) (x y z : ℝ) : Prop where
  isUnit : UnitFamily A
  mem1 : Members A a
  mem2 : Members A b
  mem3 : Members A c
  volume : Top A a b c
  p1 : b ⬝ᵥ c= -x
  p2 : c ⬝ᵥ a= -y
  p3 : a ⬝ᵥ b= -z
  bound : x ≤ 1/3+1/2000
  ord : y ≤ x
  least : |z| ≤ y
  strict : 1/3 < x
  fails : WeakMiss A

lemma Main.unit1 (h : Main A a b c x y z) : a ⬝ᵥ a=1 := h.mem1.unit h.isUnit
lemma Main.unit2 (h : Main A a b c x y z) : b ⬝ᵥ b=1 := h.mem2.unit h.isUnit
lemma Main.unit3 (h : Main A a b c x y z) : c ⬝ᵥ c=1 := h.mem3.unit h.isUnit

lemma Main.fail (h : Main A a b c x y z) : 4/9 ≤ F (-x) (-y) (-z) := by
  have hx : |b ⬝ᵥ c| < 2/3 := by
    have hx0 := ((abs_nonneg _).trans h.least).trans h.ord
    rw [h.p1,abs_neg,abs_of_nonneg hx0]
    linarith only [h.bound]
  have he := h.fails b c a h.mem2 h.mem3 h.mem1 hx
  rw [h.p1,h.p2,dotProduct_comm b a,h.p3] at he
  unfold F at *
  linarith

lemma Main.tiny (h : Main A a b c x y z) : Tiny (x-1/3) :=
  (cone_entry h.ord h.least h.bound h.strict h.fail).1

lemma Main.low (h : Main A a b c x y z) : 1-4*(x-1/3)^2 < x+y+z :=
  (cone_entry h.ord h.least h.bound h.strict h.fail).2.2

lemma Main.bands (h : Main A a b c x y z) :
    Band (x-1/3) x ∧ Band (x-1/3) y ∧ Band (x-1/3) z :=
  initial_band h.tiny (by ring) h.ord ((le_abs_self _).trans h.least) h.low

lemma Main.vol_pos (h : Main A a b c x y z) : 0 < Vol a b c := by
  rw [vol_gram h.unit1 h.unit2 h.unit3,h.p3,h.p1,dotProduct_comm a c,h.p2]
  obtain ⟨e1,e2,e3⟩ := h.bands
  obtain ⟨x0,x1,_⟩ := e1.bounds h.tiny
  obtain ⟨y0,y1,_⟩ := e2.bounds h.tiny
  obtain ⟨z0,z1,_⟩ := e3.bounds h.tiny
  have he := mul_le_mul (mul_le_mul x1 y1 (by linarith) (by norm_num))
    z1 (by linarith) (by norm_num)
  linarith only [he,pow_le_pow_left₀ (by linarith : 0 ≤ x) x1 2,
    pow_le_pow_left₀ (by linarith : 0 ≤ y) y1 2,pow_le_pow_left₀ (by linarith : 0 ≤ z) z1 2]

#print axioms Main.vol_pos
end RA18.NearTetra
