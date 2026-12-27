module
public import RA18.SphereCut
@[expose] public section

/-! The strict spectral threshold and the weak correlation tests are complementary. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def Strict (B : Mat) := ∀ w : Vec, w ≠ 0 → w ⬝ᵥ w < 3*((B *ᵥ w) ⬝ᵥ (B *ᵥ w))

def StrictWinner {ι : Type} (A : Frame ι 3) := ∃ e : Idx ↪ ι, Strict (rows A e)

variable {A : Mat} {x y z : ℝ} {a b c : Vec}

lemma Strict.floor (h : Strict A) : floorAt 3 A := by
  intro w
  by_cases hw : w=0
  · simp [hw]
  push_cast
  exact (h w hw).le

lemma Strict.transpose (h : Strict A) : Strict Aᵀ := by
  have hd := isUnit_iff_ne_zero.mpr (floor_iff_inverse.mp h.floor).1
  intro v hv
  let u := A⁻¹ *ᵥ v
  have he : A *ᵥ u=v := by rw [show u=A⁻¹ *ᵥ v from rfl,mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
  have hx : u ≠ 0 := fun hh => hv (by rw [← he,hh,mulVec_zero])
  have hp := h u hx
  rw [he] at hp
  have ht : (Aᵀ *ᵥ v) ⬝ᵥ u=v ⬝ᵥ v := by rw [mulVec_transpose,← dotProduct_mulVec,he]
  have hh := cs (Aᵀ *ᵥ v) u
  rw [ht] at hh
  have hn : Aᵀ *ᵥ v ≠ 0 := by
    intro hn
    rw [hn,zero_dotProduct] at ht
    exact (self_pos hv).ne ht
  apply lt_of_mul_lt_mul_right _ (self_pos hv).le
  linarith only [hh,mul_lt_mul_of_pos_left hp (self_pos hn)]

def QF (x y z p q r : ℝ) := 2*(p^2+q^2+r^2)+6*(p*q*x+p*r*y+q*r*z)
def StrictQ (x y z : ℝ) := ∀ p q r, (p=0 → q=0 → r=0 → False) → 0 < QF x y z p q r

lemma strict_schur (hx : |x| < 2/3) (hf : F x y z < 4/9) : StrictQ x y z := by
  intro p q r hn
  have hh := pow_lt_pow_left₀ hx (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at hh
  have hd : 0 < 4-9*x^2 := by linarith only [hh]
  have hr : 0 < 16-36*F x y z := by linarith only [hf]
  have h1 := mul_nonneg hd.le (sq_nonneg (2*p+3*x*q+3*y*r))
  have h2 := sq_nonneg ((4-9*x^2)*q+(6*z-9*x*y)*r)
  have h3 := mul_nonneg hr.le (sq_nonneg r)
  by_contra! hg
  have h4 := mul_nonpos_of_nonneg_of_nonpos hd.le hg
  unfold QF at h4
  unfold F at h3 hr
  have hr0 : r=0 := by
    by_contra h
    linarith only [h1,h2,h4,mul_pos hr (sq_pos_of_ne_zero h)]
  subst r
  have hq0 : q=0 := by
    by_contra h
    have he := sq_pos_of_ne_zero (mul_ne_zero hd.ne' h)
    linarith only [h1,h4,he]
  subst q
  have hp0 : p=0 := by unfold QF at hg; nlinarith only [hg]
  exact hn hp0 rfl rfl

lemma StrictQ.conditions (h : StrictQ x y z) : |x| < 2/3 ∧ F x y z < 4/9 := by
  let D := 4-9*x^2
  have he := h (-(3*x)/2) 1 0 (by norm_num)
  unfold QF at he
  have hd : 0 < D := by unfold D; linarith only [he]
  have hx : |x| < 2/3 := by nlinarith only [he,sq_abs x]
  let q := -(6*z-9*x*y)
  let p := -(3*x*q+3*y*D)/2
  have hu := h p q D (fun _ _ hh => hd.ne' hh)
  have hid : 2*D*QF x y z p q D=(16-36*F x y z)*D^2 := by
    unfold QF p q D F
    ring
  have hpos : 0 < 16-36*F x y z := by
    apply pos_of_mul_pos_left _ (sq_nonneg D)
    rw [← hid]
    exact mul_pos (by linarith only [hd]) hu
  exact ⟨hx,by linarith only [hpos]⟩

lemma strict_iff (ha : unitVec a) (hb : unitVec b) (hc : unitVec c) :
    Strict (tri a b c) ↔ StrictQ (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c) := by
  unfold unitVec at ha hb hc
  constructor
  · intro h p q r hn
    have hn' : (![p,q,r]:Vec) ≠ 0 := by
      intro he
      exact hn (congrFun he 0) (congrFun he 1) (congrFun he 2)
    have ht := h.transpose _ hn'
    rw [tri_trans,lin_square,ha,hb,hc] at ht
    rw [show (![p,q,r]:Vec) ⬝ᵥ ![p,q,r]=p*p+q*q+r*r by simp [dotProduct,Fin.sum_univ_three]] at ht
    simp at ht
    unfold QF
    linarith only [ht]
  · intro h
    rw [← transpose_transpose (tri a b c)]
    apply Strict.transpose
    intro w hw
    rw [tri_trans,lin_square,ha,hb,hc]
    have hp := h (w 0) (w 1) (w 2) (fun h1 h2 h3 => hw (by ext i; fin_cases i <;> assumption))
    unfold QF at hp
    rw [show w ⬝ᵥ w=(w 0)^2+(w 1)^2+(w 2)^2 by simp [dotProduct,Fin.sum_univ_three,pow_two]]
    linarith only [hp]

variable {ι : Type} {B : Frame ι 3}

lemma strict_members (ha : Members B a) (hb : Members B b) (hc : Members B c)
    (hw : Strict (tri a b c)) : StrictWinner B := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  have ht : Strict (tri (B i) (B j) (B k)) := by
    intro w hn
    specialize hw w hn
    rw [tri_energy] at hw ⊢
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      simpa only [neg_dotProduct,neg_sq] using hw
  let f := ![i,j,k]
  have he (l : Fin 3) : (tri (B i) (B j) (B k)) l = B (f l) := by fin_cases l <;> rfl
  have hinj : Function.Injective f := by
    intro m n hmn
    by_contra h
    have h' : (tri (B i) (B j) (B k)) m = (tri (B i) (B j) (B k)) n := by rw [he,hmn,he]
    exact (floor_iff_inverse.mp ht.floor).1 (Matrix.det_zero_of_row_eq h h')
  let e : Fin 3 ↪ ι := ⟨f,hinj⟩
  exact ⟨e,by rw [show rows B e = tri (B i) (B j) (B k) by ext l m; exact (congrFun (he l) m).symm]; exact ht⟩

theorem no_strict (hu : UnitFamily B) : ¬StrictWinner B ↔ WeakMiss B := by
  constructor
  · intro h a b c ha hb hc hx
    by_contra! hf
    exact h (strict_members ha hb hc ((strict_iff (ha.unit hu) (hb.unit hu)
      (hc.unit hu)).mpr (strict_schur hx hf)))
  · rintro h ⟨e,he⟩
    rw [show rows B e=tri (B (e 0)) (B (e 1)) (B (e 2)) by ext i j; fin_cases i <;> rfl] at he
    obtain ⟨hx,hf⟩ := ((strict_iff (hu _) (hu _) (hu _)).mp he).conditions
    exact hf.not_ge (h _ _ _ (member B _) (member B _) (member B _) hx)

#print axioms no_strict
end RA18.Sphere
