module
public import RA18.NearTetraGeometry
@[expose] public section

/-! The three half-sums as a nearly orthogonal basis. -/
open Matrix Finset
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1000000
set_option linter.style.longLine false

def mid (a b : Vec) : Vec := (1/2:ℝ) • (a+b)

def axis (a b y : Vec) := mid a b ⬝ᵥ y

variable {ι : Type} {A : Frame ι 3} {a b c v : Vec} {x y z d : ℝ}

lemma axis_eq (a b v : Vec) : axis a b v = (a ⬝ᵥ v + b ⬝ᵥ v)/2 := by
  simp only [axis,mid,smul_dotProduct,add_dotProduct,smul_eq_mul]
  ring

lemma mid_square (ha : unitVec a) (hb : unitVec b) (h : a ⬝ᵥ b= -x) :
    mid a b ⬝ᵥ mid a b=U x := by
  unfold unitVec at ha hb
  simp only [mid,U,smul_dotProduct,dotProduct_smul,smul_eq_mul,add_dotProduct,
    dotProduct_add,dotProduct_comm b a,ha,hb,h]
  ring

lemma Main.mid_gram (h : Main A a b c x y z) :
    let k := (1-x-y-z)/4
    (mid b c ⬝ᵥ mid c a=k) ∧ (mid b c ⬝ᵥ mid a b=k) ∧ (mid c a ⬝ᵥ mid a b=k) := by
  simp only [mid,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    add_dotProduct,dotProduct_add,dotProduct_comm b a,dotProduct_comm c b,
    h.unit1,h.unit2,h.unit3,h.p1,h.p2,h.p3]
  constructor
  · ring
  constructor <;> ring

lemma Main.error (h : Main A a b c x y z) :
    |(1-x-y-z)/4| ≤ 375/1000000 := by
  rw [abs_le]
  constructor <;> linarith only [h.low,h.tiny.sq,h.tiny.small,h.ord,h.bound,(le_abs_self _).trans h.least]

lemma Main.norm_bound (h : Main A a b c x y z) (l m n e : ℝ)
    (he : |(1-x-y-z)/4| ≤ e) :
    let w := Lin (mid b c) (mid c a) (mid a b) l m n
    |w ⬝ᵥ w - (l^2*U x+m^2*U y+n^2*U z)| ≤ 2*e*(l^2+m^2+n^2) := by
  intro w
  obtain ⟨h1,h2,h3⟩ := h.mid_gram
  unfold w
  rw [lin_square,mid_square h.unit2 h.unit3 h.p1,mid_square h.unit3 h.unit1 h.p2,
    mid_square h.unit1 h.unit2 h.p3,h1,h2,h3]
  have hm : |l*m+l*n+m*n| ≤ l^2+m^2+n^2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (l+m),sq_nonneg (l-m),sq_nonneg (l+n),
      sq_nonneg (l-n),sq_nonneg (m+n),sq_nonneg (m-n)]
  have hn := mul_le_mul he hm (abs_nonneg _) ((abs_nonneg _).trans he)
  rw [← abs_mul] at hn
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hn]

lemma Main.rough_bounds (h : Main A a b c x y z) (l m n : ℝ) :
    let w := Lin (mid b c) (mid c a) (mid a b) l m n
    332/1000*(l^2+m^2+n^2) ≤ w ⬝ᵥ w ∧ w ⬝ᵥ w ≤ 335/1000*(l^2+m^2+n^2) := by
  intro w
  obtain ⟨hx,hy,hz⟩ := h.bands
  have hlo {t : ℝ} (hb : Band (x-1/3) t) (f : ℝ) :=
    mul_le_mul_of_nonneg_left (hb.bounds h.tiny).2.2.1 (sq_nonneg f)
  have hhi {t : ℝ} (hb : Band (x-1/3) t) (f : ℝ) :=
    mul_le_mul_of_nonneg_left (hb.bounds h.tiny).2.2.2 (sq_nonneg f)
  have hb := abs_le.mp (h.norm_bound l m n _ h.error)
  unfold w
  constructor <;> linarith only [hb.1,hb.2,hlo hx l,hlo hy m,hlo hz n,hhi hx l,hhi hy m,
    hhi hz n,sq_nonneg l,sq_nonneg m,sq_nonneg n]

lemma cs3 (l m n u v w : ℝ) :
    (l*u+m*v+n*w)^2 ≤ (l*l+m*m+n*n)*(u*u+v*v+w*w) := by
  simpa [dotProduct,Fin.sum_univ_three] using cs ![l,m,n] ![u,v,w]

lemma Main.total (h : Main A a b c x y z) (hv : unitVec v) :
    332/1000 ≤ (axis b c v)^2 + (axis c a v)^2 + (axis a b v)^2 ∧
    (axis b c v)^2 + (axis c a v)^2 + (axis a b v)^2 ≤ 335/1000 := by
  unfold unitVec at hv
  unfold axis
  constructor
  · obtain ⟨f,g,j,he⟩ := repr h.vol_pos v
    let l := g+j-f
    let m := j+f-g
    let n := f+g-j
    have hw : Lin (mid b c) (mid c a) (mid a b) l m n = v := by
      rw [he]
      funext i
      simp [l,m,n,Lin,mid]
      ring
    have h1 := (h.rough_bounds l m n).1
    rw [hw,hv] at h1
    have h2 := lin_dot (mid b c) (mid c a) (mid a b) v l m n
    rw [hw,hv] at h2
    have h3 := cs3 l m n (mid b c ⬝ᵥ v) (mid c a ⬝ᵥ v) (mid a b ⬝ᵥ v)
    rw [← h2] at h3
    linarith only [h3,mul_le_mul_of_nonneg_right h1 (show 0 ≤
      (mid b c ⬝ᵥ v)^2+(mid c a ⬝ᵥ v)^2+(mid a b ⬝ᵥ v)^2 by positivity)]
  · let l := mid b c ⬝ᵥ v
    let m := mid c a ⬝ᵥ v
    let n := mid a b ⬝ᵥ v
    have h1 := cs (Lin (mid b c) (mid c a) (mid a b) l m n) v
    rw [lin_dot,hv,mul_one] at h1
    have h2 := h1.trans (h.rough_bounds l m n).2
    change (l*l+m*m+n*n)^2 ≤ 335/1000*(l^2+m^2+n^2) at h2
    change l^2+m^2+n^2 ≤ _
    by_contra! ht
    linarith only [h2,mul_pos (show 0 < l^2+m^2+n^2 by linarith) (sub_pos.mpr ht)]

lemma Main.normalized (h : Main A a b c x y z) (hv : unitVec v)
    (he : x+y+z ≤ 1) :
    (axis b c v)^2/U x+(axis c a v)^2/U y+(axis a b v)^2/U z ≤
      1+7*(x-1/3)^2 := by
  let l := ratio x (axis b c v)
  let m := ratio y (axis c a v)
  let n := ratio z (axis a b v)
  let T := (axis b c v)^2/U x+(axis c a v)^2/U y+(axis a b v)^2/U z
  let w := Lin (mid b c) (mid c a) (mid a b) l m n
  obtain ⟨hx,hy,hz⟩ := h.bands
  have hd := h.tiny
  have h1 : l^2*U x+m^2*U y+n^2*U z=T := by
    unfold l m n T
    rw [mul_comm _ (U x),mul_comm _ (U y),mul_comm _ (U z),
      (ratio_id hd hx _).2,(ratio_id hd hy _).2,(ratio_id hd hz _).2]
  have h2 : w ⬝ᵥ v=T := by
    unfold w
    rw [lin_dot,← h1]
    change l*axis b c v + m*axis c a v+n*axis a b v=l^2*U x+m^2*U y+n^2*U z
    unfold l m n
    linear_combination - ratio x (axis b c v) * (ratio_id hd hx (axis b c v)).1 -
      ratio y (axis c a v) * (ratio_id hd hy (axis c a v)).1 -
      ratio z (axis a b v) * (ratio_id hd hz (axis a b v)).1
  have h3 : 2*(l^2+m^2+n^2) ≤ 7*T := by
    rw [← h1]
    linarith only [mul_le_mul_of_nonneg_left (hx.bounds hd).2.2.1 (sq_nonneg l),
      mul_le_mul_of_nonneg_left (hy.bounds hd).2.2.1 (sq_nonneg m),
      mul_le_mul_of_nonneg_left (hz.bounds hd).2.2.1 (sq_nonneg n),
      sq_nonneg l,sq_nonneg m,sq_nonneg n]
  have h4 : |(1-x-y-z)/4| ≤ (x-1/3)^2 := by
    rw [abs_le]
    constructor <;> linarith only [he,h.low,sq_nonneg (x-1/3)]
  have h5 := (abs_le.mp (h.norm_bound l m n _ h4)).2
  rw [h1] at h5
  have h6 := cs w v
  rw [h2,show v ⬝ᵥ v=1 from hv,mul_one] at h6
  change w ⬝ᵥ w-T ≤ _ at h5
  change T ≤ _
  by_contra! ht
  have ht' : 0 < T := by linarith only [ht,sq_nonneg (x-1/3)]
  linarith only [h5,h6,mul_le_mul_of_nonneg_right h3 (sq_nonneg (x-1/3)),
    mul_pos ht' (sub_pos.mpr ht)]

#print axioms Main.total
#print axioms Main.normalized
end RA18.NearTetra
