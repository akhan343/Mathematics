module
public import RA18.SphereCut
@[expose] public section

/-! Coverage of closed boxes and the tensor Bernstein interpolation principle. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

structure Segment where
  lo : ℝ
  hi : ℝ

structure Box where
  X : Segment
  Y : Segment
  Z : Segment

def Segment.has (S : Segment) (x : ℝ) := S.lo ≤ x ∧ x ≤ S.hi
def Box.has (B : Box) (x y z : ℝ) := B.X.has x ∧ B.Y.has y ∧ B.Z.has z

def seed (i : ℤ) : Segment := ⟨i/32,((i:ℝ)+1)/32⟩
def grid (i j k : ℤ) : Box := ⟨seed i,seed j,seed k⟩

def Segment.child (S : Segment) (b : Bool) : Segment :=
  let m := (S.lo+S.hi)/2
  if b then ⟨m,S.hi⟩ else ⟨S.lo,m⟩

def Box.child (B : Box) (i j k : Bool) : Box := ⟨B.X.child i,B.Y.child j,B.Z.child k⟩

variable {S : Segment} {B : Box} {x y z : ℝ} {i j k : ℤ}

lemma InBox.grid_has (h : InBox i j k x y z) : (grid i j k).has x y z := by
  unfold InBox at h
  simp only [Box.has,Segment.has,grid,seed]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

lemma Segment.has.child (h : S.has x) : ∃ b, (S.child b).has x := by
  rcases le_total x ((S.lo+S.hi)/2) with hx|hx
  · exact ⟨false,h.1,hx⟩
  · exact ⟨true,hx,h.2⟩

theorem Box.has.child (h : B.has x y z) : ∃ i j k, (B.child i j k).has x y z := by
  obtain ⟨i,hi⟩ := h.1.child
  obtain ⟨j,hj⟩ := h.2.1.child
  obtain ⟨k,hk⟩ := h.2.2.child
  exact ⟨i,j,k,hi,hj,hk⟩

def Segment.atT (S : Segment) (t : ℝ) := (1-t)*S.lo+t*S.hi

lemma Segment.has.param (h : S.has x) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x=S.atT t := by
  rcases h.1.eq_or_lt with hx|hx
  · exact ⟨0,le_rfl,zero_le_one,by simp [Segment.atT,hx]⟩
  have ht := sub_pos.mpr (hx.trans_le h.2)
  refine ⟨(x-S.lo)/(S.hi-S.lo),div_nonneg (sub_nonneg.mpr hx.le) ht.le,
    (div_le_one ht).mpr (by linarith [h.2]),?_⟩
  unfold Segment.atT
  field_simp
  ring

/-- A site carries the control value for a variable and for its square. -/
abbrev Site := ℝ × ℝ

def pt (x : ℝ) : Site := (x,x^2)
def node (S : Segment) : Idx → Site :=
  ![pt S.lo,((S.lo+S.hi)/2,S.lo*S.hi),pt S.hi]

def den (u v w : Site) := 1-u.2-v.2-w.2-2*u.1*v.1*w.1
def adj (u v w : Site) : Mat :=
  !![1-w.2, u.1+v.1*w.1, v.1+u.1*w.1;
     u.1+v.1*w.1, 1-v.2, w.1+u.1*v.1;
     v.1+u.1*w.1, w.1+u.1*v.1, 1-u.2]

def metric (u v w : Site) := (den u v w)⁻¹ • adj u v w

def lerp (t a b c : ℝ) := (1-t)^2*a+2*(1-t)*t*b+t^2*c
def meld (t : ℝ) (A B C : Mat) : Mat := (1-t)^2 • A + (2*(1-t)*t) • B + t^2 • C

def Stable (P : ℝ → Mat → Prop) := ∀ {a b c t : ℝ} {A B C : Mat},
  0 ≤ t → t ≤ 1 → P a A → P b B → P c C → P (lerp t a b c) (meld t A B C)

def Net (P : ℝ → Mat → Prop) (u v w : Site) := P (den u v w) (adj u v w)

def Controls (B : Box) (P : ℝ → Mat → Prop) :=
  ∀ i j k, Net P (node B.X i) (node B.Y j) (node B.Z k)

variable {P : ℝ → Mat → Prop}

lemma Stable.alongX (h : Stable P) (hs : S.has x) (v w : Site)
    (hp : ∀ i, Net P (node S i) v w) : Net P (pt x) v w := by
  obtain ⟨t,ht,hu,rfl⟩ := hs.param
  have hd : den (pt (S.atT t)) v w =
      lerp t (den (node S 0) v w) (den (node S 1) v w) (den (node S 2) v w) := by
    simp [den,lerp,pt,node,Segment.atT]
    ring
  have ha : adj (pt (S.atT t)) v w =
      meld t (adj (node S 0) v w) (adj (node S 1) v w) (adj (node S 2) v w) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj,meld,pt,node,Segment.atT] <;> ring
  rw [Net,hd,ha]
  exact h ht hu (hp 0) (hp 1) (hp 2)

lemma Stable.alongY (h : Stable P) (hs : S.has x) (u w : Site)
    (hp : ∀ i, Net P u (node S i) w) : Net P u (pt x) w := by
  obtain ⟨t,ht,hu,rfl⟩ := hs.param
  have hd : den u (pt (S.atT t)) w =
      lerp t (den u (node S 0) w) (den u (node S 1) w) (den u (node S 2) w) := by
    simp [den,lerp,pt,node,Segment.atT]
    ring
  have ha : adj u (pt (S.atT t)) w =
      meld t (adj u (node S 0) w) (adj u (node S 1) w) (adj u (node S 2) w) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj,meld,pt,node,Segment.atT] <;> ring
  rw [Net,hd,ha]
  exact h ht hu (hp 0) (hp 1) (hp 2)

lemma Stable.alongZ (h : Stable P) (hs : S.has x) (u v : Site)
    (hp : ∀ i, Net P u v (node S i)) : Net P u v (pt x) := by
  obtain ⟨t,ht,hu,rfl⟩ := hs.param
  have hd : den u v (pt (S.atT t)) =
      lerp t (den u v (node S 0)) (den u v (node S 1)) (den u v (node S 2)) := by
    simp [den,lerp,pt,node,Segment.atT]
    ring
  have ha : adj u v (pt (S.atT t)) =
      meld t (adj u v (node S 0)) (adj u v (node S 1)) (adj u v (node S 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj,meld,pt,node,Segment.atT] <;> ring
  rw [Net,hd,ha]
  exact h ht hu (hp 0) (hp 1) (hp 2)

theorem Stable.transfer (h : Stable P) (hb : B.has x y z) (hp : Controls B P) :
    P (D x y z) (adj (pt x) (pt y) (pt z)) :=
  h.alongX hb.1 _ _ (fun i => h.alongY hb.2.1 _ _ (fun j => h.alongZ hb.2.2 _ _ (hp i j)))

#print axioms Box.has.child
#print axioms Stable.transfer
end RA18.Sphere
