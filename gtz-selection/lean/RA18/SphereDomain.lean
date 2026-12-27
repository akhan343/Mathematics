module
public import RA18.SphereRoot
@[expose] public section

/-! Orientation, the reference Gram domain and the root grid. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

def G (x y z : ℝ) : Mat := !![1,-x,-y;-x,1,-z;-y,-z,1]
def D (x y z : ℝ) := 1-x^2-y^2-z^2-2*x*y*z
def H (x y z : ℝ) := (G x y z)⁻¹
def cap (x y z : ℝ) := 3-Real.sqrt (3/D x y z)

structure Domain (x y z : ℝ) : Prop where
  big : 1/3+1/2000 < x
  bound : x < 3/4
  order : y ≤ x
  third : |z| ≤ y
  lo : 12/25 ≤ D x y z
  hi : D x y z < 16/27
  fail : 4/9 ≤ x^2+y^2+z^2+3*x*y*z

structure Raw (A : Rows) (a b c : Vec) : Prop where
  ma : Members A a
  mb : Members A b
  mc : Members A c
  top : Top A a b c
  lo : 12/25 ≤ Vol a b c

structure Base (A : Rows) (w : Weights) (a b c : Vec) (x y z : ℝ) : Prop extends Raw A a b c where
  bad : Bad A w
  ab : a ⬝ᵥ b= -x
  ac : a ⬝ᵥ c= -y
  bc : b ⬝ᵥ c= -z
  vol : Vol a b c=D x y z
  dom : Domain x y z

variable {A : Rows} {w : Weights} {a b c : Vec} {x y z : ℝ}

lemma Domain.pos (h : Domain x y z) : 0 < D x y z := by linarith only [h.lo]

lemma Domain.caps (h : Domain x y z) :
    1/2 ≤ cap x y z ∧ cap x y z ≤ 3/4 := by
  have h1 : (3:ℝ)/D x y z ≤ (5/2)^2 := by
    apply (div_le_iff₀ h.pos).mpr
    linarith only [h.lo]
  have h2 : (9/4)^2 ≤ 3/D x y z := by
    apply (le_div_iff₀ h.pos).mpr
    linarith only [h.hi]
  have h0 := Real.sqrt_nonneg (3/D x y z)
  have h3 := Real.sq_sqrt (div_nonneg (by norm_num : (0:ℝ) ≤ 3) h.pos.le)
  unfold cap
  constructor <;> nlinarith only [h0,h1,h2,h3]

lemma detG (x y z : ℝ) : (G x y z).det=D x y z := by
  simp [G,D,Matrix.det_fin_three]
  ring

lemma Raw.swap (h : Raw A a b c) : Raw A b a c := by
  refine ⟨h.mb,h.ma,h.mc,?_,?_⟩
  · intro i j k
    rw [vol_swap b a]
    exact h.top i j k
  · rw [vol_swap]
    exact h.lo

lemma Raw.rot (h : Raw A a b c) : Raw A b c a := by
  refine ⟨h.mb,h.mc,h.ma,?_,?_⟩
  · intro i j k
    rw [← vol_rot a b c]
    exact h.top i j k
  · rw [← vol_rot a b c]
    exact h.lo

lemma Raw.flip (h : Raw A a b c) : Raw A (-a) b c := by
  refine ⟨h.ma.neg,h.mb,h.mc,?_,?_⟩
  · intro i j k
    rw [vol_flip]; exact h.top i j k
  · rw [vol_flip]; exact h.lo

lemma Raw.sort (h : Raw A a b c) :
    ∃ p q r, Raw A p q r ∧ |q ⬝ᵥ r| ≤ |p ⬝ᵥ r| ∧ |p ⬝ᵥ r| ≤ |p ⬝ᵥ q| := by
  have e1 : |b ⬝ᵥ a|=|a ⬝ᵥ b| := by rw [dotProduct_comm]
  have e2 : |c ⬝ᵥ a|=|a ⬝ᵥ c| := by rw [dotProduct_comm]
  have e3 : |c ⬝ᵥ b|=|b ⬝ᵥ c| := by rw [dotProduct_comm]
  rcases le_total |a ⬝ᵥ b| |a ⬝ᵥ c| with h12|h21
  · rcases le_total |a ⬝ᵥ c| |b ⬝ᵥ c| with h23|h32
    · exact ⟨c,b,a,h.swap.rot.rot,e1.le.trans (h12.trans e2.ge),e2.le.trans (h23.trans e3.ge)⟩
    · rcases le_total |a ⬝ᵥ b| |b ⬝ᵥ c| with h13|h31
      · exact ⟨c,a,b,h.rot.rot,h13.trans e3.ge,e3.le.trans (h32.trans e2.ge)⟩
      · exact ⟨a,c,b,h.swap.rot,e3.le.trans h31,h12⟩
  · rcases le_total |b ⬝ᵥ c| |a ⬝ᵥ c| with h32|h23
    · exact ⟨a,b,c,h,h32,h21⟩
    · rcases le_total |b ⬝ᵥ c| |a ⬝ᵥ b| with h31|h13
      · exact ⟨b,a,c,h.swap,h23,h31.trans e1.ge⟩
      · exact ⟨b,c,a,h.rot,e2.le.trans (h21.trans e1.ge),e1.le.trans h13⟩

lemma Raw.big (h : Raw A a b c) (hb : Bad A w)
    (h1 : |b ⬝ᵥ c| ≤ |a ⬝ᵥ c|) (h2 : |a ⬝ᵥ c| ≤ |a ⬝ᵥ b|) :
    1/3+1/2000 < |a ⬝ᵥ b| := by
  by_contra! hn
  have hr : Ready A a b c :=
    ⟨h.ma,h.mb,h.mc,h.top,h1.trans (h2.trans hn),by rw [dotProduct_comm]; exact h2.trans hn,hn⟩
  have h3 := hr.swap.rotate.rotate.weak_ordered hb.unit hb.iso
    (by rw [dotProduct_comm c b]; exact h1) (by rw [dotProduct_comm b a]; exact h2) hb.miss
  rw [dotProduct_comm b a] at h3
  exact hb.fails ⟨a,b,c,h.ma,h.mb,h.mc,h3,h2.trans h3,h1.trans (h2.trans h3)⟩

lemma D_high (hx : 1/3 < x) (hf : 4/9 ≤ x^2+y^2+z^2+3*x*y*z) :
    D x y z < 16/27 := by
  by_contra! hh
  unfold D at hh
  have hp : 1/27 ≤ x*y*z := by linarith only [hh,hf]
  have hu : x^2+2*y*z ≤ 1/3 := by linarith only [hp,hh,sq_nonneg (y-z)]
  linarith only [hp,mul_le_mul_of_nonneg_left hu (show 0 ≤ x by linarith),
    mul_pos (sq_pos_of_pos (sub_pos.mpr hx)) (show 0 < x+2/3 by linarith)]

lemma build_base (h : Raw A a b c) (hb : Bad A w)
    (h1 : a ⬝ᵥ b= -x) (h2 : a ⬝ᵥ c= -y) (h3 : b ⬝ᵥ c= -z)
    (hx : 1/3+1/2000 < x) (hy : y ≤ x) (hz : |z| ≤ y) :
    Base A w a b c x y z := by
  have ha := h.ma.unit hb.unit
  have hh := h.mb.unit hb.unit
  have hc := h.mc.unit hb.unit
  have he : Vol a b c=D x y z := by
    rw [vol_gram ha hh hc,h1,h2,h3,D]; ring
  have hd := h.lo.trans_eq he
  have h0 : 0 ≤ y := (abs_nonneg _).trans hz
  have h4 := corr_bound ha hh
  rw [h1,abs_neg,abs_of_nonneg (h0.trans hy)] at h4
  have h5 : D x y z ≤ (1-x^2)*(1-y^2) := by unfold D; linarith only [sq_nonneg (z+x*y)]
  have h6 : 0 ≤ 1-x^2 := by nlinarith only [h4,h0.trans hy]
  have h7 : x < 3/4 := by
    nlinarith only [hd,h5,mul_nonneg h6 (sq_nonneg y)]
  have h8 : y < 2/3 := by
    by_contra! hn
    have hy' : 1-y^2 ≤ 5/9 := by nlinarith only [hn]
    have hx' : 1-x^2 ≤ 5/9 := by nlinarith only [hn.trans hy]
    linarith only [hd,h5,mul_le_mul_of_nonneg_left hy' h6,hx']
  have ht := hb.miss a c b h.ma h.mc h.mb
    (by rw [h2,abs_neg,abs_of_nonneg h0]; exact h8)
  rw [h1,h2,dotProduct_comm c b,h3,F] at ht
  have hf : 4/9 ≤ x^2+y^2+z^2+3*x*y*z := by linarith only [ht]
  exact ⟨h,hb,h1,h2,h3,he,⟨hx,h7,hy,hz,hd,D_high (by linarith only [hx]) hf,hf⟩⟩

theorem Bad.base (hb : Bad A w) : ∃ a b c x y z, Base A w a b c x y z := by
  obtain ⟨i,j,k,ht,hl⟩ := hb.maximum
  have h : Raw A (A i) (A j) (A k) := ⟨member A i,member A j,member A k,ht,hl⟩
  obtain ⟨a,b,c,hr,h1,h2⟩ := h.sort
  obtain ⟨b',hb',eb⟩ := orient b a
  obtain ⟨c',hc',ec⟩ := orient c a
  have hr' : Raw A a b' c' := by
    rcases hb' with rfl|rfl <;> rcases hc' with rfl|rfl
    · exact hr
    · exact hr.rot.rot.flip.rot
    · exact hr.swap.flip.swap
    · exact hr.swap.flip.swap.rot.rot.flip.rot
  have hz : |-(b' ⬝ᵥ c')| ≤ |a ⬝ᵥ c| := by
    rcases hb' with rfl|rfl <;> rcases hc' with rfl|rfl <;>
      simpa only [neg_dotProduct,dotProduct_neg,abs_neg] using h1
  exact ⟨a,b',c',_,_,_,build_base hr' hb eb ec (by rw [neg_neg]) (hr.big hb h1 h2) h2 hz⟩

lemma Base.mass (h : Base A w a b c x y z) (i : Six) : w i ≤ cap x y z := by
  have ht := h.bad.pivot h.top i
  rw [h.vol] at ht
  have hs : w i ≤ 3 := (single_le_sum (f:=w) (fun j _ => h.bad.iso.nn j) (mem_univ i)).trans_eq
    h.bad.iso.total
  unfold cap
  rw [le_sub_comm]
  exact (Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hs,
    (div_le_iff₀ h.dom.pos).mpr (by linarith only [ht])⟩)

def Initial (i j k : ℤ) : Prop :=
  10 ≤ i ∧ i ≤ 23 ∧ 0 ≤ j ∧ j ≤ i ∧ -j-1 ≤ k ∧ k ≤ j

def InBox (i j k : ℤ) (x y z : ℝ) : Prop :=
  (i:ℝ) ≤ 32*x ∧ 32*x ≤ i+1 ∧ (j:ℝ) ≤ 32*y ∧ 32*y ≤ j+1 ∧
  (k:ℝ) ≤ 32*z ∧ 32*z ≤ k+1

theorem root_cover (h : Domain x y z) :
    ∃ i j k : ℤ, Initial i j k ∧ InBox i j k x y z := by
  let i := ⌊32*x⌋
  let j := ⌊32*y⌋
  let k := ⌊32*z⌋
  obtain ⟨i0,i1⟩ : (i:ℝ) ≤ 32*x ∧ 32*x < i+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  obtain ⟨j0,j1⟩ : (j:ℝ) ≤ 32*y ∧ 32*y < j+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  obtain ⟨k0,k1⟩ : (k:ℝ) ≤ 32*z ∧ 32*z < k+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hz := abs_le.mp h.third
  have hu : i < 24 := by exact_mod_cast (show (i:ℝ) < 24 by linarith only [i0,h.bound])
  have hl : 9 < i := by exact_mod_cast (show 9 < (i:ℝ) by linarith only [i1,h.big])
  have hj : 0 ≤ j := Int.floor_nonneg.mpr (by linarith)
  have hk : -j-2 < k := by exact_mod_cast (show -(j:ℝ)-2 < k by linarith)
  refine ⟨i,j,k,⟨by omega,by omega,hj,?_,by omega,?_⟩,i0,i1.le,j0,j1.le,k0,k1.le⟩
  · exact Int.floor_mono (by linarith only [h.order] : 32*y ≤ 32*x)
  · exact Int.floor_mono (by linarith only [hz.2] : 32*z ≤ 32*y)

#print axioms Bad.base
#print axioms root_cover
end RA18.Sphere
