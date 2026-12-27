module
public import RA18.SphereTree
@[expose] public section

/-! Unbounded signed-integer intervals at scale 2^44. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def Q : ℤ := 2^44

noncomputable def val (a : ℤ) : ℝ := (a:ℝ)/(Q:ℝ)

structure I where
  lo : ℤ
  hi : ℤ

def Holds (u : I) (a : ℝ) := val u.lo ≤ a ∧ a ≤ val u.hi

def exactI (a : ℤ) : I := ⟨a,a⟩
def lit (a : ℤ) := exactI (a*Q)
def ratio (a b : ℤ) : I := ⟨a*Q/b,(a*Q+b-1)/b⟩

instance : Neg I := ⟨fun u => ⟨-u.hi,-u.lo⟩⟩
instance : Add I := ⟨fun u v => ⟨u.lo+v.lo,u.hi+v.hi⟩⟩
instance : Sub I := ⟨fun u v => u + (-v)⟩

def down (n : ℤ) := n/Q
def up (n : ℤ) := -((-n)/Q)

instance : Mul I := ⟨fun u v =>
  let a := u.lo*v.lo
  let b := u.lo*v.hi
  let c := u.hi*v.lo
  let d := u.hi*v.hi
  ⟨down (min (min a b) (min c d)),up (max (max a b) (max c d))⟩⟩

def mag (u : I) := max (-u.lo) u.hi

def square (u : I) : I :=
  let a := max 0 (max u.lo (-u.hi))
  ⟨down (a*a),up (mag u*mag u)⟩

def lowerRoot (n : ℤ) := ((n*Q).toNat.sqrt : ℤ)
def sqrtI (u : I) : I := ⟨lowerRoot u.lo,lowerRoot u.hi+1⟩
def invI (u : I) : I := ⟨Q*Q/u.hi,(Q*Q+u.lo-1)/u.lo⟩
def meet (u v : I) : I := ⟨max u.lo v.lo,min u.hi v.hi⟩
def hull (u v : I) : I := ⟨min u.lo v.lo,max u.hi v.hi⟩

variable {u v w : I} {a b c : ℝ} {m n : ℤ}

lemma QZ : 0 < Q := by decide
lemma QR : (0:ℝ) < Q := by exact_mod_cast QZ

@[simp] lemma val_add (m n : ℤ) : val (m+n)=val m+val n := by simp [val,add_div]
@[simp] lemma val_neg (m : ℤ) : val (-m) = -val m := by simp [val,neg_div]
@[simp] lemma val_zero : val 0 = 0 := by simp [val]
@[simp] lemma val_le : val m ≤ val n ↔ m ≤ n := by
  rw [val,val,div_le_div_iff_of_pos_right QR,Int.cast_le]
@[simp] lemma val_lt : val m < val n ↔ m < n := by
  rw [val,val,div_lt_div_iff_of_pos_right QR,Int.cast_lt]
@[simp] lemma val_nn : 0 ≤ val m ↔ 0 ≤ m := by rw [← val_zero,val_le]
@[simp] lemma val_pos : 0 < val m ↔ 0 < m := by rw [← val_zero,val_lt]
@[simp] lemma val_min (m n : ℤ) : val (min m n) = min (val m) (val n) := by
  rcases le_total m n with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (val_le.mpr h)]
@[simp] lemma val_max (m n : ℤ) : val (max m n) = max (val m) (val n) := by
  rcases le_total m n with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (val_le.mpr h)]

lemma hold_exact (a : ℤ) : Holds (exactI a) (val a) := ⟨le_refl _,le_refl _⟩
lemma hold_lit (a : ℤ) : Holds (lit a) (a:ℝ) := by
  have he : val (a*Q)=a := by rw [val,Int.cast_mul,mul_div_cancel_right₀ _ QR.ne']
  exact he ▸ hold_exact _

lemma round_down (a b : ℤ) (hb : 0 < b) : (((a/b : ℤ)):ℝ)*b ≤ (a:ℝ) := by
  exact_mod_cast (Int.ediv_mul_le a hb.ne')

lemma round_up (a b : ℤ) (hb : 0 < b) : (a:ℝ) ≤ ((((a+b-1)/b : ℤ)):ℝ)*b := by
  have he := Int.emod_lt_of_pos (a+b-1) hb
  have hf := Int.emod_add_mul_ediv (a+b-1) b
  exact_mod_cast (show a ≤ (a+b-1)/b*b by rw [mul_comm]; omega)

lemma hold_ratio (a b : ℤ) (hb : 0 < b) : Holds (ratio a b) ((a:ℝ)/b) := by
  have ht : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [val,div_le_div_iff₀ QR ht]
    simpa [ratio] using round_down (a*Q) b hb
  · rw [val,div_le_div_iff₀ ht QR]
    simpa [ratio] using round_up (a*Q) b hb

lemma Holds.neg (h : Holds u a) : Holds (-u) (-a) := by
  change val (-u.hi) ≤ -a ∧ -a ≤ val (-u.lo)
  simpa only [val_neg,neg_le_neg_iff] using And.intro h.2 h.1

lemma Holds.add (h : Holds u a) (g : Holds v b) : Holds (u+v) (a+b) := by
  change val (u.lo+v.lo) ≤ a+b ∧ a+b ≤ val (u.hi+v.hi)
  rw [val_add,val_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

lemma Holds.sub (h : Holds u a) (g : Holds v b) : Holds (u-v) (a-b) := h.add g.neg

lemma Holds.meet (h : Holds u a) (g : Holds v a) : Holds (meet u v) a := by
  simp only [Holds,Fixed.meet,val_max,val_min]
  exact ⟨max_le h.1 g.1,le_min h.2 g.2⟩

lemma Holds.hullL (h : Holds u a) (v : I) : Holds (hull u v) a := by
  simp only [Holds,hull,val_max,val_min]
  exact ⟨(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩

lemma Holds.hullR (u : I) (h : Holds v a) : Holds (hull u v) a := by
  simp only [Holds,hull,val_max,val_min]
  exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩

lemma down_bound (m n : ℤ) : val (down (m*n)) ≤ val m*val n := by
  rw [val,val,val,← mul_div_assoc,div_le_div_iff_of_pos_right QR,div_mul_eq_mul_div,le_div_iff₀ QR]
  simpa [down] using round_down (m*n) Q QZ

lemma up_bound (m n : ℤ) : val m*val n ≤ val (up (m*n)) := by
  have he := down_bound (-m) n
  rw [neg_mul,val_neg,neg_mul] at he
  unfold up
  rw [val_neg]
  exact neg_le_neg_iff.mp (by rw [neg_neg]; exact he)

lemma down_mono (h : m ≤ n) : down m ≤ down n := Int.ediv_le_ediv QZ h
lemma up_mono (h : m ≤ n) : up m ≤ up n := neg_le_neg (down_mono (neg_le_neg h))

end RA18.Sphere.Fixed
