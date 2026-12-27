module
public import RA18.SphereArithmetic
@[expose] public section

/-! Interval vector and matrix expressions. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

abbrev IV := Idx → I
abbrev IM := Idx → IV
abbrev IP := Idx → ℤ

def FitsV (V : IV) (v : Vec) := ∀ i, Holds (V i) (v i)
def Fits (N : IM) (M : Mat) := ∀ i j, Holds (N i j) (M i j)

def exactV (p : IP) : IV := fun i => exactI (p i)
noncomputable def decode (p : IP) : Vec := fun i => val (p i)

def half := ratio 1 2
def threshold := ratio 4 9
def baseV (i : Idx) : IV := fun j => if j=i then lit 1 else lit 0
def onesV : IV := fun _ => lit 1

def sum3 (a b c : I) := a+b+c
def dot (u v : IV) := sum3 (u 0*v 0) (u 1*v 1) (u 2*v 2)
def timesV (N : IM) (v : IV) : IV := fun i => dot (N i) v
def evaluate (u : IV) (N : IM) (v : IV) : I := dot (timesV N u) v

def crossI (l m : IV) : IM := fun i j => half*(l i*m j+m i*l j)
def scale (a : I) (N : IM) : IM := fun i j => a*N i j
def subM (N K : IM) : IM := fun i j => N i j-K i j
def minter (N K : IM) : IM := fun i j => meet (N i j) (K i j)

def pairI (L M : IM) : I :=
  sum3 (L 0 0*M 0 0) (L 1 1*M 1 1) (L 2 2*M 2 2) +
    lit 2 * sum3 (L 1 2*M 1 2) (L 0 2*M 0 2) (L 0 1*M 0 1)

variable {U V : IV} {u v : Vec} {L M : IM} {A B : Mat} {x : ℝ} {a : I}

lemma h0 : Holds (lit 0) 0 := by simpa using hold_lit 0
lemma h1 : Holds (lit 1) 1 := by simpa using hold_lit 1
lemma h2 : Holds (lit 2) 2 := by simpa using hold_lit 2
lemma h3 : Holds (lit 3) 3 := by simpa using hold_lit 3
lemma hhalf : Holds half (2:ℝ)⁻¹ := by simpa [half] using hold_ratio 1 2 (by decide)
lemma hfour : Holds threshold (4/9) := by simpa [threshold] using hold_ratio 4 9 (by decide)
lemma hfive : Holds (ratio 5 9) (5/9) := by simpa using hold_ratio 5 9 (by decide)

lemma exact_vec (p : IP) : FitsV (exactV p) (decode p) := fun i => hold_exact (p i)
lemma base_vec (i : Idx) : FitsV (baseV i) (e i) := by
  intro j
  by_cases he : j=i
  · simpa [baseV,e,he] using h1
  simpa [baseV,e,he,Pi.single_apply] using h0

lemma ones_vec : FitsV onesV 1 := fun _ => h1

lemma FitsV.dot (h : FitsV U u) (g : FitsV V v) : Holds (Fixed.dot U V) (u ⬝ᵥ v) := by
  rw [dotProduct,Fin.sum_univ_three]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

lemma FitsV.cross (h : FitsV U u) (g : FitsV V v) : Fits (crossI U V) (outer u v) := by
  intro i j
  exact hhalf.mul (((h i).mul (g j)).add ((g i).mul (h j)))

lemma Fits.times (h : Fits L A) (g : FitsV U u) : FitsV (timesV L U) (A *ᵥ u) :=
  fun i => FitsV.dot (h i) g

lemma Fits.eval (h : Fits L A) (hs : Aᵀ=A) (g : FitsV U u) (k : FitsV V v) :
    Holds (evaluate U L V) (form A u v) := by
  rw [form,dotProduct_mulVec,← mulVec_transpose,hs]
  exact (h.times g).dot k

lemma Fits.scale (h : Fits L A) (ha : Holds a x) : Fits (Fixed.scale a L) (x • A) :=
  fun i j => ha.mul (h i j)

lemma Fits.sub (h : Fits L A) (g : Fits M B) : Fits (subM L M) (A-B) :=
  fun i j => (h i j).sub (g i j)

lemma Fits.meet (h : Fits L A) (g : Fits M A) : Fits (minter L M) A :=
  fun i j => (h i j).meet (g i j)

lemma outer_sym (u v : Vec) : (outer u v)ᵀ=outer u v := by
  ext i j
  simp [outer,vecMulVec]
  ring

lemma pair_eq {M : Mat} (hm : Mᵀ=M) (u v : Vec) :
    form M u v = M 0 0 * outer u v 0 0 + M 1 1 * outer u v 1 1 +
      M 2 2 * outer u v 2 2 + 2 * (M 1 2 * outer u v 1 2 +
        M 0 2 * outer u v 0 2 + M 0 1 * outer u v 0 1) := by
  have h (i j : Idx) : M j i = M i j := congrArg (fun A : Mat => A i j) hm
  simp [outer,form,dotProduct,mulVec,Fin.sum_univ_three,vecMulVec]
  rw [h 0 1,h 0 2,h 1 2]
  ring

lemma Fits.pair (h : Fits L A) (hs : Aᵀ=A) (g : Fits M (outer u v)) :
    Holds (pairI L M) (form A u v) := by
  rw [pair_eq hs]
  exact ((((h 0 0).mul (g 0 0)).add ((h 1 1).mul (g 1 1))).add ((h 2 2).mul (g 2 2))).add
    (h2.mul ((((h 1 2).mul (g 1 2)).add ((h 0 2).mul (g 0 2))).add ((h 0 1).mul (g 0 1))))

lemma Fits.symm (h : Fits L A) (hs : Aᵀ=A) (i j : Idx) : Holds (L j i) (A i j) := by
  have he : A i j=A j i := congrArg (fun A : Mat => A j i) hs
  rw [he]; exact h j i

end RA18.Sphere.Fixed
