module
public import RA18.SphereDeletion
@[expose] public section

/-! Verified interval walls for the reference basis and the fourth row. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def IWall (P : Vec → Prop) (N : IM) := ∃ M, Wall P M ∧ Mᵀ=M ∧ Fits N M
def Rules (P : Vec → Prop) (W : List IM) := ∀ N ∈ W, IWall P N

def cyclic (i : Idx) := i+1
def repeat3 (f : Idx → List IM) := f 0 ++ f 1 ++ f 2
def diagI (i : Idx) := crossI (baseV i) (baseV i)
def singleI (r : IB) (i : Idx) := subM (material r) (diagI i)
def tripleI (r : IB) (i j k : Idx) :=
  subM (subM (scale (ratio 5 9) (material r)) (scale (delta r) (diagI i)))
    (scale (material r j k) (crossI (material r j) (material r k)))
def reference (r : IB) := repeat3 fun i =>
  let j := cyclic i
  let k := cyclic j
  singleI r i :: (if 3*mag (material r j k) < 2*Q then [tripleI r i j k] else [])

def addM (N K : IM) : IM := fun i j => N i j + K i j
def coefI (A : IM) (j k : Idx) :=
  subM (addM (scale (A j j) (diagI k)) (scale (A k k) (diagI j)))
    (scale (lit 2*A j k) (crossI (baseV j) (baseV k)))
def scoreM_I (r : IB) (t : IT) :=
  subM (scale (exactI (clippedScore r t).hi) (material r)) (crossI onesV onesV)
def doubleI (r : IB) (t : IT) (j k : Idx) :=
  subM (material r) (coefI (matrixI r t) j k)
def imageI (r : IB) (t : IT) (i : Idx) : IV := fun j =>
  let M := material r
  let A := matrixI r t
  meet (evaluate (M i) A (M j)) (evaluate (M j) A (M i))
def atripleI (r : IB) (t : IT) (i j k : Idx) :=
  subM (subM (scale (ratio 5 9) (material r)) (scale (delta r) (coefI (matrixI r t) j k)))
    (crossI (material r i) (imageI r t i))
def beyond (r : IB) (t : IT) :=
  reference r ++ (scoreM_I r t :: repeat3 fun i =>
    let j := cyclic i
    let k := cyclic j
    doubleI r t j k :: (if (imageI r t i i).hi < threshold.lo then [atripleI r t i j k] else []))

variable {r : IB} {t : IT} {x y z : ℝ} {v : Vec} {P R : Vec → Prop}
    {L N : IM} {A B : Mat} {W U : List IM}

lemma IWall.weaken (h : IWall P N) (hp : ∀ u, R u → P u) : IWall R N := by
  obtain ⟨M,hw,hs,hm⟩ := h
  exact ⟨M,hw.weaken hp,hs,hm⟩

lemma Rules.weaken (h : Rules P W) (hp : ∀ u, R u → P u) : Rules R W :=
  fun N hn => (h N hn).weaken hp

lemma Rules.append (h : Rules P W) (g : Rules P U) : Rules P (W++U) := by
  intro M hm
  exact (List.mem_append.mp hm).elim (h M) (g M)

lemma Rules.cons (h : IWall P N) (g : Rules P W) : Rules P (N::W) := by
  intro M hm
  rcases List.mem_cons.mp hm with rfl|h'
  · exact h
  · exact g _ h'

lemma rules_nil (P : Vec → Prop) : Rules P [] := by simp [Rules]
lemma rules_single (h : IWall P N) : Rules P [N] := Rules.cons h (rules_nil _)

lemma rules_three {f : Idx → List IM} (h : ∀ i, Rules P (f i)) : Rules P (repeat3 f) :=
  ((h 0).append (h 1)).append (h 2)

lemma cyc_distinct (i : Idx) : distinct i (cyclic i) (cyclic (cyclic i)) := by
  fin_cases i <;> decide

lemma Fits.add (h : Fits L A) (g : Fits N B) : Fits (addM L N) (A+B) :=
  fun i j => (h i j).add (g i j)

lemma Fits.coef (h : Fits N A) (j k : Idx) : Fits (coefI N j k) (Cmat A j k) :=
  ((((base_vec k).cross (base_vec k)).scale (h j j)).add
    (((base_vec j).cross (base_vec j)).scale (h k k))).sub
      (((base_vec j).cross (base_vec k)).scale (h2.mul (h j k)))

lemma Fits.symm_form (h : Fits N A) (hs : Aᵀ=A) {a b : Vec} {p q : IV} (hp : FitsV p a)
    (hq : FitsV q b) : Holds (Fixed.meet (evaluate p N q) (evaluate q N p)) (form A b a) := by
  have he : form A a b = form A b a := by
    rw [form,form,dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  exact Holds.meet (he ▸ h.eval hs hp hq) (h.eval hs hq hp)

lemma Candidate.image (h : Candidate r t x y z v) (i : Idx) :
    FitsV (imageI r t i) (G x y z *ᵥ (outer v v *ᵥ G x y z i)) :=
  fun j => h.matrix.symm_form (outer_sym _ _) (h.gram i) (h.gram j)

lemma small_of_mag {a : I} {b : ℝ} (ha : Holds a b) (he : 3*mag a < 2*Q) : |b| < 2/3 := by
  apply ha.mag.trans_lt
  rw [val,div_lt_div_iff₀ QR (by norm_num : (0:ℝ)<3),mul_comm]
  exact_mod_cast he

lemma Within.single (h : Within r x y z) (i : Idx) : IWall (First x y z) (singleI r i) :=
  ⟨_,Wall.single _ _ _ _,by simp [singleM,G_symm,outer_sym],
    h.gram.sub ((base_vec i).cross (base_vec i))⟩

lemma Within.triple (h : Within r x y z) {i j k : Idx}
    (hd : distinct i j k) (hh : 3*mag (material r j k) < 2*Q) :
    IWall (First x y z) (tripleI r i j k) := by
  refine ⟨_,Wall.triple hd (small_of_mag (h.gram j k) hh),?_,?_⟩
  · simp [tripleM,G_symm,outer_sym]
  · exact ((h.gram.scale hfive).sub (((base_vec i).cross (base_vec i)).scale h.d)).sub
      (((FitsV.cross (h.gram j) (h.gram k))).scale (h.gram j k))

theorem Within.reference_ok (h : Within r x y z) : Rules (First x y z) (reference r) := by
  apply rules_three
  intro i
  apply Rules.cons (h.single i)
  split
  · exact rules_single (h.triple (cyc_distinct i) (by assumption))
  exact rules_nil _

lemma Candidate.scoreM_ok (h : Candidate r t x y z v) :
    IWall (Further x y z v) (scoreM_I r t) :=
  ⟨_,Wall.score h.score.2,by simp [scoreM,G_symm,outer_sym],
    (h.gram.scale (hold_exact _)).sub (ones_vec.cross ones_vec)⟩

lemma Candidate.double (h : Candidate r t x y z v) {i j k : Idx} (hd : distinct i j k) :
    IWall (Further x y z v) (doubleI r t j k) :=
  ⟨_,Wall.double _ _ _ _ hd,by simp [doubleM,Cmat,G_symm,outer_sym],
    h.gram.sub (h.matrix.coef j k)⟩

lemma Candidate.triple4 (h : Candidate r t x y z v) {i j k : Idx} (hd : distinct i j k)
    (hh : (imageI r t i i).hi < threshold.lo) :
    IWall (Further x y z v) (atripleI r t i j k) := by
  have he := (h.image i i).2.trans_lt ((val_lt.mpr hh).trans_le hfour.1)
  refine ⟨_,Wall.atriple hd he,?_,?_⟩
  · simp [atripleM,Cmat,G_symm,outer_sym]
  exact ((h.gram.scale hfive).sub ((h.matrix.coef j k).scale h.d)).sub
    (FitsV.cross (h.gram i) (h.image i))

theorem Candidate.beyond_ok (h : Candidate r t x y z v) :
    Rules (Further x y z v) (beyond r t) := by
  refine Rules.append (h.reference_ok.weaken fun _ hu => hu.1) (Rules.cons h.scoreM_ok ?_)
  apply rules_three
  intro i
  apply Rules.cons (h.double (cyc_distinct i))
  split
  · exact rules_single (h.triple4 (cyc_distinct i) (by assumption))
  exact rules_nil _

#print axioms Within.reference_ok
#print axioms Candidate.beyond_ok
end RA18.Sphere.Fixed
