module
public import RA18.SphereEnclose
@[expose] public section

/-! Verified interval propagation over a fourth-direction triangle. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

abbrev IT := Idx → IP

noncomputable def triangle (t : IT) : Triangle := fun i => decode (t i)

def gather3 (f : Idx → I) := hull (hull (f 0) (f 1)) (f 2)
def gather (f : Idx → Idx → I) := gather3 (fun i => gather3 (f i))
def raw (t : IT) (i j : Idx) := crossI (exactV (t i)) (exactV (t j))
def normI (r : IB) (t : IT) (i j : Idx) := pairI (material r) (raw t i j)
def spanI (r : IB) (t : IT) := gather (normI r t)
def scoreI (r : IB) (t : IT) := gather fun i j =>
  pairI (crossI onesV onesV) (raw t i j) * invI (normI r t i j)
def clippedScore (r : IB) (t : IT) := meet (scoreI r t) (cutRange (lit 0) (lit 9))

def capBound (r : IB) := exactI (capI r).hi
def scoreLow (r : IB) :=
  lit 1 + (pairI (inverseI r) (crossI onesV onesV)-lit 3) * invI (lit 3*capBound r)

def entryI (r : IB) (t : IT) (p q : Idx) := gather fun i j =>
  raw t i j p q * invI (normI r t i j)

def clipI (p q : Idx) := cutRange (if p=q then lit 0 else lit (-1)) (lit 1)
def matrixI (r : IB) (t : IT) : IM := fun p q => meet (entryI r t p q) (clipI p q)

def defined (r : IB) :=
  decide (0 < (delta r).lo ∧ 0 ≤ (capRad r).lo ∧ 0 < (lit 3*capBound r).lo ∧ (capI r).hi ≤ (ratio 3 4).lo)

def nonemptyPatch (r : IB) (t : IT) :=
  let c := clippedScore r t
  decide (c.lo ≤ c.hi ∧ (scoreLow r).lo ≤ c.hi) &&
    all3 (fun i => all3 (fun j => decide ((matrixI r t i j).lo ≤ (matrixI r t i j).hi)))

variable {x y z : ℝ} {r : IB} {v : Vec} {t : IT}

lemma Holds.gather3 {f : Idx → I} {a : ℝ} {i : Idx} (h : Holds (f i) a) :
    Holds (gather3 f) a := by
  fin_cases i
  · exact (h.hullL _).hullL _
  · exact (Holds.hullR _ h).hullL _
  · exact Holds.hullR _ h

lemma Holds.gather {f : Idx → Idx → I} {a : ℝ} {i j : Idx} (h : Holds (f i j) a) :
    Holds (gather f) a :=
  Holds.gather3 (f:=fun i => Fixed.gather3 (f i)) (i:=i) (Holds.gather3 (f:=f i) (i:=j) h)

lemma gather_lo (f : Idx → Idx → I) (i j : Idx) : (gather f).lo ≤ (f i j).lo := by
  have h3 (g : Idx → I) (k : Idx) : (gather3 g).lo ≤ (g k).lo := by
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  exact (h3 (fun i => gather3 (f i)) i).trans (h3 (f i) j)

lemma raw_ok (t : IT) (i j : Idx) :
    Fits (raw t i j) (outer (triangle t i) (triangle t j)) :=
  (exact_vec _).cross (exact_vec _)

lemma Within.normI (h : Within r x y z) (t : IT) (i j : Idx) :
    Holds (normI r t i j) (form (G x y z) (triangle t i) (triangle t j)) :=
  h.gram.pair (G_symm _ _ _) (raw_ok _ _ _)

lemma Within.span (h : Within r x y z) (t : IT) (i j : Idx) :
    Holds (spanI r t) (form (G x y z) (triangle t i) (triangle t j)) :=
  Holds.gather (f:=Fixed.normI r t) (i:=i) (j:=j) (h.normI t i j)

lemma ratio_ok {u w : I} {a b : ℝ} (ha : Holds u a) (hb : Holds w b) (hw : 0 < w.lo) :
    Holds (u*invI w) (a/b) := by
  rw [div_eq_mul_inv]; exact ha.mul (hb.inv hw)

structure Candidate (r : IB) (t : IT) (x y z : ℝ) (v : Vec) : Prop extends Within r x y z where
  ray : Ray (triangle t) v
  fourth : Fourth x y z v
  norm : 0 < (spanI r t).lo

lemma Candidate.pos (h : Candidate r t x y z v) (i j : Idx) :
    0 < (normI r t i j).lo := h.norm.trans_le (gather_lo _ i j)

lemma Candidate.posG (h : Candidate r t x y z v) (i j : Idx) :
    0 < form (G x y z) (triangle t i) (triangle t j) :=
  (val_pos.mpr h.norm).trans_le (h.span t i j).1

lemma Candidate.score (h : Candidate r t x y z v) : Holds (clippedScore r t) (score v) := by
  have h9 : Holds (lit 9) 9 := by simpa using hold_lit 9
  apply Holds.meet _ (h0.mono h9 h.fourth.scores.1 h.fourth.scores.2)
  rw [← quad_score]
  apply h.ray.ratio h.fourth.1 h.posG
  intro i j
  exact Holds.gather (f:=fun i j => pairI (crossI onesV onesV) (raw t i j) *
      invI (Fixed.normI r t i j)) (i:=i) (j:=j)
    (ratio_ok ((ones_vec.cross ones_vec).pair (outer_sym _ _) (raw_ok t i j))
      (h.normI t i j) (h.pos i j))

lemma Candidate.entry (h : Candidate r t x y z v) (p q : Idx) :
    Holds (entryI r t p q) (v p*v q) := by
  apply h.ray.entry h.fourth.1 p q h.posG
  intro i j
  have he := raw_ok t i j p q
  have hh (u v : Vec) : outer u v p q = (u p*v q+u q*v p)/2 := by
    simp [outer,vecMulVec]; ring
  rw [hh] at he
  exact Holds.gather (f:=fun i j => raw t i j p q * invI (Fixed.normI r t i j))
    (i:=i) (j:=j) (ratio_ok he (h.normI t i j) (h.pos i j))

lemma Candidate.matrix (h : Candidate r t x y z v) : Fits (matrixI r t) (outer v v) := by
  intro p q
  have he : outer v v p q=v p*v q := by simp [outer,vecMulVec]; ring
  rw [he]
  apply (h.entry p q).meet
  obtain ⟨hu,hp⟩ := h.fourth.entries p q
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  unfold clipI
  split
  · exact h0.mono h1 (hp (by assumption)) hr
  have hm : Holds (lit (-1)) (-1) := by simpa using hold_lit (-1)
  exact hm.mono h1 hl hr

#print axioms Candidate.matrix
#print axioms Candidate.score
end RA18.Sphere.Fixed
