module
public import RA18.SphereLeaf
@[expose] public section

/-! Exact dyadic midpoint generation and initial roots. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def gridI1 (i : ℤ) : I := ⟨i*(Q/32),(i+1)*(Q/32)⟩
def gridI (i j k : ℤ) : IB := ⟨gridI1 i,gridI1 j,gridI1 k⟩
def rootI (i j : Bool) : IT := fun a l =>
  if a=l then (if signs i j a then Q else -Q) else 0

def midpoint (a b : ℤ) := (a+b)/2
def precise (a b : ℤ) := decide (midpoint a b*2=a+b)
def midpointI (u : I) (b : Bool) :=
  if b then I.mk (midpoint u.lo u.hi) u.hi else I.mk u.lo (midpoint u.lo u.hi)
def safeBox (r : IB) :=
  precise r.x.lo r.x.hi && precise r.y.lo r.y.hi && precise r.z.lo r.z.hi
def child (r : IB) (i j k : Bool) : IB := ⟨midpointI r.x i,midpointI r.y j,midpointI r.z k⟩
def childT (t : IT) (k : Fin 4) : IT := fun i j =>
  let p := halves k i
  midpoint (t p.1 j) (t p.2 j)
def safeT (t : IT) := all3 fun a => all3 fun b => all3 fun j => precise (t a j) (t b j)
def children (t : IT) := (List.finRange 4).map (childT t)
def starters : List IT := [rootI true true,rootI false true,rootI true false,rootI false false]
def twice (t : IT) := (children t).flatMap children
def initial := starters.flatMap twice

variable {t : IT} {r : IB} {n m : ℤ}

lemma seed_eq (i : ℤ) : seg (gridI1 i) = seed i := by
  unfold seg gridI1 seed
  congr 1 <;> norm_num [val,Q] <;> ring

lemma grid_eq (i j k : ℤ) : box (gridI i j k) = grid i j k := by
  simp [box,gridI,seed_eq,grid]

lemma rootI_eq (i j : Bool) : triangle (rootI i j) = root i j := by
  ext a b
  rw [root_sign]
  by_cases hab : a=b
  · subst b
    cases h : signs i j a <;> simp [triangle,rootI,decode,h,sign,e,val,QR.ne']
  simp [triangle,rootI,decode,hab,Ne.symm hab,e]

lemma midpoint_eq (h : precise n m=true) : val (midpoint n m)=(val n+val m)/2 := by
  have he : (midpoint n m:ℝ)*2=(n:ℝ)+m := by
    exact_mod_cast (show midpoint n m*2=n+m from of_decide_eq_true h)
  simp only [val]
  have hq := QR
  field_simp
  linarith

lemma midpointI_eq {u : I} (h : precise u.lo u.hi=true) (b : Bool) :
    seg (midpointI u b)=(seg u).child b := by
  cases b <;> simp [Segment.child,seg,midpointI,midpoint_eq h]

lemma child_eq (h : safeBox r=true) (i j k : Bool) :
    box (child r i j k) = (box r).child i j k := by
  simp only [safeBox,Bool.and_eq_true] at h
  simp only [box,child,Box.child,midpointI_eq h.1.1,midpointI_eq h.1.2,midpointI_eq h.2]

lemma childT_eq (h : safeT t=true) (k : Fin 4) :
    triangle (childT t k) = subtri (triangle t) k := by
  simp only [safeT,all3_iff] at h
  ext i j
  rw [mid_subtri]
  change val (midpoint _ _) = _
  rw [midpoint_eq (h _ _ _)]
  simp [midPt,triangle,decode,div_eq_inv_mul]

def Trees (r : IB) (W : List IT) := ∀ t ∈ W, Tree (box r) (triangle t)

lemma Trees.join {U V : List IT} (h : Trees r U) (g : Trees r V) : Trees r (U++V) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (g a)

lemma fold_children (h : safeT t=true) (he : Trees r (children t)) :
    Tree (box r) (triangle t) := by
  apply Tree.splitTri
  intro i
  rw [← childT_eq h i]
  exact he _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)

def prepared := starters.all fun t => safeT t && (children t).all safeT

lemma initial_tree (hp : prepared=true) (he : Trees r initial) (i j : Bool) :
    Tree (box r) (root i j) := by
  rw [← rootI_eq]
  have hr : rootI i j ∈ starters := by cases i <;> cases j <;> simp [starters]
  have hh := List.all_eq_true.mp hp _ hr
  rw [Bool.and_eq_true,List.all_eq_true] at hh
  apply fold_children hh.1
  intro a ha
  apply fold_children (hh.2 _ ha)
  intro b hb
  exact he _ (List.mem_flatMap.mpr ⟨_,hr,List.mem_flatMap.mpr ⟨_,ha,hb⟩⟩)

#print axioms initial_tree
end RA18.Sphere.Fixed
