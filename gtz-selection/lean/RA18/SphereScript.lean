module
public import RA18.SphereSubdivide
@[expose] public section

/-! Shared-cell replay. A deferred triangle must pass in every child box. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

inductive Work where
  | leaf (g : Strategy)
  | defer
  | split (f : Fin 4 → Work)

structure Result where
  ok : Bool
  next : List IT

def merge (x y : Result) : Result := ⟨x.ok && y.ok,x.next++y.next⟩

def line (r : IB) (t : IT) : Work → Result
  | .leaf g => ⟨checkLeaf r t (.patch g),[]⟩
  | .defer => ⟨true,[t]⟩
  | .split f =>
    let a := line r (childT t 0) (f 0)
    let b := line r (childT t 1) (f 1)
    let c := line r (childT t 2) (f 2)
    let d := line r (childT t 3) (f 3)
    merge ⟨safeT t,[]⟩ (merge (merge a b) (merge c d))

def batch (r : IB) : List IT → List Work → Result
  | [],[] => ⟨true,[]⟩
  | t::ts,u::us => merge (line r t u) (batch r ts us)
  | _,_ => ⟨false,[]⟩

def forBits (f : Bool → Bool → Bool → Bool) :=
  [false,true].all fun i => [false,true].all fun j => [false,true].all fun k => f i j k

inductive Page where
  | drop
  | base (c : Choice)
  | last (u : List Work)
  | descend (u : List Work) (f : Bool → Bool → Bool → Page)

def check (r : IB) (W : List IT) : Page → Bool
  | .drop => !alive r
  | .base c => checkLeaf r (rootI true true) (.direct c)
  | .last u =>
    let a := batch r W u
    !alive r || (a.ok && a.next.isEmpty)
  | .descend u f =>
    let a := batch r W u
    !alive r || (a.ok && safeBox r && forBits fun i j k =>
      check (child r i j k) a.next (f i j k))

variable {r : IB} {W : List IT} {t : IT} {w : Work} {U : List Work} {a b : Result} {p : Page}

lemma merge_split (h : (merge a b).ok=true) (g : Trees r (merge a b).next) :
    (a.ok=true ∧ Trees r a.next) ∧ (b.ok=true ∧ Trees r b.next) := by
  simp only [merge,Bool.and_eq_true] at h
  exact ⟨⟨h.1,fun _ he => g _ (List.mem_append_left _ he)⟩,
   ⟨h.2,fun _ he => g _ (List.mem_append_right _ he)⟩⟩

lemma line_sound (h : (line r t w).ok=true) (g : Trees r (line r t w).next) :
    Tree (box r) (triangle t) := by
  induction w generalizing t with
  | leaf s => exact Tree.leaf (checkLeaf_sound (b:=.patch s) h)
  | defer => exact g _ (by simp [line])
  | split f ih =>
    rw [line] at h g
    obtain ⟨⟨hs,_⟩,⟨ht,hu⟩⟩ := merge_split h g
    obtain ⟨⟨ha,ga⟩,⟨hb,gb⟩⟩ := merge_split ht hu
    obtain ⟨⟨h0,g0⟩,⟨h1,g1⟩⟩ := merge_split ha ga
    obtain ⟨⟨h2,g2⟩,⟨h3,g3⟩⟩ := merge_split hb gb
    apply Tree.splitTri
    intro i
    rw [← childT_eq (t:=t) hs i]
    fin_cases i
    · exact ih 0 h0 g0
    · exact ih 1 h1 g1
    · exact ih 2 h2 g2
    · exact ih 3 h3 g3

theorem batch_sound (h : (batch r W U).ok=true) (g : Trees r (batch r W U).next) : Trees r W := by
  induction W generalizing U with
  | nil => simp [Trees]
  | cons t ts ih =>
    cases U with
    | nil => simp [batch] at h
    | cons w ws =>
      rw [batch] at h g
      obtain ⟨⟨ht,gt⟩,⟨hs,gs⟩⟩ := merge_split h g
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact line_sound ht gt
      exact ih hs gs a ha

lemma empty_box (he : alive r=false) (W : List IT) : Trees r W := by
  intro a _
  apply Tree.leaf
  intro x y z hb hd
  exact absurd (inside hb hd).alive (by rw [he]; decide)

lemma forBits_all {f : Bool → Bool → Bool → Bool} (h : forBits f=true) :
    ∀ i j k, f i j k=true := by
  intro i j k
  simp only [forBits,List.all_eq_true] at h
  exact h i (by cases i <;> simp) j (by cases j <;> simp) k (by cases k <;> simp)

theorem check_sound (h : check r W p=true) : Trees r W := by
  induction p generalizing r W with
  | drop => exact empty_box (by simpa [check] using h) _
  | base c =>
    intro a _
    apply Tree.leaf
    apply checkLeaf_sound (b:=.direct c)
    rw [check] at h
    cases c <;> simpa only [checkLeaf,localI,pass,Dual.g,Bool.false_eq_true,ite_false] using h
  | last u =>
    simp only [check,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,List.isEmpty_iff] at h
    rcases h with h|⟨h,h0⟩
    · exact empty_box h _
    exact batch_sound h (by rw [h0]; simp [Trees])
  | descend u f ih =>
    simp only [check,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
    rcases h with h|⟨⟨h,hs⟩,hf⟩
    · exact empty_box h _
    apply batch_sound h
    intro t ht
    apply Tree.splitBox
    intro i j k
    rw [← child_eq hs]
    exact ih i j k (forBits_all hf i j k) t ht

def checkRoot (i j k : ℤ) (s : Page) := prepared && check (gridI i j k) initial s

theorem root_sound {i j k : ℤ} (h : checkRoot i j k p=true) :
    ∀ a b, Tree (grid i j k) (root a b) := by
  rw [← grid_eq]
  rw [checkRoot,Bool.and_eq_true] at h
  obtain ⟨he,ht⟩ := h
  exact initial_tree he (check_sound ht)

def Replay := ∀ i j k : ℤ, Initial i j k → ∃ p : Page, checkRoot i j k p=true

theorem replay_cover (h : Replay) : TreeCover := by
  intro i j k hij
  obtain ⟨p,hp⟩ := h i j k hij
  exact root_sound hp

theorem of_replay (h : Replay) : Statement := of_tree (replay_cover h)
theorem weak_of_replay (h : Replay) : WeakStatement := weak_of_tree (replay_cover h)

#print axioms check_sound
#print axioms root_sound
#print axioms of_replay
#print axioms weak_of_replay
end RA18.Sphere.Fixed
