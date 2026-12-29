module
public import TR31.Forest

/-! # Kernel-reducible comparison of numerical leaves

Mathlib's merge sort uses well-founded recursion. A structural insertion
sort computes the same list, and is particularly inexpensive on the long
runs of repeated groups in a numerical leaf. The test and the full tree
checker below are proved equal to the specification in TR31.Forest.
-/

@[expose] public section
namespace TR31.Node

def putGroup (g : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [g]
  | h :: l => if g ≤ h then g :: h :: l else h :: putGroup g l

def sortGroups (G : List (List ℕ)) := G.foldr putGroup []

theorem sortGroups_eq (G : List (List ℕ)) :
    sortGroups G = G.mergeSort (fun g h => decide (g ≤ h)) := by
  have hi (g : List ℕ) (l : List (List ℕ)) :
      putGroup g l = List.orderedInsert (· ≤ ·) g l := by
    induction l with
    | nil => simp [putGroup]
    | cons h l ih => simp only [putGroup,List.orderedInsert_cons,ih]
  rw [List.mergeSort_eq_insertionSort (· ≤ ·)]
  induction G with
  | nil => simp [sortGroups]
  | cons g l ih =>
    change putGroup g (sortGroups l) = _
    rw [hi,ih,List.insertionSort_cons]

def numeric' (u : Node) : List (List ℕ) :=
  let l := u.without.shapes
  let G := if u.a ≤ u.n-u.a then l
    else l.map fun g => (Binary.complement u.n g).reverse
  sortGroups G

theorem match_eq (u : Node) : u.numeric' = u.numeric := sortGroups_eq _

end TR31.Node
namespace TR31.Forest

def fastMatches (u : Node) (p n : ℕ) (G : List (List ℕ)) : Bool :=
  decide (min u.a (u.n-u.a) = p ∧ u.n=n ∧ u.weight ≤ Layered.fast u.n u.a) &&
    u.numeric' == G

def fastCheck (more : Node → ℕ → Bool) (p N : ℕ) : Tree → Node → Bool
  | .bc, u => u.valid && u.prefixCheck
  | .pro k, u => u.valid &&
      (decide (3 ≤ u.a ∧ u.a ≤ p ∧ 2*u.a ≤ u.n ∧ 10 ≤ u.n ∧ u.n < N) && more u k)
  | @Tree.num a n _ G _, u => u.valid && fastMatches u a n G
  | .dual t, u => u.valid && fastCheck more p N t u.complement
  | .cut c x y, u => (u.valid && u.splitCheck c) &&
      (fastCheck more p N x (u.left c) && fastCheck more p N y (u.right c))

theorem fastCheck_eq (more : Node → ℕ → Bool) (p N : ℕ) (t : Tree) (u : Node) :
    fastCheck more p N t u = check more p N t u := by
  induction t generalizing u with
  | bc | pro => rfl
  | num => simp only [fastCheck,check,fastMatches,matchesLeaf,Node.match_eq]
  | dual t ih => simp only [fastCheck,check,ih]
  | cut c x y ihx ihy => simp only [fastCheck,check,ihx,ihy]

def fastRoot (more : Node → ℕ → Bool) (p N s A B C : ℕ) (L R : Node) (x y : Tree) : Bool :=
  Opening.accept p N s A B C L R && (fastCheck more p N x L && fastCheck more p N y R)

theorem fastRoot_eq (more : Node → ℕ → Bool) (p N s A B C : ℕ) (L R : Node) (x y : Tree) :
    fastRoot more p N s A B C L R x y = root more p N s A B C L R x y := by
  simp only [fastRoot,root,fastCheck_eq]

theorem fastProve {more : Node → ℕ → Bool} {p N s : ℕ} (r : Rules) (e : Extra more)
    (pr : more ≠ basic → Prior p N) {A B C : ℕ} {L R : Node} {x y : Tree}
    (h : fastRoot more p N s A B C L R x y) : Goal p N s :=
  prove r e pr ((fastRoot_eq ..) ▸ h)

#print axioms fastProve
end TR31.Forest
