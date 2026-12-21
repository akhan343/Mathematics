module
public import SP03.FourSplitCut

/-! The seven nonidentity fixed loci of the sign group. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

abbrev Label := Fin 4 → ZMod 2
abbrev M := ComplexMat 4
abbrev I₄ := Idx 4
def solo (i : Fin 4) : Label := fun j => if i=j then 1 else 0
def two (j : Fin 3) : Label := solo 0 + solo j.succ
def locus (g : Label) (X : M) := across (g ∘ Pencil.halfIdx) X
def single (i : Fin 4) := locus (solo i)
def double (j : Fin 3) := locus (two j)
def separated (X : M) := (∃ i, single i X) ∨ ∃ j, double j X
def full (X : M) := ∀ i, single i X

theorem reindex {g : Label} (e : Fin 4 ≃ Fin 4) (X : M) :
    locus g (place e X) ↔ across (g ∘ Pencil.halfIdx ∘ both e) X := by
  constructor
  · intro h i j t
    exact (place_apply e X i j).symm.trans (h _ _ t)
  intro h i j
  obtain ⟨i,rfl⟩ := (both e).surjective i
  obtain ⟨j,rfl⟩ := (both e).surjective j
  rw [place_apply]
  exact h _ _

def firstPerm (i : Fin 4) : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
def pairPerm (j : Fin 3) : Fin 4 ≃ Fin 4 := Equiv.swap 1 j.succ

theorem place_single (i : Fin 4) (X : M) :
    single i (place (firstPerm i) X) ↔ Cuts 1 3 X := by
  rw [single,reindex]
  have l : ∀ i : Fin 4, ∀ j, (solo i ∘ Pencil.halfIdx ∘ both (firstPerm i)) (left 1 3 j)=1 :=
    by decide +kernel
  have r : ∀ i : Fin 4, ∀ j, (solo i ∘ Pencil.halfIdx ∘ both (firstPerm i)) (Matching.right 1 3 j)=0 :=
    by decide +kernel
  exact across_cut (m:=1) (n:=3) one_ne_zero (l i) (r i) _

theorem place_double (i : Fin 3) (X : M) :
    double i (place (pairPerm i) X) ↔ Cuts 2 2 X := by
  rw [double,reindex]
  have l : ∀ i : Fin 3, ∀ j, (two i ∘ Pencil.halfIdx ∘ both (pairPerm i)) (left 2 2 j)=1 :=
    by decide +kernel
  have r : ∀ i : Fin 3, ∀ j, (two i ∘ Pencil.halfIdx ∘ both (pairPerm i)) (Matching.right 2 2 j)=0 :=
    by decide +kernel
  exact across_cut (m:=2) (n:=2) one_ne_zero (l i) (r i) _

theorem transport (_v : AlgebraicIndependent ℚ d) (e : Fin 4 ≃ Fin 4) (P Q : M → Prop)
    (h : ∀ X, P (place e X) ↔ Q X)
    (g : count (d ∘ both e) Q=t ∧
      ∀ Y : Fiber (d ∘ both e), Q Y.val → Good (d ∘ both e) Y.val) :
    count d P=t ∧ ∀ Y : Fiber d, P Y.val → Good d Y.val := by
  refine ⟨?_,?_⟩
  · rw [count_place e,show (fun X => P (place e X))=Q from funext fun X => propext (h X)]
    exact g.1
  rintro ⟨A,k⟩ r
  obtain ⟨A,rfl⟩ := (place e).surjective A
  exact place_good (e:=e) (g.2 ⟨A,Census.placed.mp k⟩ ((h _).mp r))

theorem singleton (v : AlgebraicIndependent ℚ d) (i : Fin 4) :
    count d (single i)=2176 ∧ ∀ Y : Fiber d, single i Y.val → Good d Y.val :=
  transport v _ _ _ (place_single i) (one_three (v.comp _ (both (firstPerm i)).injective))

theorem halves (v : AlgebraicIndependent ℚ d) (i : Fin 3) :
    count d (double i)=576 ∧ ∀ Y : Fiber d, double i Y.val → Good d Y.val :=
  transport v _ _ _ (place_double i) (two_two (v.comp _ (both (pairPerm i)).injective))

theorem regular (v : AlgebraicIndependent ℚ d) (x : Fiber d) (p : separated x.val) :
    Good d x.val := by
  rcases p with ⟨i,s⟩ | ⟨i,s⟩
  · exact (singleton v i).2 x s
  · exact (halves v i).2 x s

end SP03.Triple.FourSplit
end
