module
public import SP03.CensusCount

/-! The three fixed loci and their common intersection. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

def across {k} (b : Idx k → ZMod 2) (X : ComplexMat k) :=
  ∀ i j, b i ≠ b j → X i j = 0

theorem across_turn (g : G) (X : ComplexMat 3) :
    turn g X=X ↔ across (bitAt g) X := by
  have eq (a b : ZMod 2) (x : ℂ) : sign a * x * sign b=x ↔ (a ≠ b → x=0) := by
    have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide +kernel
    rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> simp [sign] <;>
      constructor <;> intro e <;> first | rw [e, neg_zero] | linear_combination -e/2
  constructor
  · intro t i j
    exact (eq _ _ _).mp ((turn_apply g X i j).symm.trans (congrArg (fun Y : ComplexMat 3 => Y i j) t))
  · intro t
    ext i j
    rw [turn_apply]
    exact (eq _ _ _).mpr (t i j)

theorem across_cut {b : Idx (m+n) → ZMod 2}
    {u v : ZMod 2} (k : u ≠ v)
    (l : ∀ i, b (left m n i)=u) (r : ∀ i, b (Matching.right m n i)=v)
    (X : ComplexMat (m+n)) : across b X ↔ Cuts m n X := by
  refine ⟨fun t i j => ⟨t _ _ (by rw [l,r]; exact k),t _ _ (by rw [r,l]; exact k.symm)⟩,?_⟩
  intro t i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  rcases i with i|i <;> rcases j with j|j
  · exact fun h => (h ((l i).trans (l j).symm)).elim
  · exact fun _ => (t i j).1
  · exact fun _ => (t j i).2
  · exact fun h => (h ((r i).trans (r j).symm)).elim

def sw (j : Fin 3) : Fin (1+2) ≃ Fin 3 := Equiv.swap 0 j

theorem shape : ∀ g : G, g ≠ 0 → ∃ j : Fin 3, ∃ u v : ZMod 2, u ≠ v ∧
    (∀ i, bitAt g (both (sw j) (left 1 2 i))=u) ∧
    (∀ i, bitAt g (both (sw j) (Matching.right 1 2 i))=v) := by
  decide +kernel

variable {a : D}
theorem fixed_nonzero (h : AlgebraicIndependent ℚ a) (g : G) (z : g ≠ 0) :
    count a (fun X => turn g X=X)=96 := by
  obtain ⟨j,u,v,k,l,r⟩ := shape g z
  rw [count_place (sw j)]
  have eq : (fun X => turn g (place (sw j) X)=place (sw j) X) = Cuts 1 2 := by
    funext X
    apply propext
    rw [across_turn,← across_cut (b:=bitAt g ∘ both (sw j)) k l r]
    simp only [across,Function.comp_apply]
    constructor
    · intro t i j' b
      simpa only [place_apply] using t _ _ b
    · intro t i j' b
      obtain ⟨i,rfl⟩ := (both (sw j)).surjective i
      obtain ⟨j',rfl⟩ := (both (sw j)).surjective j'
      rw [place_apply]
      exact t _ _ b
  rw [eq,count_cut (by decide) (by decide) (h.comp _ (both (sw j)).injective),
    rank_one_degree,rank_two_degree]

end SP03.Triple.Census
