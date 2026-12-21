module
public import SP03.FourSplitRegular

/-! The exact nonfree set on the regular locus and its complement. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

def loose (X : M) := ∀ g, spin g X=X → g=0
theorem free_iff (X : M) : loose X ↔ ¬separated X := by
  have E {g : Masks} {b : Label} (r : SameCut g b) : spin g X=X ↔ locus b X :=
    fixed_iff (d:=fun _ => 0) r _
  constructor
  · intro p s
    rcases s with ⟨i,h⟩|⟨i,h⟩
    · have a : ∀ i, ∃ g : Masks, g≠0 ∧ SameCut g (solo i) := by decide +kernel
      obtain ⟨g,j,t⟩ := a i
      exact j (p _ ((E t).mpr h))
    have a : ∀ i, ∃ g : Masks, g≠0 ∧ SameCut g (two i) := by decide +kernel
    obtain ⟨g,j,t⟩ := a i
    exact j (p _ ((E t).mpr h))
  intro h g p
  by_contra q
  have a : ∀ g : Masks, g ≠ 0 → (∃ i, SameCut g (solo i)) ∨ ∃ i, SameCut g (two i) :=
    by decide +kernel
  rcases a g q with ⟨i,s⟩|⟨i,s⟩
  · exact h (Or.inl ⟨i,(E s).mp p⟩)
  exact h (Or.inr ⟨i,(E s).mp p⟩)

abbrev FreeReg (d : I₄ → ℂ) := {x : Reg d // loose x.val}

theorem partition_reg (v : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d)=7360 + Nat.card (FreeReg d) := by
  classical
  let P := fun x : Reg d => separated x.val
  let e : {x : Reg d // P x} ≃ SplitSet d :=
    ⟨fun x => ⟨⟨x.val.val,x.val.property.1⟩,x.property⟩,
      fun x => ⟨⟨x.val.val,regular v x.val x.property⟩,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  let w : {x : Reg d // ¬P x} ≃ FreeReg d :=
    Equiv.subtypeEquivRight fun x => (free_iff x.val).symm
  rw [← card_split v,← Nat.card_congr e,← Nat.card_congr w,← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P).symm

theorem loose_spin {X : M} (g : Masks) (h : loose X) : loose (spin g X) := by
  intro k j
  rw [← spin_add,add_comm,spin_add] at j
  have u := congrArg (spin g) j
  have a : ∀ g : Masks, g+g=0 := by decide +kernel
  rw [← spin_add g g,a,spin_zero,← spin_add g g,a,spin_zero] at u
  exact h _ u
theorem loose_trans {X : M} (h : loose X) : loose Xᵀ := by
  intro k j
  rw [← spin_trans] at j
  exact h _ (Matrix.transpose_injective j)

def swing (g : Masks) (x : FreeReg d) : FreeReg d :=
  ⟨⟨_,spin_good g x.val.property⟩,loose_spin g x.property⟩
def transPt (x : FreeReg d) : FreeReg d :=
  ⟨⟨_,Asym.trans_good x.val.property⟩,loose_trans x.property⟩

end SP03.Triple.FourSplit
end
