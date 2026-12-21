module
public import SP03.FourSplitHalfTurn

/-! The symmetric points with free sign action and the nonsplit mirror-transpose label have equal counts. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Imaginary

abbrev Untagged (d : I₄ → ℂ) :=
  {x : FreeReg d // x.val.valᵀ=x.val.val ∧ independentSign x.val.val}
abbrev Reflected (d : I₄ → ℂ) :=
  {x : FreeReg d // mirror x.val.val=x.val.valᵀ ∧ ¬untwisted x.val.val}

def symEquiv (d : I₄ → ℂ) : (symExtra d).Other ≃ Untagged d := by
  have h (x : SymReg d) :
      (¬∃ g : Masks, (symExtra d).f x = g +ᵥ x) ↔ independentSign x.val.val.val := by
    unfold independentSign
    apply not_congr
    apply exists_congr
    intro g
    exact ⟨fun e => congrArg (fun z : SymReg d => z.val.val.val) e,
      fun e => Subtype.ext (Subtype.ext (Subtype.ext e))⟩
  exact ⟨fun x => ⟨_,x.val.property,(h x.val).mp x.property⟩,
    fun y => ⟨⟨y.val,y.property.1⟩,(h _).mpr y.property.2⟩,fun _ => rfl,fun _ => rfl⟩

def restEquiv (d : I₄ → ℂ) : (restExtra d).Tagged (0,1) ≃ Reflected d := by
  have h (x : Rest d) :
      (restExtra d).f x = ((0,1) : Big) +ᵥ x ↔ mirror x.val.val.val=x.val.val.valᵀ := by
    let y : Rest d → M := fun z => z.val.val.val
    have j : Function.Injective y :=
      Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
    rw [← j.eq_iff]
    change mirror (y x)=bigAct (0,1) (y x) ↔ _
    simp [bigAct,spin_zero,y]
  exact ⟨fun x => ⟨_,(h x.val).mp x.property,x.val.property⟩,
    fun y => ⟨⟨y.val,y.property.2⟩,(h _).mpr y.property.1⟩,fun _ => rfl,fun _ => rfl⟩

theorem equal (v : AlgebraicIndependent ℚ d) :
    Nat.card ((restExtra d).Tagged (0,1)) = Nat.card ((symExtra d).Other) := by
  obtain ⟨f,k⟩ := Series.conjugate (phased.indep v) v
  rw [Nat.card_congr (symEquiv d),Nat.card_congr (restEquiv d)]
  symm
  refine Nat.card_congr ((perm k).subtypeEquiv fun x => ?_)
  let X := x.val.val
  change Xᵀ=X ∧ independentSign X ↔ mirror (shift f X)=(shift f X)ᵀ ∧ ¬untwisted (shift f X)
  rw [twist (f:=f),keeps (f:=f)]
  exact and_congr_right fun h => restrict h
end Imaginary

end SP03.Triple.FourSplit
end
