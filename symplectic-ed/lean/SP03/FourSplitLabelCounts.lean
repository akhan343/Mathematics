module
public import SP03.FourSplitLabels

/-! Exact counts of the mirror labels by transport of regular points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Rolls
variable {g : Masks} {f : ℂ ≃+* ℂ}

theorem property (X Y : M) :
    mirror X=Y ↔ mirror (shift g f X) = spin g (shift g f Y) := by
  rw [← (inj (g:=g) (f:=f)).eq_iff (a:=mirror X) (b:=Y),mir]
  have sq (U : M) : spin g (spin g U)=U := by
    rw [← spin_add,show g+g=0 from (by exact (show ∀ r : Masks, r+r=0 by decide +kernel) g),spin_zero]
  exact ⟨fun h => by rw [← h,sq],fun h => by rw [h,sq]⟩

theorem sym_count (v : AlgebraicIndependent ℚ d) (g : Masks) :
    Nat.card ((symExtra d).Tagged g)=Nat.card ((symExtra d).Tagged 0) := by
  obtain ⟨f,k⟩ := transport v g
  let e : SymReg d ≃ SymReg d :=
    (perm (g:=g) k).subtypeEquiv fun x => symmetry (f:=f) (g:=g) x.val.val
  symm
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  rw [zero_vadd]
  let y : SymReg d → M := fun x => x.val.val.val
  have h : Function.Injective y :=
    Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  rw [← h.eq_iff,← h.eq_iff (a:=(symExtra d).f (e x)) (b:=g +ᵥ e x)]
  exact property (g:=g) (f:=f) (y x) (y x)

theorem rest_count (v : AlgebraicIndependent ℚ d) (g : Masks) (j : ZMod 2) :
    Nat.card ((restExtra d).Tagged (g,j))=Nat.card ((restExtra d).Tagged (0,j)) := by
  obtain ⟨f,k⟩ := transport v g
  let e : Rest d ≃ Rest d :=
    (perm (g:=g) k).subtypeEquiv fun x => not_congr (untw (f:=f) (g:=g) x.val.val)
  symm
  refine Nat.card_congr (e.subtypeEquiv fun x => ?_)
  let y : Rest d → M := fun x => x.val.val.val
  have h : Function.Injective y :=
    Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  rw [← h.eq_iff,← h.eq_iff (a:=(restExtra d).f (e x)) (b:=(g,j) +ᵥ e x)]
  change mirror (y x)=bigAct (0,j) (y x) ↔
    mirror (shift g f (y x))=bigAct (g,j) (shift g f (y x))
  by_cases a : j=0
  · simpa only [bigAct,a,ite_true,spin_zero] using property (g:=g) (f:=f) (y x) (y x)
  simpa only [bigAct,ite_eq_right a,spin_zero,trans] using property (g:=g) (f:=f) (y x) (y x)ᵀ
end Rolls

end SP03.Triple.FourSplit
end
