module
public import SP03.FourSplitResidual

/-! Free sign orbits on the symmetric locus and free sign-plus-transpose orbits elsewhere. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

abbrev Big := Masks × ZMod 2
def bigAct (g : Big) (X : M) := if g.2=0 then spin g.1 X else spin g.1 Xᵀ
theorem big_zero (X : M) : bigAct 0 X=X := by simp [bigAct,spin_zero]
theorem big_add (g h : Big) (X : M) : bigAct (g+h) X=bigAct g (bigAct h X) := by
  obtain ⟨a,u⟩ := g
  obtain ⟨b,v⟩ := h
  have k : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide +kernel
  rcases k u with rfl|rfl <;> rcases k v with rfl|rfl <;>
    simp [bigAct,show (1:ZMod 2)+1=0 by decide,spin_add,spin_trans]

theorem big_comm (g : Big) (b : Masks) (X : M) :
    spin b (bigAct g X)ᵀ=bigAct g (spin b Xᵀ) := by
  unfold bigAct; split <;> simp only [spin_trans,transpose_transpose,← spin_add,add_comm b]

theorem big_closed (g : Big) (x : Rest d) : ¬untwisted (bigAct g x.val.val.val) := by
  rintro ⟨b,p⟩
  unfold fixedT at p
  rw [big_comm] at p
  have k : ∀ g : Big, g+g=0 := by decide +kernel
  have t := congrArg (bigAct g) p
  simp only [← big_add,k,big_zero] at t
  exact x.property ⟨b,t⟩

instance : AddAction Big (Rest d) where
  vadd g x :=
    ⟨⟨⟨bigAct g x.val.val.val,by
        rw [bigAct]; split
        · exact spin_good _ x.val.val.property
        exact spin_good _ (Asym.trans_good x.val.val.property)⟩,by
      change loose (bigAct g x.val.val.val)
      rw [bigAct]; split
      · exact loose_spin _ x.val.property
      exact loose_spin _ (loose_trans x.val.property)⟩,big_closed g x⟩
  zero_vadd x := Subtype.ext (Subtype.ext (Subtype.ext (big_zero _)))
  add_vadd g h x := Subtype.ext (Subtype.ext (Subtype.ext (big_add _ _ _)))

instance : AddAction Masks (SymReg d) where
  vadd g x := ⟨swing g x.val,by
    change (spin g x.val.val.val)ᵀ=spin g x.val.val.val
    rw [spin_trans,x.property]⟩
  zero_vadd x := Subtype.ext (Subtype.ext (Subtype.ext (spin_zero _)))
  add_vadd g h x := Subtype.ext (Subtype.ext (Subtype.ext (spin_add _ _ _)))

theorem big_free (x : Rest d) (g : Big) (e : g +ᵥ x=x) : g=0 := by
  have t : bigAct g x.val.val.val=x.val.val.val := congrArg (fun y : Rest d => y.val.val.val) e
  rw [bigAct] at t
  split at t
  · exact Prod.ext (x.val.property _ t) (by assumption)
  exact (x.property ⟨_,t⟩).elim

theorem sym_free (x : SymReg d) (g : Masks) (e : g +ᵥ x=x) : g=0 :=
  x.val.property _ (congrArg (fun y : SymReg d => y.val.val.val) e)

end SP03.Triple.FourSplit
end
