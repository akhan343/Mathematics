module
public import SP03.FourSplitCosets

/-! The additional involution of the two free paired-sign actions on regular points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

theorem mirror_spin (g : Masks) (X : M) : mirror (spin g X)=spin g (mirror X) := by
  ext i j; simp only [mirror,spin_entry,mul_diagonal,diagonal_mul]; ring

def mirrorFree (x : FreeReg d) : FreeReg d := by
  refine ⟨⟨_,Asym.mirror_good x.val.property⟩,?_⟩
  intro g h
  apply x.property
  have k := congrArg mirror h
  rwa [mirror_spin,Asym.mirror_twice] at k

theorem mirror_avoids {X : M} (h : ¬untwisted X) : ¬untwisted (mirror X) := by
  rintro ⟨g,p⟩
  unfold fixedT at p
  have k := congrArg mirror p
  rw [mirror_spin,← mirror_tr,Asym.mirror_twice,Asym.mirror_twice] at k
  exact h ⟨g,k⟩

def symExtra (d : I₄ → ℂ) : Extra Masks (SymReg d) where
  f x := ⟨mirrorFree x.val,by
    change (mirror x.val.val.val)ᵀ=mirror x.val.val.val
    rw [← mirror_tr,x.property]⟩
  twice x := Subtype.ext (Subtype.ext (Subtype.ext (Asym.mirror_twice _)))
  comm g x := Subtype.ext (Subtype.ext (Subtype.ext (mirror_spin g _)))
  free := sym_free

def restExtra (d : I₄ → ℂ) : Extra Big (Rest d) where
  f x := ⟨mirrorFree x.val,mirror_avoids x.property⟩
  twice x := Subtype.ext (Subtype.ext (Subtype.ext (Asym.mirror_twice _)))
  comm g x := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change mirror (bigAct g x.val.val.val) = bigAct g (mirror x.val.val.val)
    rw [bigAct,bigAct]; split <;> simp only [mirror_spin,mirror_tr]
  free := big_free

def codeMask (g : Masks) : Fan.Mask 3 :=
  ![decide (g.1≠0),decide (g.2.1≠0),decide (g.2.2≠0)]
abbrev turnIndex (g : Masks) : I₄ → I₄ := Fan.perm (codeMask g)
abbrev turnSign (g : Masks) : I₄ → ℂ := Fan.coeff (codeMask g) Quarter.u
abbrev turnMat (g : Masks) : M := Fan.rotation (codeMask g) Quarter.u

theorem keeps_pair (g h : Masks) (i : I₄) : sg h (turnIndex g i) = sg h i := by
  rcases i with i|i <;> cases e : Fan.bit (codeMask g) i <;>
    simp [turnIndex,Fan.perm,e,sg,Pencil.halfIdx]

theorem swaps_mirror (g : Masks) (i : I₄) :
    eps (turnIndex g i)=sg g i * eps i := by
  have w : ∀ (h : Masks) (j : Fin 4), Fan.bit (codeMask h) j = decide (bits h j≠0) := by
    decide +kernel
  rcases i with i|i <;> cases e : Fan.bit (codeMask g) i <;>
    simp [turnIndex,Fan.perm,e,sg,Pencil.halfIdx,eps,parity,Census.sign] <;>
    simp_all [← Bool.not_eq_true]

end SP03.Triple.FourSplit
end
