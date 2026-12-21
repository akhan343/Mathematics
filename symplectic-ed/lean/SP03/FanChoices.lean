module
public import SP03.FanBlock

/-! Eight choices per neighbor alongside every member of the complement list. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

variable {m n l r : ℕ}

abbrev Code (r : ℕ) := Mask r × Mask r × Mask r

theorem many (P : Line r) {a : Data r} {b : Idx n → ℂ}
    (f : AlgebraicIndependent ℚ (Sum.elim a b)) (s : Supply n l) :
    ∃ X : Fin (8^r*l) → ComplexMat (r+1), ∃ Y : Fin (8^r*l) → ComplexMat n,
    Function.Injective (fun i => block (X i) (Y i)) ∧
    ∀ i, Good (glue a b) (block (X i) (Y i)) ∧ Broad (X i) := by
  let T := {x : Data r // AlgebraicIndependent ℚ (Sum.elim x b)}
  have avail (x : T) : ∃ X : ComplexMat (r+1), ∃ Y : Fin l → ComplexMat n, Plain X ∧
      Function.Injective Y ∧ ∀ i, Good (glue x.val b) (block X (Y i)) := by
    obtain ⟨X,p,Y,y,h⟩ := pick P x.property s
    exact ⟨X,Y,p,y,h⟩
  choose X Y p y h using avail
  let k (t u v) : T := ⟨request t u v a, free_request f t u v⟩
  let A : Code r × Fin l → ComplexMat (r+1) :=
    fun ((t,u,v),_) => image t u v (X (k t u v))
  let B : Code r × Fin l → ComplexMat n := fun ((t,u,v),i) => Y (k t u v) i
  have z : Function.Injective (fun i => block (A i) (B i)) := by
    rintro ⟨⟨t,u,v⟩,i⟩ ⟨⟨c,w,r⟩,j⟩ e
    obtain ⟨g,d⟩ := block_inj.mp e
    change image t u v (X (k t u v))=image c w r (X (k c w r)) at g
    obtain rfl := same_turn (p _) (p _) g
    have e : k t u v=k t w r := Subtype.ext (same_request t a (same_ratio (p _) (p _) g))
    rw [← e] at g
    obtain ⟨rfl,rfl⟩ := same_signs (p _) g
    exact Prod.ext rfl (y (k t u v) d)
  let E : Code r × Fin l ≃ Fin (8^r*l) := Fintype.equivFinOfCardEq (by simp [Code,Mask,← mul_pow])
  refine ⟨A ∘ E.symm,B ∘ E.symm,z.comp E.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases E.symm i with ⟨⟨t,u,v⟩,j⟩
  exact ⟨get t u v (h (k t u v) j),hit_all (p _) _ _ _⟩

theorem at_front (P : Line r) {d : Idx (r+1+n) → ℂ} (f : AlgebraicIndependent ℚ d) (s : Supply n l) :
    ∃ X : Fin (8^r*l) → ComplexMat (r+1), ∃ Y : Fin (8^r*l) → ComplexMat n,
    Function.Injective (fun i => block (X i) (Y i)) ∧
    ∀ i, Good d (block (X i) (Y i)) ∧ Broad (X i) := by
  let a := d ∘ left (r+1) n
  let b := d ∘ Matching.right (r+1) n
  have j : Sum.elim a b=d ∘ mergeIdx (r+1) n := by funext i; cases i <;> rfl
  have h : glue a b=d := by
    funext i
    rw [glue,j,Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply]
  have e := many P (a:=a) (b:=b) (by rw [j]; exact f.comp _ (mergeIdx (r+1) n).injective) s
  rwa [h] at e

end SP03.Fan
