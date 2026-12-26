module
public import SP03.FlowOrbitLift

/-! Three disconnected sign orbits in the joint symmetric and mirror sector. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.AffineCeil
open Matrix Matching Census PrimeLift PrimeFiber

def Joint (d : I₄ → ℂ) (X : M) :=
  critical (diagonal d) X ∧ Xᵀ = X ∧ mirror X = X

def permutation (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def tag : Fin 3 → Masks := ![(0,1,1), (1,0,1), (1,1,0)]

theorem tags : Function.Injective tag ∧ (∀ j, tag j ≠ 0) ∧
    ∀ j, (tag j).1 + (tag j).2.1 + (tag j).2.2 = 0 := by
  unfold Function.Injective
  decide +kernel

theorem same_pairs (g : Masks) (j : Fin 3) :
    bits g (permutation j 0) = bits g (permutation j 1) ∧
    bits g (permutation j 2) = bits g (permutation j 3) ↔ g = 0 ∨ g = tag j := by
  revert j g
  decide +kernel

def joined (j : Fin 3) (x y : PairMat) : M := place (permutation j) (block x y)
def ix (j : Fin 3) := (mergeIdx 2 2).trans (both (permutation j))

theorem joined_apply (j : Fin 3) (x y : PairMat) (a b : Idx 2 ⊕ Idx 2) :
    joined j x y (ix j a) (ix j b) = fromBlocks x 0 0 y a b := by
  rw [joined,ix,Equiv.trans_apply,Equiv.trans_apply,place_apply,block_apply]

theorem symm_mirror (j : Fin 3) (p q s a b t : ℂ) :
    let X := joined j (seed p q s) (seed a b t)
    Xᵀ = X ∧ mirror X = X := by
  constructor
  · ext r u
    obtain ⟨r,rfl⟩ := (ix j).surjective r
    obtain ⟨u,rfl⟩ := (ix j).surjective u
    rw [transpose_apply,joined_apply,joined_apply]
    rcases r with r|r <;> rcases u with u|u <;> simp
    all_goals rcases r with r|r <;> rcases u with u|u <;> fin_cases r <;> fin_cases u <;> rfl
  · ext r u
    obtain ⟨r,rfl⟩ := (ix j).surjective r
    obtain ⟨u,rfl⟩ := (ix j).surjective u
    rw [mirror,mul_diagonal,diagonal_mul,joined_apply]
    rcases r with (r|r)|(r|r) <;> rcases u with (u|u)|(u|u) <;>
      simp [ix,parity,both,mergeIdx,Equiv.sumSumSumComm,seed]

theorem stabilizer (j : Fin 3) (x y : PairMat)
    (h : a x ≠ 0) (k : a y ≠ 0) (g : Masks) :
    spin g (joined j x y) = joined j x y ↔ g = 0 ∨ g = tag j := by
  rw [← same_pairs]
  have e : spin g (joined j x y) = joined j x y ↔ locus (bits g) (joined j x y) :=
    agrees (d:=fun _ => 0) g _
  rw [e]
  constructor
  · intro w
    constructor
    · by_contra t
      have u := w (ix j (.inl (.inl 0))) (ix j (.inl (.inl 1))) t
      rw [joined_apply,fromBlocks_apply₁₁] at u
      exact h u
    · by_contra t
      have u := w (ix j (.inr (.inl 0))) (ix j (.inr (.inl 1))) t
      rw [joined_apply,fromBlocks_apply₂₂] at u
      exact k u
  rintro ⟨b,c⟩ r s
  obtain ⟨r,rfl⟩ := (ix j).surjective r
  obtain ⟨s,rfl⟩ := (ix j).surjective s
  intro hne
  rw [joined_apply]
  rcases r with r|r <;> rcases s with s|s <;> simp
  · exfalso
    apply hne
    have e : ∀ j : Fin 3, ∀ g : Masks,
        bits g (permutation j 0) = bits g (permutation j 1) →
        ∀ a b, bits g (Pencil.halfIdx (ix j (.inl a))) =
          bits g (Pencil.halfIdx (ix j (.inl b))) := by decide +kernel
    exact e j g b r s
  · exfalso
    apply hne
    have e : ∀ j : Fin 3, ∀ g : Masks,
        bits g (permutation j 2) = bits g (permutation j 3) →
        ∀ a b, bits g (Pencil.halfIdx (ix j (.inr a))) =
          bits g (Pencil.halfIdx (ix j (.inr b))) := by decide +kernel
    exact e j g c r s

theorem pair_orbits {d : I₄ → ℂ} (v : AlgebraicIndependent ℚ d) :
    ∃ X : Fin 3 → M, (∀ j, Joint d (X j)) ∧
      ∀ j g, spin g (X j) = X j ↔ g = 0 ∨ g = tag j := by
  suffices ∀ j, ∃ X : M, Joint d X ∧ (∀ g, spin g X = X ↔ g = 0 ∨ g = tag j) by
    choose X h k using this
    exact ⟨X,h,k⟩
  intro j
  have w := v.comp _ (both (permutation j)).injective
  obtain ⟨p,q,s,u,r,t,g,h⟩ := coupled (w.comp (left 2 2)
    ((mergeIdx 2 2).injective.comp Sum.inl_injective))
  obtain ⟨a,b,c,_,_,k,_,l⟩ := coupled (w.comp (right 2 2)
    ((mergeIdx 2 2).injective.comp Sum.inr_injective))
  have m : Good d (joined j (seed p q s) (seed a b c)) :=
    place_good (join w h l (seed_mobile u r g))
  exact ⟨_,⟨m.1,symm_mirror _ _ _ _ _ _ _⟩,stabilizer j _ _ t k⟩

end SP03.Triple.FourSplit.AffineCeil
