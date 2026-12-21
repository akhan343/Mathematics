module
public import SP03.CensusBlock

/-! Restricting a diagonal census to block support. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

def count {k} (a : Idx k → ℂ) (P : ComplexMat k → Prop) :=
  Nat.card {x : Fiber a // P x.val}

theorem product {a : Idx (m+n) → ℂ} {P : ComplexMat (m+n) → Prop}
    {Q : ComplexMat n → Prop} (cut : ∀ X, P X → Cuts m n X)
    (rule : ∀ A B, P (block A B) ↔ Q B) :
    count a P = Nat.card (Fiber (a ∘ left m n)) * count (a ∘ Matching.right m n) Q := by
  let f : Fiber (a ∘ left m n) × {x : Fiber (a ∘ Matching.right m n) // Q x.val} →
      {x : Fiber a // P x.val} :=
    fun z => ⟨⟨block z.1.val z.2.val.val,together.mpr ⟨z.1.property,z.2.val.property⟩⟩,
      (rule _ _).mpr z.2.property⟩
  have h : Function.Bijective f := by
    constructor
    · intro x y e
      have t := block_inj.mp (congrArg (fun z => z.val.val) e :
        block x.1.val x.2.val.val = block y.1.val y.2.val.val)
      exact Prod.ext (Subtype.ext t.1) (Subtype.ext (Subtype.ext t.2))
    · rintro ⟨⟨X,k⟩,u⟩
      change P X at u
      obtain ⟨A,B,rfl⟩ := (cut_iff X).mp (cut X u)
      obtain ⟨l,r⟩ := together.mp k
      exact ⟨(⟨A,l⟩,⟨⟨B,r⟩,(rule _ _).mp u⟩),rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f h)).symm.trans (Nat.card_prod _ _)

theorem count_all (a : Idx m → ℂ) : count a (fun _ => True) = Nat.card (Fiber a) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

theorem leftAI {a : Idx (m+n) → ℂ} (v : AlgebraicIndependent ℚ a) :
    AlgebraicIndependent ℚ (a ∘ left m n) := v.comp _ ((mergeIdx m n).injective.comp Sum.inl_injective)
theorem rightAI {a : Idx (m+n) → ℂ} (v : AlgebraicIndependent ℚ a) :
    AlgebraicIndependent ℚ (a ∘ Matching.right m n) :=
  v.comp _ ((mergeIdx m n).injective.comp Sum.inr_injective)

theorem count_cut {a : Idx (m+n) → ℂ} (h : m≤2) (k : n≤2) (v : AlgebraicIndependent ℚ a) :
    count a (Cuts m n) = edDegree m * edDegree n := by
  rw [product (Q:=fun _ => True) (fun _ t => t)
    (fun A B => iff_true_intro ((cut_iff _).mpr ⟨A,B,rfl⟩)),count_all,
    card_small h (leftAI v),card_small k (rightAI v)]

theorem count_place {a : Idx n → ℂ} (e : Fin m ≃ Fin n) (P : ComplexMat n → Prop) :
    count a P = count (a ∘ both e) (fun X => P (place e X)) := by
  let f : {x : Fiber (a ∘ both e) // P (place e x.val)} → {x : Fiber a // P x.val} :=
    fun z => ⟨⟨place e z.val.val,placed.mpr z.val.property⟩,z.property⟩
  have h : Function.Bijective f := by
    constructor
    · intro x y t
      exact Subtype.ext (Subtype.ext ((place e).injective (congrArg (fun z => z.val.val) t)))
    · rintro ⟨⟨X,k⟩,u⟩
      obtain ⟨X,rfl⟩ := (place e).surjective X
      exact ⟨⟨⟨X,placed.mp k⟩,u⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f h)).symm

end SP03.Triple.Census
