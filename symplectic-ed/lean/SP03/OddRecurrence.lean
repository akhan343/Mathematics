module
public import SP03.OddPair

/-! The full fixed locus at a pair plus an independent complement. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching
namespace Recursion
variable {n : ℕ}

variable {w : Weights n}
abbrev Sol {m : ℕ} (x : Coords m) := {X // critical (matrixOf x) X}
abbrev Products (w : Weights n) := Sol (w ∘ Sum.inl) × Sol (w ∘ Sum.inr)

def join (w : Weights n) (i : Products w) : (sign w).Fix :=
  ⟨⟨block i.1.val i.2.val, Triple.Asym.zero_iff.mp (block_critical i.1.property i.2.property)⟩,
    Matrix.ext fun j k => ((sign w).entry _ j k).trans (invariant _ _ _ _)⟩

theorem pairs (w : Weights n) : Function.Bijective (join w) := by
  constructor
  · intro i j h
    have b : block i.1.val i.2.val=block j.1.val j.2.val :=
      congrArg (fun u : (sign w).Fix => u.val.val) h
    exact Prod.ext (Subtype.ext (block_inj.mp b).1) (Subtype.ext (block_inj.mp b).2)
  intro i
  obtain ⟨A,B,e⟩ := decompose i.property
  have g := Triple.Asym.zero_iff.mpr i.val.property
  rw [e] at g
  obtain ⟨r,s⟩ := separate g
  exact ⟨(⟨A,r⟩,⟨B,s⟩),Subtype.ext (Subtype.ext e.symm)⟩

theorem fixed_size (a : AlgebraicIndependent ℚ w) :
    Nat.card (sign w).Fix=4*edDegree n := by
  obtain ⟨p⟩ := independent_count (a.comp Sum.inl Sum.inl_injective)
  obtain ⟨q⟩ := independent_count (a.comp Sum.inr Sum.inr_injective)
  let e := (Equiv.ofBijective _ (pairs w)).symm.trans (Equiv.prodCongr p q)
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fin,Nat.card_fin,rank_one_degree]

theorem fixed_regular (a : AlgebraicIndependent ℚ w) (i : (sign w).Fix) :
    Simple (datum w) i.val.val := by
  obtain ⟨j,rfl⟩ := (pairs w).2 i
  let X := j.1.val
  let Y := j.2.val
  let U := matrixOf (w ∘ Sum.inl)
  let V := matrixOf (w ∘ Sum.inr)
  have u := a.comp Sum.inl Sum.inl_injective
  have v := a.comp Sum.inr Sum.inr_injective
  obtain ⟨D,hD⟩ := independent_free a
    (Sum.elim (flat (std 1 ℂ * X * std 1 ℂ)) (flat (std n ℂ * Y * std n ℂ)))
  have dx : md D U = std 1 ℂ * X * std 1 ℂ := by ext l k; exact hD (.inl (l,k))
  have dy : md D V = std n ℂ * Y * std n ℂ := by ext l k; exact hD (.inr (l,k))
  have c := block_critical j.1.property j.2.property
  have b := shift_injective c.1 (block_shift
    (shift_fixed j.1.property (free_bijective (independent_free u) j.1.property).1 dx)
    (shift_fixed j.2.property (free_bijective (independent_free v) j.2.property).1 dy))
  change Simple (block U V) (block X Y)
  refine ⟨Triple.Asym.zero_iff.mp c,?_⟩
  rw [jac_det]
  exact (nonsingular_iff _ _).mp b

end Recursion

end SP03.Odd
