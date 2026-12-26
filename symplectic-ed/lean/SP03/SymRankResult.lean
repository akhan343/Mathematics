module
public import SP03.SymHiddenComplete
public import SP03.SymRankStack
public import SP03.SymPlaceComplete

/-! The two unfinished stages are stated separately. In the marked residue
algebra the module-generation step and the last two minors are verified.
Rows through degree six are still supplied by the external calculation.
Passing to independent parameters additionally requires a transfer proof. -/
@[expose] public section
noncomputable section
namespace SP03.SymRank
open Matrix Module SymmetricCut SymmetricCut.Compressed
open PrimeFiber

/-- A bound on the entire projected special algebra. The first hypothesis is
the size of the filtered image through degree five. The second supplies
the identities from the two compressed degree-six multiplication tables. -/
theorem residue_bound (base : finrank k (U Marked.chart) ≤ 3423)
    (rows : Inputs Marked.chart) : Place.RankAtMost (data sample) 3652 :=
  residue Marked.chart SymHidden.generated base rows

theorem exact_of_cuts {ι : Type} {q : ι → PrimeFiber.Relation 4}
    (clear : Place.FamilyCuts sample q)
    (base : finrank k (U Marked.chart) ≤ 3423)
    (rows : Inputs Marked.chart) : GenericCount 4 31392 :=
  Place.one_prime eight clear (residue_bound base rows)

theorem exact_of_powers (clear : Place.PowerTest sample)
    (base : finrank k (U Marked.chart) ≤ 3423)
    (rows : Inputs Marked.chart) : GenericCount 4 31392 :=
  Place.power_finish eight clear (residue_bound base rows)

/-- Alternative transfer by preserving the degree-six leading rank.
The special rank and the covering statement are external matrix checks.
The complex lower bound 2331 on the cokernel is open. -/
theorem exact_of_top {x : Params} (a : AlgebraicIndependent ℚ x)
    {R D E J H W : Type} [CommRing R] [Fintype D] [Fintype E] [Fintype J]
    [Fintype H] [Fintype W] [DecidableEq D]
    (f : R →+* ℂ) (hf : Function.Injective f) (g : R →+* k)
    (T : Matrix H J R) (C : Matrix W (E ⊕ D × J) R)
    (size : Fintype.card H = 289492)
    (special : 287161 ≤ (T.map g).rank)
    (boundary : (T.map f).rank + 2331 ≤ Fintype.card H)
    (cover : Stack.validImage (T.map g) (C.map g) = ⊤)
    (evaluate : (W → ℂ) →ₗ[ℂ] A x)
    (words : LinearMap.range evaluate = jointAt x 9)
    (B : Submodule ℂ (A x)) (low : B ≤ jointAt x 7) (small : finrank ℂ B ≤ 3652)
    (rows : ∀ u, Stack.repeatTop D E (T.map f) *ᵥ u = 0 → evaluate (C.map f *ᵥ u) ∈ B) :
    GenericCount 4 31392 :=
  Stack.nine a f hf g T C (by omega) cover evaluate words B low small rows

#print axioms residue_bound
#print axioms exact_of_cuts
#print axioms exact_of_powers
#print axioms exact_of_top
end SP03.SymRank
end
