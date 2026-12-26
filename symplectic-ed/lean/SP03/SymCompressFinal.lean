module
public import SP03.SymCompressMinor
public import SP03.SymCompressResidueRank
public import SP03.SymPlaceBoundary

/-! A single odd prime suffices if both a projective exclusion and the
affine rank certificate hold at the same symmetric test datum. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Residue
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window

variable {p : ℕ} [Fact p.Prime] {ι : Type} {z : Label → ZMod p}
    (c : Chart (data z)) {q : ι → PrimeFiber.Relation 4} {d : ℕ}

theorem two_unit (odd : (8 : ZMod p) ≠ 0) : IsUnit (2 : ZMod p) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply odd
  rw [show (8 : ZMod p) = 2*4 by norm_num,h,zero_mul]

theorem one_prime_rows (odd : (8 : ZMod p) ≠ 0) (free : FamilyCuts z q)
    {R : Space (Reduced 4) (ZMod p)} [Module.Finite (ZMod p) R]
    (valid : R ≤ LinearMap.ker (read c).toLinearMap)
    (stop : gain (W (ZMod p) (d+1)) R = gain (W (ZMod p) d) R)
    (bound : gain (projected c d) R ≤ 3652) : GenericCount 4 31392 :=
  Place.one_prime odd free (rank_test c (two_unit odd) valid stop bound)

theorem one_prime_recycled (odd : (8 : ZMod p) ≠ 0) (free : FamilyCuts z q) (s h : ℕ)
    (stop : gain (W (ZMod p) (d+1)) (recycle (quad c) s h) =
      gain (W (ZMod p) d) (recycle (quad c) s h))
    (bound : gain (projected c d) (recycle (quad c) s h) ≤ 3652) :
    GenericCount 4 31392 :=
  Place.one_prime odd free (recycled_rank c (two_unit odd) s h stop bound)

theorem one_prime_lists (odd : (8 : ZMod p) ≠ 0) (free : FamilyCuts z q)
    {α : Type} [Fintype α] (b : α → S (ZMod p)) (w : Fin 3652 → S (ZMod p))
    {R : Space (Reduced 4) (ZMod p)}
    (valid : R ≤ LinearMap.ker (read c).toLinearMap)
    (one : (1 : S (ZMod p)) ∈ Submodule.span (ZMod p) (Set.range b) ⊔ R)
    (step : ∀ i j, X i * b j ∈ Submodule.span (ZMod p) (Set.range b) ⊔ R)
    (proj : ∀ j, project c (b j) ∈ Submodule.span (ZMod p) (Set.range w) ⊔ R) :
    GenericCount 4 31392 :=
  Place.one_prime odd free (finite_test c (two_unit odd) b w valid one step proj)

#print axioms one_prime_rows
#print axioms one_prime_recycled
#print axioms one_prime_lists

end SP03.SymmetricCut.Compressed.Residue
end
