# Independent semantic review of the proof through order six

Reviewed 31 December 2026 by a separate Codex AI agent. I worked on other parts of this project, including the circulant certificate. I did not write the general proof through order six. This review covers the new angular estimate and the median and parity argument in `angular.tex`, `parity.tex` and the corresponding Lean sources. It does not certify priority or substitute for external peer review.

**Finding.** I found no missing matrix hypothesis, sign error, indexing gap or unjustified counting step in the implication through order six. The proof also excludes a single unstable conjugate pair in every dimension when the pair has total algebraic multiplicity two and all remaining eigenvalues are stable. It leaves open the unrestricted implication in higher orders.

## Statement and independent translation

I read the [canonical MF-31 statement](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-31/README.md). It requires strict positivity for both powers of a real square matrix and strict positivity of every complex eigenvalue's real part. The local `MF31.Defs` uses finite sets of indices and Tau Ceti's determinant of the submatrix on the corresponding subtype. The empty principal minor would equal one. Omitting it is harmless.

I ran `lake build MF31.ThroughSix` in the existing pinned environment, then compiled the following separate Lean source with `lake env lean`. The conclusion is expressed directly in terms of an arbitrary nonzero complex eigenvector. The index in the inner multiplication sum runs through all original coordinates. This test would detect a replacement of the restricted ordinary square by a square formed after restriction.

```lean
import MF31.ThroughSix
open Matrix

theorem six_explicit (n : ℕ) (hk : n ≤ 6)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ s : Finset (Fin n), s.Nonempty →
      0 < (Matrix.of fun i j : s => A i j).det ∧
      0 < (Matrix.of fun i j : s => ∑ k : Fin n, A i k * A k j).det)
    (z : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (hev : ∀ i, ∑ j : Fin n, (A i j : ℂ) * v j = z * v i) : 0 < z.re := by
  have both : MF31.IsP2 A := ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩
  apply MF31.stability_through_six n hk A both z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact funext fun i => (hev i).symm

#print axioms six_explicit
#print axioms MF31.Cube.no_witness
#print axioms MF31.Angular.matrix_Q_count
#print axioms MF31.stable_of_few
#print axioms MF31.stability_through_six
#print axioms MF31.stability_seven_of_delete
```

The build and independent source passed. Each printed axiom list consisted of `propext`, `Classical.choice` and `Quot.sound`. The direct theorem allows order zero, where the nonzero-vector premise is impossible. The proof of `stability_through_six` handles orders zero and one separately and writes every larger order as `m+2`.

## Angular and multiplicity checks

* The roots used by `Angular`, `RayBound` and `RootCount` are those of the reflected characteristic polynomial det(xI+A). A root in the closed **right** half-plane therefore represents a bad eigenvalue of A. The roots for the second test are their negative squares. The identity det(A²−w²I) = det(A+wI) det(A−wI) verifies the sign. The indexed products in `matrix_split` and `square_split` retain multiplicities when different roots have the same square.
* The underlying averaged inequality agrees with [Eremenko and Fryntov, Theorem 1](https://arxiv.org/pdf/1409.4849). The strict strengthening used here follows from the strict two-term triangle inequality at angles ±2π/3 using the constant and linear coefficients. Log singularities at finitely many root radii do not change the integral. The logarithm series terms have absolute integral at most 2/k², so integration term by term is valid. Subtracting the two on-axis terms from the two shifted kernel integrals gives α² − 2π max(0,α−|θ|). All three kernel arguments lie in the stated interval [−2π,2π].
* At α = 2π/3 and any bad reflected root with t = |arg z| ≤ π/2, the expression 2 max(0,α−t) + max(0,α−π+2t) is at least π. Summing the two strict estimates with weights 2 and 1 yields 3N < 2n. At n=6 the strict inequality matters. As a check, the sparse polynomial (1+x³)² would allow N=4 with equality if the strict coefficient assumption were dropped. Positive coefficients of both reflected characteristic polynomials independently rule out zero, negative real eigenvalues of A, and purely imaginary eigenvalues of A.
* The indexed product hypothesis in `stable_of_few` is substantive. The product exists over the complex numbers, and `GenBlock` explicitly assembles it on the disjoint union of the two plane labels and all quotient labels. If the quotient were unstable, it would give two more distinct labels with bad real parts by conjugation. Coincidence with a root already on the chosen plane does not merge labels. Thus no simplicity or diagonalizability hypothesis is imported.

## Matrix and topological reduction

* The `Median` determinant argument allows each row of a real matrix to choose its own nonnegative pair of weights of positive sum. At the vertices the determinants are principal minors, including the empty one. The resulting strict sign test is applied to the three pairs among v, Av and A²v. Different pairs may use different coordinates. At a coordinate on which a pair has matching nonzero signs the median shares their strict sign even if the third value is zero. This proves nonvanishing on a cone over the boundary triangle. It gives no such assertion for a general nonnegative combination with all three linear coefficients positive.
* `GenBlock` extends the two real components of an eigenvector to a basis. The matrix is upper block triangular. The proof retains the off-diagonal block U. No step assumes preservation of principal minors under a general change of basis. In `GenReduction` the input to the median is in the original matrix coordinates, with the inverse basis change outside the median.
* In `GenWeights`, the maximum of three expressions makes the three coefficients nonnegative and at least one zero. Direct substitution using D²+2xD+(x²+y²)I=0 recovers the required two-by-two multiplication matrix. Either s is positive or the complex parameter is nonzero on the side, so the normalizing quadratic has a positive coefficient. If Re λ > 0, the real part of that quadratic at λ multiplied by the conjugate of λ is strictly positive. This gives invertibility by polynomial spectral mapping in `Quadratic`, also for defective stable quotients. The empty quotient has determinant one.
* The normalizer's upper-right block is bU+c(DU+UB). On the prescribed sides it cancels the corresponding cross term exactly. On the other boundary the height is zero and the initial vector changes sign, while the weights are unchanged. `GenDomain` and `GenReduction` use the first m coordinates for the quotient after reordering and the last two for the plane. Height is one when the first m coordinates vanish, including m=0. Continuity of the normalized map is needed only on the box, where the determinant is proved nonzero.

## Attempts to break the parity step

I checked the degenerate faces, ties in the sign map, the two groups of boundary faces and the empty list of reflected axes. The cell computations are implemented in `Cells`, `Grid`, `Signs`, `Fine`, `Profile`, `Side`, `Flags`, `Frame` and `Parity`.

1. Working in characteristic two cancels the two restrictions of a point interval. Three copies under trisection have the same value as one. Restrictions in different directions commute. This accounts for D²=0 and the commutation between the boundary operator and subdivision.
2. The manuscript permits any tie selector determined by the support. Lean chooses such an index by classical choice and proves that the selector agrees for v and −v. This is enough for the reflected bit identity. No continuity of the selector is used.
3. For the whole box and every iterated face or trisection, an interval crossing zero has midpoint zero. Zero never becomes a grid vertex. When the first k axes straddle zero in a cell of dimension at most k, all other axes are fixed. The tested kth axis therefore has nonzero coordinate. On the prescribed sides its sign is unchanged, also for a plane axis because the height is then one. This justifies the use of the indicator profile only in the required dimensions.
4. For the top cell, exactly the positive face of the final axis contributes one among the four plane faces. After any nonempty collection of quotient faces has been fixed, the lower-dimensional plane contributions vanish by the prefix count. In the alternating-face identity a successful deletion from a nonalternating sign word must remove one of an adjacent equal pair. Deleting the other yields the same word. An alternating sign word contributes once. Lean uses a duplicate-free enumeration of the quotient axes, whose specific order is immaterial to this cancellation.
5. The interior count is zero by uniform continuity and a positive minimum norm on the compact box. For sufficiently small cells a coordinate strictly separated from zero at the center keeps its strict sign throughout the cell, so its iterated boundary term vanishes. This contradicts the boundary count of one, even for m=0 when the quotient-face sum is empty.

## Scope check at order seven

There is a concrete reason that the two ingredients alone stop at six. Consider the reflected monic polynomial

    p(x) = (1+x³)(1+x+x²/4+x³+x⁴).

All its coefficients are positive. From p(x)p(−x) the coefficients of the negative-square polynomial in ascending order are 1, 1/2, 1/16, 3/2, 3/2, 1/16, 1/2, 1. The cubic supplies two right-half-plane roots. Dividing the quartic by x² and setting y=x+1/x gives y²+y−7/4. The two values (−1±√8)/2 lie on opposite sides of zero inside (−2,2), giving one further right-half-plane pair and one left-half-plane pair. Hence the coefficient tests permit four bad eigenvalues. This is a stress test of the counting method only. It supplies no realization satisfying both sets of principal-minor inequalities. The theorem `stability_seven_of_delete` explicitly requires the additional hypothesis on a principal deletion's own square.

## Addendum on the parity theorem in all orders

I also checked the subsequent section of `parity.tex` against `ExtDef`, `Extended`, `ExtOps`, `Quaternion`, `Double` and `PairPeel`. The conclusion of `MF31.Cube.four_dvd_badCount` concerns the cardinality of a filtered multiset of reflected roots. It counts algebraic multiplicities. I found no additional hypothesis on the original matrix beyond the two strict principal-minor conditions.

The extension domain requires nonnegative weights, a zero among the three polynomial coefficients, and either a positive sum of those coefficients or an apex parameter at least one. When all three coefficients vanish in the actual box construction, the plane parameter is zero and the apex parameter is exactly one. The domain therefore covers every point used by the proof. It need not cover arbitrary positive apex parameters with three zero polynomial coefficients.

For two bad pairs I checked both portions of the four-dimensional matrix patch. Up to and including s=1/2, the coupling is upper triangular and a vanishing determinant of either two-dimensional polynomial block would require all three coefficients positive. Beyond s=1/2 the original off-diagonal coupling has disappeared. For either choice of the signs ε and ε′, the reflection or identity J = diag(1,−εε′) satisfies the required intertwining identity with the transpose of the second block. This gives the claimed scalar product with the transpose, strictly positive due to the term (2s−1)². At the join both formulas agree. The upper triangular construction and real similarity then allow arbitrary couplings and repeated roots.

The peeling argument inherits only the exclusions on the two axes. Removing two bad pairs reduces the count by exactly four, and an empty quotient is permitted. An odd number of bad pairs would leave an even number after removing one pair. The extension of this quotient contradicts the same box lemma. The resulting divisibility condition still permits four bad eigenvalues. A build importing `MF31.PairPeel` reported only the same three standard axioms for both `four_dvd_badCount` and `four_dvd_count`.
