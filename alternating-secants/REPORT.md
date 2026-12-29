# Semantic audit of the TR-31 target

Reviewed on December 29, 2026. This is a local comparison to the [problem statement](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-31/README.md), blob `ead2f1b394b8437f68f175a03ed1d7deae9fbbf6`. For the geometry, [the detailed audit](notes/geometry.md) records the evaluation maps and the four upper bounds. The names in this report are relative to the namespace `TR31`.

## What the statement means

[Geometry.lean](lean/TR31/Geometry.lean) has the following target.

```lean
def FourExceptionConjecture : Prop :=
  ∀ p N s : ℕ, 3 ≤ p → 2 * p ≤ N → 1 ≤ s → secantDim p N s = predictedDim p N s
```

Using naturals loses no admissible integer. For these inputs natural subtraction agrees with ordinary subtraction in the formula for the cone dimension. The result concerns all positive ranks, including the case where the expected dimension equals the ambient dimension exactly.

* The field is Mathlib's complex field. The vector space is the space of functions from `Fin N` to that field. Its exterior power and the alternating product are Mathlib's `exteriorPower` and `ιMulti`. Every ordered frame is allowed. Thus the cone contains zero.
* `coneSums` uses one element of the cone at each index of `Fin s`. The basis map `plucker` is a linear equivalence. It retains every coordinate indexed by a set of exactly p distinct rows. Its codomain has dimension `N.choose p`.
* `secant` closes the image of these sums in that basis by taking the common zero set of the vanishing ideal. `secantDim` is `ringKrullDim` of the quotient by the vanishing ideal of the closed set. The ambient dimension is the vector dimension of the exterior power. Neither projectivization nor a metric closure enters the definition.
* `expectedDim` takes the minimum of `N.choose p` and `s * (p * (N - p) + 1)`. The added one is the radial direction. The Grassmannian of vector p-planes has projective dimension one smaller than its affine cone.
* `predictedDim` changes exactly four values, by pattern matching on the three naturals. The equality is in `WithBot ℕ∞` via the natural-number embedding. The rank theorem in particular excludes the infinite and bottom values here.

| p | N | s | Ambient | Single cone | Expected | Predicted |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 3 | 35 | 13 | 35 | 34 |
| 4 | 8 | 3 | 70 | 17 | 51 | 50 |
| 4 | 8 | 4 | 70 | 17 | 68 | 64 |
| 3 | 9 | 4 | 84 | 19 | 76 | 74 |

[Statements.lean](Statements.lean) prints the definitions and central types. Its final example independently expands the four branches and the entire minimum formula. [Resolution.lean](lean/TR31/Resolution.lean) also states `defective_iff`, a biconditional about strict inequality with `expectedDim` that names the four triples directly.

## Chain of implications

| Link | Lean evidence | Scope |
|---|---|---|
| Exterior basis and ordered minors | `plucker_wedge`, `plucker_coneSums`, `secant_eq_closure` | Exact equality of the Zariski closures, even for singular frames |
| Coordinate ring | `vanishingIdeal_polynomialImage`, `polynomialImageEquiv`, `secantDim_eq_trdeg` | Evaluation over an infinite field and the dimension of a finite type domain |
| Generic rank | `trdeg_eq_rank`, `secantDim_eq_secRank` | Characteristic zero, rational functions in **all** the parameter entries |
| Maximal rank | `jacobianAt_pluckerSum`, `secantDim_isGreatest` | Some complex specialization attains the dimension, all are bounded by it |
| Affine cone tangent | `zariskiTangent_wedge`, `zariskiTangent_wedge_finrank` | Positive exterior degree and a linearly independent frame, precisely the nonzero wedge case |
| Propagation | `secRank_concave`, `secRank_one`, `secRank_le_expected`, `secantDim_of_critical` | Nondecreasing, subadditive ranks and the two adjacent critical counts, including equality |
| Exceptional formats | `four_dimensions`, `small_cubic`, `small_quartic` | Universal upper bounds and attained lower bounds, including neighboring ranks |
| Finite specialization | `secantDim_eq_grid_max`, `Integral.preserved`, `Integral.existsUnique_first` | Exact rank on a bounded grid, an explicit CRT point preserving the necessary minor and a unique rule for choosing its indices |

The formal argument computes dimension via the differential. It has no hypothesis about smoothness of secant varieties. The paper also relates this computation to Terracini's lemma at general smooth points. The latter interpretation is explanatory. The equality of Krull dimension with generic Jacobian rank, the intrinsic tangent to the cone at a nonzero wedge and the sum-of-columns calculation are the formal ingredients.

## Exhaustion of all formats

[Assembly.lean](lean/TR31/Assembly.lean) separates the proof into named obligations in the proposition `Pieces`. The general implication `Pieces.all` has this premise. [Resolution.lean](lean/TR31/Resolution.lean) supplies it with `verified_pieces`. The target `four_exception` has neither a `Pieces` argument nor any implicit certificate, rank or genericity premise. The distinction matters in reviewing intermediate results such as `Cubic.full`, which uses a different interpolation scheme and has explicit finite hypotheses.

| Exterior degree | Vector dimensions | Construction used by the final theorem |
|---|---|---|
| 3 | 6–9 | Universal upper bounds and individual minor checks |
| 3 | 10 and higher | `Cubic.all`, two anchor progressions, nine classes mod 9 and checked residual cells |
| 4 | 8 | `small_quartic`, including both exceptional values |
| 4 | 9–26 | `Direct.standard` |
| 4 | 27–144 | `Forest.Quartic.middle`, induction on vector dimension |
| 4 | 145–234 | `Bridge4.all`, included in the same interval proof |
| 4 | 235–494 | `Opening4.all`, integer cuts using the cubic theorem |
| 4 | 495–4095, then 4096 and higher | `Large.four_all`, bounded recursion followed by polynomial inequalities |
| 5 | 10–20 | `Direct.standard` |
| 5 | 21–81 | `MiddleFive.all`, using the cubic and smaller ordinary results |
| 5 | 82–255, then 256 and higher | `Large.five_all`, bounded recursion followed by polynomial inequalities |
| 6–16 | Below `Large.cutoff` | 24 small endpoints, 2,528 two-cut plans and 302 proof trees |
| 6–16 | At or above the cutoff | `Large.of_cutoff` |
| 17 and higher | Every admissible dimension | `Large.from_seventeen`, also covered by `of_cutoff` |

The cutoff values, in degrees 6 through 16 in increasing order, are 1030, 217, 103, 68, 53, 45, 40, 38, 36, 35 and 34. The cutoff branch covers the full interval starting at twice the degree for every degree at least 17. The rules for invoking the ordinary result inside finite trees require a strictly smaller vector dimension, at least 10, and an allowed lower or equal exterior degree. They cannot invoke the current result circularly or request ordinary rank at a defective format.

For integral witnesses see [Minors.lean](lean/TR31/Minors.lean). The determinant is of an actual submatrix of the integer column-replacement Jacobian. Its order is the predicted dimension, including at the four exceptions. The frames produced by the Chinese remainder theorem are specified by a formula, with no randomized choice. The label of the selected pair of lists is minimal among nonvanishing determinants of that order. This construction is for explicitness. Its integers are much too large for the finite replays.

## Checked conclusion

The [clean build](logs/clean-build.log) accepted the closed theorem. The [printed proof](logs/statements.log) reads `Pieces.all verified_pieces`. The final expanded example in `Statements.lean` also elaborated and the [working replay](logs/reproduction.log) succeeded. In particular, the word “expected” in the target means the specified minimum, including the radial direction, and the four comparisons are equalities of actual affine dimensions. The independent strict-inequality statement is an if-and-only-if with all three domain hypotheses and the exact four triples. No rank bound, finite certificate or geometric equivalence occurs among its premises.

[The axiom list](logs/axioms.log) was checked for 78,548 declarations in all 997 project modules. The [main theorem traversal](logs/dependencies.log) found 118,964 declarations including 74,699 local declarations, with 2,275,950 direct edges. The graph starts at the theorem, so it omits supplementary results the theorem does not need. Both checks returned exactly `propext`, `Classical.choice` and `Quot.sound`. The [three data tables](notes/checking.md) were byte-identical after the standalone and working runs.

## Limits of the verification

The reusable formal results and the exact-arithmetic checks have different coverage. The paper presents additional proofs via a step-27 cubic argument, mixed fourth- and fifth-degree interpolation and a larger high-degree forest. Their external inventories are not premises of `four_exception`. The directories with integer text records and Python/C++ verifiers also include experiments and alternative certificates. No claim is made that every external program, auxiliary theorem or historical result discussed in the paper has been formalized.

[Audit.lean](Audit.lean) checks all imported project declarations, including private and generated ones. [Walk.lean](Walk.lean) separately reads the expressions of the transitive dependencies of the classification. Both fail on any axiom outside the stipulated three. An import-based kernel replay checks selected modules. It uses the Lean distribution's own kernel. The separate [Nanoda replay](notes/checking.md) covers selected theorem groups. No replay of the entire classification by an independent kernel, catalog-maintainer validation or human peer review is claimed.
