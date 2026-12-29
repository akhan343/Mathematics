# Semantic audit of the recovery and projection lemmas

Checked on 2026-12-29 using the toolchain and dependency revisions in this directory. Run `lake build RA17.Recovery RA17.Box RA17.Bounds RA17.Diagonal RA17.Height` in the directory containing `lakefile.toml`. The files print axiom dependencies of their main theorems. The reported dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## The measurement problem

In [Recovery.lean](../lean/RA17/Recovery.lean), `Mat d` is the full real matrix type indexed on both sides by `Fin d`. Rank is Mathlib's column rank. Neither symmetry nor a sign condition is imposed. The naturals include zero and the theorem quantifies over real values without any finite-precision interpretation.

| Lean statement or definition | Check against the intended meaning |
| --- | --- |
| `measure`, `measure_apply`, `measure_sum` | Component `i` is the trace of the transpose of the supplied matrix times the input. Expanding the trace gives the entrywise inner product. |
| `measure_probes` | Every linear map into `Fin m → ℝ` has a trace representation. Its coefficient at a given matrix position is the output on the corresponding matrix unit. |
| `Uniform`, `Achievable` | One list of `m` measurement matrices must distinguish every pair of inputs of rank at most `r`. Repeated and zero measurements are permitted. |
| `rank_le_iff_difference` | No hypothesis on `r` relative to `d` is needed. Tau Ceti factors a low-rank input through the padded inner dimension `2*r`. The first `r` terms give the first summand, and the negative of the other `r` terms gives the subtrahend. Rank subadditivity proves the reverse implication. |
| `uniform_iff` | For every matrix list individually, uniform recovery holds exactly when every matrix of rank at most `2*r` mapping to zero equals zero. |
| `exists_measure_ker`, `dim_le_measure_add_ker` | A subspace can be the kernel of `m` measurements precisely when its codimension is at most `m`. The quotient embeds in the output space, and rank-nullity proves necessity. |
| `mu`, `achievable_mu`, `mu_le`, `mu_le_sq`, `achievable_iff` | `mu` takes a natural minimum over feasible counts, with existence witnessed at `d^2`. The minimum itself works and all larger counts work. This definition uses classical choice. Separate finite calculations must be compared with this minimum before they certify the original problem. |
| `HighRank`, `Attained`, `M`, `attained_M`, `dim_le_M` | Every nonzero member of an admissible real linear subspace has rank at least `d-c+1`. The maximum is taken through `d^2` and is attained. The intended range is `1 ≤ c ≤ d`. Use beyond that range involves truncated natural subtraction. |
| `uniform_iff_highRank`, `mu_eq_sq_sub_M` | The kernel condition translates to the rank threshold with `c = d-2*r` for `2*r ≤ d`. The complementary-dimension identity is stated for `2*r < d`. |
| `mu_full` | If `d ≤ 2*r`, the entire matrix space is the difference cone, so the map is globally injective and the exact minimum is `d^2`. This covers the requested boundary. |

## The compact polynomial test

[Box.lean](../lean/RA17/Box.lean) identifies one set of entry vectors with the full list of measurement matrices and another set with the input space.

* `achievable_box` proves that one may restrict all measurement entries to the closed interval from −1 to 1. A common positive scalar equal to the reciprocal of one plus the entrywise absolute sum works even for an empty list.
* `minorPower_pos` tests rank greater than `k` by summing squares over pairs of embeddings of `Fin (k+1)` into `Fin d`. Every unordered minor occurs `((k+1)!)²` times. The positive factor preserves the zero set. When `k ≥ d` the sum is empty. The proof uses Tau Ceti's theorem characterizing rank by minors.
* `minorPower_pencil` states that strict positivity on nonzero parameter vectors is equivalent to injectivity of the parameterization **and** the rank threshold for every nonzero image matrix. This distinction matters if the supplied coefficient matrices are dependent.
* `residual_eq_zero` characterizes a zero of the sum of three nonnegative quantities, namely the squared error in the squared unit norm, the sum of squared measurements and the sum of squared minors. A zero has squared norm one, all measurements zero and rank at most `2*r`.
* `normalize_to_box` and `uniform_box` give the equivalence on the entire closed unit box. Every nonzero forbidden matrix scales to a unit one in the box without changing its rank or kernel membership. This avoids arbitrary bounds on the condition number or the low-rank factors.

## Direct bounds and a family with exact counts

[Bounds.lean](../lean/RA17/Bounds.lean) proves `lower_of_achievable` and `lower` with hypothesis `2*r ≤ d`. The first `2*r` columns give a `d*(2*r)`-dimensional space lying entirely in the difference cone. In odd dimension, `dim_le_one_of_odd` excludes higher-dimensional nonsingular spaces. Continuity of determinant on the punctured subspace and its sign reversal under negation force a zero as soon as the dimension exceeds one. Mathlib supplies connectedness of a real vector space with one point removed in dimension at least two. The identity line gives `one_le_M` when `0 < d` and `1 ≤ c`. The exact statements `M_one` and `mu_corank_one` establish respectively `M(d,1) = 1` for odd `d` and `mu(2*r+1,r) = (2*r+1)^2 - 1` for every natural `r`. These are known cases, including Xu's odd corank-one family.

[Diagonal.lean](../lean/RA17/Diagonal.lean) proves the general real upper bound by diagonal interpolation. For `c ≤ d`, `Diagonal.extend_corner` identifies the top left `c × c` block with the free input. In particular `Diagonal.extend_injective` gives dimension `c²`. For each signed diagonal offset `h = column − row`, let `ℓ = max(c−|h|,0)`. The polynomial of degree less than `ℓ` interpolating the first `ℓ` values is evaluated at all consecutive nodes of the output diagonal, with the empty input producing zero. By `Diagonal.many_samples`, a nonzero polynomial gives at least `d-c+1` nonzero entries. `Diagonal.highRank` selects the greatest occupied offset and shows that the submatrix on its nonzero entries is lower triangular with nonzero diagonal.

`Diagonal.tests` measures every entry outside the initial square after subtracting the interpolated value. The choice of an enumeration is immaterial. `Diagonal.collect_ker` works for **every** bijection between the measurement labels and those outside positions. `Diagonal.tests_kernel` identifies the kernel, and `Diagonal.tests_uniform` proves uniform recovery for `c = d-2*r` when `2*r ≤ d`. The results `sq_le_M` and `mu_le_complex` are lower and upper bounds respectively. The latter name refers to the benchmark `d²−(d−2r)²`. Its Lean type concerns real matrices only. The argument does not establish the complex lower bound or force equality over the reals.

### Exact reproduction of the diagonal matrices

[interpolation.py](../code/interpolation.py) takes (d,r) in the problem range and outputs a JSON file containing the measurements and a basis of their kernel. The extrapolation weight at integer target `t ≥ ℓ` for node `u` is

```text
(-1)^(ℓ-1-u) binomial(t,u) binomial(t-u-1,ℓ-u-1).
```

This follows by splitting the Lagrange product over the consecutive nodes before and after `u`. It also shows that all entries are integers. The independent verifier checks integer entries, the identity corner of the kernel basis, the unit pivots of measurements, and vanishing pairings. It recognizes diagonal polynomials by zero forward differences of order `ℓ`. For a sequence of length at least `ℓ`, this holds exactly when the sequence agrees with a polynomial of degree below `ℓ`. Such a polynomial has zero differences by repeated degree reduction. Conversely the first `ℓ` values determine a unique polynomial by interpolation and the same zero-difference recurrence determines every subsequent value. Order zero means that the entire diagonal vanishes. The JSON parser, binomial formula and difference test are outside Lean. The universal rank argument for the identified kernel is in Lean.

```sh
python3 code/interpolation.py test
python3 code/interpolation.py generate 6 1 > /tmp/diagonal-6-1.json
python3 code/interpolation.py verify /tmp/diagonal-6-1.json
```

Python 3.15.2 passed all 36 parameter pairs up to dimension twelve and rejected two intentionally corrupted certificates. Dimension six at rank one yields 20 measurements and a kernel of dimension 16 in this construction. The smaller count discussed in the literature requires a different kernel.

## One-step elimination bounds

[Height.lean](../lean/RA17/Height.lean) uses the inductive signed-word budgets in [Words.lean](../lean/RA17/Words.lean). `Budget.mul`, `Budget.square`, `Budget.sum`, `Budget.prod` and `Budget.det` count words before cancellation. A determinant of order `k` with entries of budgets `(D,H)` has budget `(kD,k! H^k)`, including order zero. `Budget.split` bounds the degree in the eliminated variable and supplies budget `(D,H)` separately for each coefficient.

`Projection.project` proves the step for every finite family of integer polynomials on `Fin (n+1)` satisfying the input budget, without any restriction on specialization, distinctness of roots, or nonvanishing. Tau Ceti's integer Collins projection includes coefficients of all reducta and principal subresultant coefficients for every reductum with its derivative and every pair of reducta. Truncation preserves the coefficient bounds. Differentiation multiplies each surviving coefficient by an integer bounded by `D+1`. The principal subresultant determinant has order at most `2*D`. The resulting common budgets are `D + 2*D*D` and `H + (2*D)!*((D+1)*H+1)^(2*D)`. The added one in the base makes exponent enlargement valid even when `H = 0`. Cell invariance, root separation and the connection to a finite decision procedure require the other modules.

## Sources

The measurement formulation and known cases are documented in the [research bibliography](literature.md). The code imports the pinned [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) libraries. In particular, see `TauCeti.LinearAlgebra.Matrix.Rank`, `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.Analysis.Normed.Module.Connected`, `TauCeti.Geometry.RealAlgebraic.Projection.Integer`, and `TauCeti.RingTheory.Polynomial.Subresultant.Basic`. The diagonal interpolation proof implements the usual full-spark diagonal method. No priority is claimed for these bounds.
