# Lean verification and semantic audit

**2026-12-29.** [Tool versions and executable digests](logs/versions.log) · [build](logs/build.log) · [statements](logs/statements.log) · [axioms](logs/audit.log) · [traversal](logs/walk.log) · [fresh rebuild](logs/clean-build.log) · [Lean replay](logs/leanchecker.log) · [arithmetic replays](logs/test.log)

## What the universal theorem says

Open [Trace.lean](lean/RA17/Trace.lean) at `RA17.trace_classification`. For all naturals $d,r$, set $h=$ `RA17.Graph.answer d r`.

1. There is a list of $h$ integer $d$ by $d$ matrices. For all real $X,Y$ of respective ranks at most $r$, equality of the $h$ traces of the transposed probes against the inputs implies $X=Y$.
2. For every natural $m<h$ and **every list of $m$ real matrices** there are distinct real $X,Y$, each of rank at most $r$, giving equal traces at every index.

The theorem has no additional premises. It includes all pairs in the problem. The ordering of quantifiers fixes one list before the inputs. The matrices have two unrestricted finite indices and scalars in the indicated field. Zero measurements are allowed in the minimization. The bound $2dr$ excludes zero on the requested domain. No program for computing an inverse, conditioning guarantee or prior distribution of inputs is assumed.

The mathematical specification `mu` uses the least natural number satisfying `Achievable`, whose nonemptiness is proved using all coordinates. The executable expression `Graph.answer` is defined independently. It divides the exponent of 2 in a positive integer by the binary block width using natural division. There is no call to `mu`, an oracle for feasibility over the reals, or an unbounded search for a satisfying witness in this expression.

## Claim-by-claim checks

All declaration names below are relative to `RA17`. [Statements.lean](Statements.lean) prints key definitions and the signatures and transitive axioms of 272 declarations. Its [output](logs/statements.log) supplies the precise types, including the helper hypotheses omitted from this outline.

| Claims | Source and semantic checks |
| --- | --- |
| Rank doubling and uniformity | [Recovery](lean/RA17/Recovery.lean) proves `rank_le_iff_difference` by splitting a factorization through dimension $2r$. The converse uses subadditivity. `uniform_iff` concerns one fixed list. `measure_probes` represents arbitrary linear maps, and the measurement coordinates are trace pairings. |
| Minimum and subspaces | `mu_eq_sq_sub_M` assumes $2r<d$. The convention in `HighRank c` is rank at least $d-c+1$ on every nonzero member. `mu_full` covers $d\le2r$. [Spaces](lean/RA17/Spaces.lean) proves `attained_iff_le_M`, including dimensions below the maximum. [Bounds](lean/RA17/Bounds.lean) proves `mu_corank_one` and `lower`. |
| Polynomial model | [Energy](lean/RA17/Energy.lean) uses the squared norm residual, every ordered minor of size $2r+1$ squared, and all readings squared. The box normalization preserves the obstruction. [Minors](lean/RA17/Clifford/Minors.lean) proves the factor $(k!)^2$ relating ordered and subset sums. For a pencil the positivity criterion includes injectivity of its parameter map. |
| Effective margin | [Words](lean/RA17/Words.lean), [Height](lean/RA17/Height.lean), [Cells](lean/RA17/Cells.lean), [Separation](lean/RA17/Separation.lean) and [Margin](lean/RA17/Margin.lean) verify the signed monomial bounds, integer projection growth, projection of sign information through both quantifier blocks and the interval near zero. The height recurrence starts from the enlarged budget and projects exactly the number of scalar variables besides the margin. Tau Ceti supplies integer projection and delineation results. The resulting positive uniform margin holds for some winning list whenever one exists. |
| Finite reduction | [Grid](lean/RA17/Grid.lean) bounds the score error under simultaneous rounding. [Graph](lean/RA17/Graph.lean) proves `sound` and `complete` for $m\le d^2$. The target comparison includes equality and the edge is strict. `min_bound` treats larger covers separately. `min_attained` proves existence at the true minimum. `Graph.integer_sound` checks integer scaling. |
| Arithmetic answer | [Sieve](lean/RA17/Sieve.lean) proves inclusion-exclusion and extraction of the first nonzero block without carry into the next one. `Graph.integer_pos`, `Graph.width_eq`, `Graph.two_adic_formula` and `Graph.answer_eq_mu` supply the identities in §1. [Classification](lean/RA17/Classification.lean) proves `iff_enough` for any list length, and `strict_gain` compares with $4dr-4r^2$ under $2r\le d$. The equality of that number with the optimal **complex** count is external background. |
| Second formula and witnesses | [Formula](lean/RA17/Formula.lean) proves `test_iff` and `obstruction_iff` for individual counts. Its alternative expression counts failures through $d^2-1$. `optimal_nonempty` and `optimal_sound` give integer systems and `no_smaller` excludes every shorter real list. `counts_agree` connects this construction to the graph answer. `evaluate_spec` validates fast boundary branches. |
| Rational realization | [Pencils](lean/RA17/Pencils.lean) proves `rational_iff` for a given attainable dimension and corank parameter. `grid_pencil` supplies an explicit rational margin on a prescribed finite grid. This guarantees some rational subspace. It does not imply a rational basis for an arbitrary given real subspace. |
| Rank one | [Bands](lean/RA17/Bands.lean) proves `Bands.rank_one_gain` under $d\ge2$ and $d-1\ne2^j$ for every natural $j$. The proof passes from real outputs to complex tests using reflection, then rescales over the complex numbers. Algebraic independence and the sumset estimate exclude every collision. No randomness or hypothesized generic family is required. |
| Size seven and corank three | [Seven](lean/RA17/Seven.lean) proves `Seven.mu_seven_two` with 128 support checks by kernel reduction. [C3](lean/RA17/C3.lean) proves `C3.corank_three_gain` for $2r+3=d\ge7$ and $d\equiv\pm1\bmod8$, and `C3.ten_dimensions` for all these orders. Word joins are verified for arbitrary lengths. The choice of permutations may depend on a hypothetical obstruction. The choice of probes may not. The projection uses bounded orbits under field embeddings, with no assumption of continuity of those embeddings. |
| Explicit systems | [Diagonal](lean/RA17/Diagonal.lean) gives the complex-count upper bound over the reals. [Four](lean/RA17/Four.lean) proves the SOS identity and the size-four and size-twelve upper bounds. [Margin](lean/RA17/Four/Margin.lean) proves sharpness for that specific pencil. [Six](lean/RA17/Six.lean) proves the exact 19-row construction, its 17-dimensional kernel and minimum nonzero rank at least three. [Clifford](lean/RA17/Clifford.lean) gives designs, including upper bounds 56, 247 and 568. The numerical entries in the auxiliary JSON files are checked separately by Python. |
| Transport | [Reflection](lean/RA17/Six/Reflection.lean) uses an actual orthogonal design in $k$ variables of order $N$ with enough room for the compression, $dk\le N$. The reflected pencil has order $N-d$. The corank comparison requires the resulting side length to admit the rank condition. `eventual_symmetry` supplies a threshold existentially. It gives no small explicit onset. |

## What was run

In the standalone project run the following commands.

```sh
lake build
./code/audit.sh
./code/clean.sh
./code/test.sh
for group in main formula examples propagation bands seven corank
do
  ./code/independent.sh "$group" >"logs/nanoda-$group.log" 2>&1 || exit 1
done
```

Lean 4.37.0-rc1, Tau Ceti `e0e414ce57522ba17560057ad0d7f2edab91bf0c` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` were used. [The manifest](lake-manifest.json) pins the entire external dependency set. The fresh build uses a new project directory with no local oleans and shares the external dependency cache after checking revisions and tracked files. It does not build every third-party library from source. The scripts use a POSIX shell. The exact arithmetic experiments require only the Python standard library.

[Audit.lean](Audit.lean) calls Lean's axiom collector on **every** project declaration including private ones and rejects project axioms. It checked 1,850 module listing entries across 67 modules. The [per-declaration report](logs/declarations.tsv) includes repeated equation-lemma names emitted in different modules. [Walk.lean](Walk.lean) independently deduplicates these to 1,833 names and visits all their transitive dependencies. The [node table](logs/reachable.tsv) and [edge table](logs/adjacency.tsv) contain 62,980 names and 1,562,912 edges. ID zero is the classification theorem. All project declarations are additional starting nodes. [The Python audit](code/audit_dependencies.py) checks referential integrity and reachability. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no project proof holes or external solver axioms.

Lean's own checker replays the project modules. The separate Nanoda workflow requires the matching `leanexport` and `nanoda_bin` executables under the toolchain's bin directory. The scripts inspect exported theorem names and proof references and record SHA-256 digests before checking the terms with [this configuration](code/nanoda.json). [Main](logs/nanoda-main.log) · [formula](logs/nanoda-formula.log) · [examples](logs/nanoda-examples.log) · [propagation](logs/nanoda-propagation.log) · [rank one](logs/nanoda-bands.log) · [seven](logs/nanoda-seven.log) · [corank three](logs/nanoda-corank.log). Groups overlap, so their declaration totals should not be added. A separate attempted [Lean4Lean run](logs/lean4lean.log) failed on the olean header. No Comparator run is claimed.

## Scope and limitations

The numerical lower bounds from the index, degree, Euler and Stiefel–Whitney arguments in the [historical comparison](research/bounds.md) are conventional, including the rectangular refinement R. The simple strict-gain converses rely on the prior odd-degree obstruction. The special numerical equalities 11, 19, 35, 139 and 247 are consequently separate from the formal optimum expressed by the enormous integer formula. No interior instance of the latter is represented as evaluated in full.

The optional [symbolic even-size construction](research/ten.md), the alternative [configuration count](research/seven.md), the alternative [boundary recurrence](research/c3-review.md), numerical search and exact contraction and elimination programs are supplementary. The formal proofs of the corresponding principal upper bounds use other methods. The JSON and Python programs are outside the trusted formal proof. [The local post-proof review](research/referee.md) records an earlier snapshot and its subsequent updates. It is an AI review and carries no official endorsement.
