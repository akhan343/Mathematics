# Independent replay of the finite proof trees

The [forest auditor](../code/audit_forest.py) checks the combinatorial and finite-field inputs of five families of proofs. It uses the Python standard library and two independent verification modules, [orbit_audit.py](../code/orbit_audit.py) and [binary_check.py](../code/binary_check.py). It reads the saved trees and the sparse binary specializations. It never calls the search routines or evaluates the proposed Lean inverses.

## Commands and scope

Run these commands from the project root with assertions enabled.

```sh
mkdir -p build
python3 code/test_audit_forest.py
python3 code/audit_forest.py --pivots build/forest-pivots.jsonl
```

The seven regression tests include invalid induction parameters, an invalid repeated run, a malformed leaf reference, a failed determinant and an incorrect two-cut allocation. The full replay can be restricted to one family with `--family compact`, `--family compact-extra`, `--family middle4`, `--family middle5`, or `--family high`. The partial mode `--routes-only` omits determinant verification.

The checker uses affine dimensions and vector-space dimension $N$. For a given degree $p$, it tests the two adjacent critical ranks $\lfloor M/d\rfloor$ and $\lceil M/d\rceil$ with duplicates removed, where $M=\binom Np$ and $d=p(N-p)+1$. Its conclusions about the tree inputs depend on separately proved geometric rules and the ordinary rank induction. The Python replay alone makes no assertion about complex secant dimensions. The relevant formal statements are in `TR31.Forest`, `TR31.ForestFast`, `TR31.NodePromote`, and `TR31.LayerGeometry`.

| Family | Formats | Tree roots | Splits | Stationary leaves | Promoted leaves | Numerical leaves | Distinct minors | Columns | Largest order |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| compact | 11 small formats | 20 | 951 | 394 | 222 | 375 | 230 | 68,349 | 1,528 |
| compact-extra | 6 small formats | 11 | 349 | 163 | 84 | 124 | 95 | 26,980 | 1,076 |
| middle4 | $p=4$, $27\le N\le234$ | 413 | 38,501 | 12,801 | 25,532 | 994 | 65 | 70,378 | 2,911 |
| middle5 | $p=5$, $21\le N\le81$ | 119 | 2,628 | 2,051 | 683 | 132 | 73 | 16,747 | 542 |
| high | Residual high-degree trees | 302 | 3,253 | 2,388 | 0 | 1,469 | 1,052 | 1,047,754 | 2,480 |

The middle4 line covers the original longer list of saved trees. In the final Lean assembly, `TR31.Forest.Quartic.middle` uses tree proofs through dimension 144 and the separate `TR31.Bridge4.all` argument in dimensions 145–234. The [degree-four arithmetic auditor](../code/orbit/opening4_audit.py) checks the latter route and `TR31.Opening4.all`.

The [recorded run](../logs/forest-audit.log) on 2026-12-29 with CPython 3.15.2 took 1.54 seconds for compact, 0.59 for compact-extra, 16.48 for middle4, 0.53 for middle5 and 34.74 for high. These are elapsed times including pivot export on a shared machine, totalling about 54 seconds. They exclude Lean compilation.

Repeated minor keys are counted once within each family. Keys can recur across families. In total the five runs check 1,515 named witnesses covering 1,230,208 columns. Every selected minor has determinant one modulo two. Each line of the [pivot file](../certificates/forest-pivots.jsonl) contains `[label,p,n,rowMasks]`. The label identifies the Lean namespace under `TR31.Binary`. Take all the stored columns, in order, restricted to those rows. The [binary notes](binary.md) explain the packing, field operations and computational complexity.

The compact cases are $p=4$ in dimensions 24–26, $p=5$ in 19–20, $p=6$ in 17–18, and $p=7,8$ in 16–17. The compact-extra cases are $p=4$ in dimensions 22–23, $p=5$ in 17–18, $p=6$ in 16 and $p=7$ in 15. Together these families replace the largest direct specializations in the formalization. The high-degree range has 2,854 endpoints up to the ratio cutoff. Of these, 2,528 use the two-cut bound and 24 are assigned to the small-format proofs. The remaining 302 have explicit trees. The high numerical leaves include 28 additional witnesses named `Patch`. This choice of certificates differs from the [earlier uncompressed orbit audit](orbit-audit.md), which uses all 2,830 nonsmall high endpoints and a separate set of numerical tests.

## Checks

The compact and middle families use JSON under `certificates/`. Each record gives the initial weight adjustment and two trees. Optional fields specify the number of tangents through the new axis and the size of a first repeated run. A repeated run allows two sets of copies of the same coordinate space to choose different axes on the next cut. The auditor independently reconstructs the two tangent balls, their overlap, the new transverse coordinates, and any deletion of excess coordinates. Every recursive cut is checked by partitioning the actual mask lists. It charges each removed free line separately and checks weight conservation. Complementation reverses the exterior degree and swaps the two star counts.

At a promoted leaf, the auditor checks the strict decrease of the ambient dimension and the permitted range of the lower-dimensional ordinary theorem. It charges each group above the chosen width threshold at the cost of a whole tangent. An exceptional shape in this part must be contained in a tangent ball or have complementary masks contained in a dual tangent ball. It then tests the stationarity inequality at the end of every remaining occupied width. Numerical leaves are normalized by duality and sorting. The stored masks must exactly match these lists with multiplicities.

For the high range, the auditor enumerates endpoints until the first $N$ satisfying $p\binom Np\ge 41N(p(N-p)+1)^3$ and checks that degree 17 begins at the cutoff. It parses the plans in `lean/TR31/Layered.lean`, verifies both layer bounds and the individual width inequalities, and checks the list of uncovered endpoints. It parses every high tree from the generated Lean data in `lean/TR31/High/Case*.lean`. At each numerical leaf it checks the named mask list and replays the binary linear substitutions. The high audit covers the patched cases directly.

## Discovery and formal replay

The deterministic numerical replay works from the saved masks and substitutions without random sampling. The discovery scripts used CPython 3.15.2. Commands to regenerate the compact and middle families from the project root follow. These write the source data again, so use a separate copy when comparing against a recorded run.

```sh
python3 code/orbit/compact.py
python3 code/orbit/middle4.py
python3 code/orbit/small4.py
python3 code/orbit/trail.py
python3 code/orbit/join4.py
python3 code/orbit/middle5.py
```

The `--emit` option for compact and middle5 uses the stored trees. The compact generator handles both compact families by default. Use `--extra-only` to regenerate the six additional formats alone. In degree four, run `small4.py` after `middle4.py` for the 16 endpoints requiring more search. Its extra cuts keep tangent spaces in degree three, send at most one star to degree two, and test small residual lists by exact binary rank. For $(4,26,168)$ the first 28 identical groups are divided into runs of 10 and 18 before cutting. The smaller degree-five proofs use one extra choice of slack at $(5,26,620)$ and one additional outside-axis preference when a residual list would otherwise be too large.

```sh
LEAN_NUM_THREADS=1 lake build TR31.FourChain TR31.Compact TR31.CompactExtra TR31.MiddleFour TR31.MiddleFive TR31.High.Join
LEAN_NUM_THREADS=1 lake env lean code/ForestAudit.lean
```

The [clean build log](../logs/forest-compact-clean.log) records the two compact families and the degree-five family. The [Lean auditor](../code/ForestAudit.lean) prints seven theorem statements, the hypotheses of the inductive arguments, and their axiom lists. It then calls `collectAxioms` on each declaration in the imported transfer, layer, opening, forest, compact and quintic modules selected by its prefix list. The [audit log](../logs/forest-axiom-audit.log) records 3,092 declarations from 92 modules. All have transitive axiom dependencies contained in `propext`, `Classical.choice` and `Quot.sound`.

The compact and quintic theorems take the geometric rules and lower-dimensional results as arguments. Their assembly with the remaining dimensions and the geometric bridge belongs to the top-level Lean build.
