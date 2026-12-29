# Sparse binary certificates

Search and checking began on 2026-12-29. The generation and replay scripts use only the Python standard library. The recorded runs used CPython 3.15.2. The project's toolchain and Lake manifest pin the Lean environment.

## Scope

The initial [orbit routes](orbit-audit.md) have 1,479 occurrences of numerical leaves and 1,045 distinct normalized tests. These tests have 1,037,817 columns in total. The largest test has 2,480 columns. A separate search produced 42 ordinary specializations, each covering the two critical ranks at once. The ordinary intervals are listed here.

| Exterior degree | Vector dimension | Largest direct order |
|---|---|---:|
| 4 | 9–26 | 14,950 |
| 5 | 10–20 | 15,504 |
| 6 | 12–18 | 18,564 |
| 7 | 14–17 | 19,448 |
| 8 | 16–17 | 24,310 |

The main Lean route for the ordinary supplement uses 25 direct tests of order below 6,000 and smaller recursive proofs for the other 17 formats. Six of the recursive formats use `TR31.CompactExtra` and eleven use `TR31.Compact`. The direct tests account for 52,454 columns in the main route. The larger direct tests are also available as optional standalone sources, with another 209,735 columns. The independent Python verifier covers all 42, including these 17. The final finite proof uses a modified family of trees, including some new or replacement leaves. Its counts need not equal the size of the original search inventory. For the final trees, see [the tree summary](../trees.tex) and the separate replay `python3 code/audit_forest.py`.

## Reproduction

Run the following commands from the project root. Keep Python assertions enabled for the tree auditor.

```sh
mkdir -p build
python3 code/test_binary.py
python3 code/binary_check.py --pivots build/binary-pivots.jsonl
python3 code/binary_orbit.py --output build/binary-regenerated
python3 code/direct_binary.py --output build/direct-regenerated
lake build TR31.Binary.Leaves0000
lake build TR31.Direct.P4N9 TR31.FourBlockStep TR31.FourBlockAllow
lake env lean code/BinaryAudit.lean
lake env lean code/DirectAudit.lean
```

The full replay is independent of the discovery routines. It reads the specialization data from the repository, checks their geometry against the orbit routes or the ordinary tangent ball, and computes a pivot minor over the binary field. To run a smaller test, give the verifier repeated arguments such as `--case leaf-0000 --case direct-4-9`. Each JSON line of the optional output is a list `[label, p, n, rowMasks]`. Use all columns in stored order. The first $j$ rows listed together with the first $j$ columns form a nonsingular minor for each $j$, since each new column is reduced by the preceding columns and receives a fresh pivot. For the smaller ordinary endpoint, take $j=\lfloor M/d\rfloor d$.

The generation commands use seed zero and vary the permitted supports according to a deterministic schedule. Each group is kept only if all its designated columns increase the rank. Trial failures have no implications for the dimension. Python's sampling routines can vary across releases. No random choices are needed for replay. The regenerated files can be compared against `lean/TR31/Binary`, `lean/TR31/Direct`, and the optional `certificates/direct-binary` files. In the latter directory the Lean sources have a `.txt` extension so that Lake does not include them in the normal build. For example, a direct kernel check for one of these extra tests can be run separately.

```sh
lake build TR31.DirectProof TR31.DirectEncoding
cp certificates/direct-binary/P4N24.txt build/P4N24.lean
lake env lean build/P4N24.lean
```

The logs `binary-discovery.log`, `direct-discovery.log`, and `binary-independent.log` in `logs/` record the run. The discovery counters include every column inspected during the accepted attempt, including those skipped when selecting the last partial group. The proof checks the selected columns. The files `binary-kernel.log` and `direct-kernel.log` record Lean runs during development. The corresponding `*-clean-kernel.log` files record batches from a separate clean repository. When the local workspace reused a completed batch, it took the build outputs from that clean repository after checking that the sources were byte-identical. The [main cache replay](../logs/binary-replay.log) then covered all 105 leaf modules in one invocation. The [ordinary supplement](../logs/direct-clean-link.log) also built in the separate project. The helper audits are in [binary-axiom-audit.log](../logs/binary-axiom-audit.log) and [direct-axiom-audit.log](../logs/direct-axiom-audit.log).

## Timing and coverage

The [per-module table](../logs/binary-timings.csv) can be regenerated from the saved [binary clean log](../logs/binary-clean-kernel.log), [ordinary clean log](../logs/direct-clean-kernel.log) and [independent replay](../logs/binary-independent.log).

```sh
python3 code/binary_report.py > build/binary-timings.csv
cmp build/binary-timings.csv logs/binary-timings.csv
```

The [reporting script](../code/binary_report.py) checks for a fresh build time for each of 105 binary modules and 25 ordinary modules. It looks for an axiom report listing exactly `propext`, `Classical.choice` and `Quot.sound` for each of the 1,070 leaf or endpoint theorems. Together these 1,070 tests have 1,090,271 columns. The other 17 direct witnesses are covered separately by the [ordinary Python replay](../logs/direct-independent.log). This log check is a diagnostic. The mathematical evidence is the corresponding Lean proof. During a partial rebuild, use `--partial` to list only completed modules.

| Cohort | Modules | Columns | Fastest (s) | Median (s) | Slowest (s) |
|---|---:|---:|---:|---:|---:|
| Orbit leaves | 105 | 1,037,817 | 11 | 47 | 383 |
| Direct ordinary | 25 | 52,454 | 3.9 | 46 | 449 |

The last column of the CSV gives the elapsed seconds reported by Lake for each module on the original host, with `LEAN_NUM_THREADS=1` for each clean build process. Concurrent processes and memory pressure affected these times. The measurements can overlap in time. The column totals count each numerical test once, independent of its reuse in geometric proof trees.

## Encoding and exact arithmetic

The bit at position $i$ of a mask represents coordinate $i$, starting at zero. Each packed group stores its masks consecutively, least significant mask first, using $n$ bits per mask. In a map word the image of basis vector $i$ occupies 24 bits beginning at position $24i$. The three bytes specify basis summands, with zero for an omitted summand and $j+1$ for coordinate $j$. The verifier rejects a byte larger than $n$. A linear map applies to the entire group. For a tangent ball the center mask is $2^p-1$, followed by all one-coordinate replacements. The last ordinary group can be any subset of this ball of the required cardinality.

The verifier maintains a set of masks during exterior multiplication and cancels equal terms by symmetric difference. Its elimination uses binary integers with the most significant occupied bit as pivot. The Lean checker instead certifies a proposed dual family. For each exterior basis coordinate it reads one word containing the values of all dual forms there. A sparse wedge expands into at most $3^p$ terms. Exclusive or combines their dual words. For the column at position $i$ the required result is exactly $2^i$. For $m$ columns and $M=\binom np$ ambient coordinates the left inverse uses at most $mM$ data bits, apart from indexing overhead. The sparse checker makes at most $m3^p$ terminal lookups, with balanced lookup depth $O(\log M)$. Combining two words of $m$ bits costs $O(\lceil m/w\rceil)$ operations on a machine with word size $w$. Binary Gaussian elimination in the separate verifier costs at most $O(m^2\lceil M/w\rceil)$ machine operations after column formation. These estimates omit the overhead of Lean term reduction.

## Formal interpretation

* `TR31.BinaryLeaf` flattens all groups into a list of indexed columns. `slot_range` identifies the descending coordinate enumeration with the support of the mask.
* `TR31.BinaryEval` proves correctness of sparse expansion by currying alternating forms over `ZMod 2`. `TR31.BinarySound` lifts the maps and duals to integers. The integral pairing matrix reduces to the identity, so its determinant is odd. Its image in the complex numbers is therefore nonzero.
* `TR31.BinaryProposal` and `TR31.DirectEncoding` contain data elaborators. They perform elimination to propose a lookup function. The checker accepts a completely arbitrary candidate function only after the kernel reduces the required word equalities. No theorem depends on the correctness of the elimination code.
* `TR31.BinaryGood` converts independence under endomorphisms into a dimension lower bound under automorphisms by polynomial maximal rank. `TR31.BinaryDual` handles complementary masks via the perfect exterior pairing and the contragredient action.
* `TR31.Direct.endpoints` in `TR31.DirectProof` requires $m$ complete tangent groups and one subset with $md+|X|=M$. The complete groups yield the lower bound $md$ and the entire list yields $M$. Rank propagation and the geometric bridge give all ranks over the complex numbers. Every generated ordinary module asks for exactly this conclusion, including rank zero.
* `TR31.Direct.standard` combines the direct and recursive cases by induction on the vector dimension. Its explicit hypothesis is ordinary nondefectivity in degree three for vector dimension at least ten. The theorem discharging this hypothesis is `TR31.Cubic.ordinary` in `TR31.DegreeThree`.
