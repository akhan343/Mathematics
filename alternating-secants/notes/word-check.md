# Packed sparse cubic checks

The proofs use ordinary kernel reduction with Lean's operations on natural numbers. The computation of the candidate inverse is outside the trusted argument. The proof reconstructs the matrix from the supplied frames and coordinate lists. The optional `wordData%` elaborator in `TR31.WordEncoding` turns packed bytes into proposed inverse and quotient words. It produces a data term with no proof component. The subsequent kernel checks enforce both masks and the exact row equality. Generating with `--expanded` writes the proposed words explicitly and omits the elaborator import.

## Statement and arithmetic

* `TR31.Word.word_sound` derives the modular right-inverse equations from the packed word equalities and bit masks. Both sides of each equality are proved carry-free in radix $2^{32}$. The supplied inverse uses eight bits per digit and the quotient uses 24 bits. The order is strictly less than $2^{16}$.
* `TR31.Word.check` deduces a nonzero determinant over the integers. Its row bound requires strictly increasing triples of valid coordinates. The proof checks that each replacement coordinate selects precisely the contiguous interval encoded by the adjacent offsets. A row whose three coordinates meet intervals of lengths $a,b,c$ uses $a+b+c$ scalar multiplications of packed inverse rows. Each multiplier is a two-by-two cofactor residue computed from the frame.
* `TR31.Word.Direct.correct` proves the equivalent version spelling out primitive natural-number operations. It avoids extra type class reductions in large checks.
* `TR31.Word.intervals_sound` checks monotonicity of the endpoints, then checks each column once against the interval for its own replacement coordinate. Ordered intervals are disjoint, so this implies the full condition in `TR31.Word.check`. The number of comparisons is linear in the number of columns plus the ambient dimension. The residual generator uses these checks by default for batches with first numerical width $k\ge6$. The separate graph identifiers 9 through 12 correspond to widths 4 through 7.
* `TR31.Word.six` validates the tagged slots, zero coordinates and row constraints at width six. For mixed cubic cells, `TR31.CubeAnchor.of_raw` additionally checks the frame kinds, carrier coordinates, keys and ordinal offsets. `TR31.CubeAnchor.Cell.Valid` asks for the prescribed order in the mixed test and supplies no assumptions of genericity or maximal rank.
* The 13 small ordinary tests use the separate middle-coefficient proof in `TR31.Small.pack_sound`.

## Regeneration

The repository pins Lean and its dependencies with the toolchain and manifest. Use Python 3.9 or newer. The following commands illustrate regeneration to scratch directories. The committed source files are checked by the regular project build.

```sh
python3 code/words.py --six --out build/word-six
python3 code/words.py --anchor --out build/word-anchor
lake build TR31.WordEncoding TR31.WordIntervals TR31.WordSix TR31.CubeCell
lake env lean code/WordAudit.lean
lake env lean build/word-six/SixC4_1.lean
```

A residual test is written as thirteen integers `k r h z f u a b c d e v w`. The positive block widths form a prefix of `k r h` and `z` is the number of unmarked coordinates. The table gives frame counts by tag and kind.

| Tag | Full | Partial | Carrier on first block | Carrier on second block |
| --- | ---: | ---: | ---: | ---: |
| Free | f | 0 | u | 0 |
| First | a | b | 0 | c |
| Second | d | 0 | e | 0 |
| Third | v | 0 | w | 0 |

For example, regenerate and check a single cell as follows.

```sh
mkdir -p build
c++ -O3 -std=c++17 code/cubic_cells.cpp -o build/cubic-cells
echo '9 9 2 0 0 0 4 0 0 0 0 9 0' > build/one-job.txt
build/cubic-cells build/example-cc < build/one-job.txt
python3 code/cubic_words.py --input build/example-cc --out build/example-lean
lake env lean build/example-lean/CubeCells0000.lean
```

For all graphs, the command below regenerates source files in their project locations. The job lists are in `certificates/graphs`. For graph identifiers 9 through 12, the script reuses the cells already generated at the same numerical width in graphs 4 through 7. Supply `--discover` additionally to reconstruct the integer frames and selected row and column lists.

```sh
python3 code/cell_batches.py 4 5 6 7 8 9 10 11 12 --emit
```

The `--jobs` option of the Python generator accepts the same row format and selects an explicit subset of the certificates. Jobs are sorted lexicographically by numeric tuple. The `--batch-size` option controls the number of tests grouped into each Lean file. The default is 13. Only the final theorem for each cell is public. Each theorem is named `TR31.CubeAnchor.Cell.C_` followed by the parameters separated by underscores, then `.valid`. Input headers use the marker `-5`, degree three and a zero fourth width. Group fields and row indexing agree with the ordinary cofactor replay convention. The generated Lean witness can permute columns when sorting by replacement coordinate. Its determinant may therefore have a different sign from the recorded residue. The proof needs only nonvanishing.

`code/WordAudit.lean` checks the transitive axioms of every declaration in the seven modules for word arithmetic, interval tests, byte expansion and cell conversion. Its output is in `logs/word-axioms.log`. This includes the data-only elaborator helpers. They are checked even though their execution is outside the trusted mathematical argument.

## Development observations, 2026-12-29

In the original sparse-check benchmark, the generated order-324 six-step file checked in about 28 seconds wall clock including imports on the development host. For the largest mixed anchor test, one monolithic reduction caused high memory pressure. The anchor generator splits tests larger than 400 rows into proof obligations of at most 48 rows. The residual generator splits tests larger than 220 rows into obligations of at most 56 rows and passes their conjunction through `TR31.Small.split_test`. Wall times depend on simultaneous compiler activity. All generated witnesses can be rechecked without any solver or randomized discovery step.
