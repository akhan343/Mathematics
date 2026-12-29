# Five-coordinate mixed interpolation in degree five

Research date 2026-12-29. See [the square trace](../quintic.tex) and [the signed schedule](../quintic_signed.tex) for the mathematical reductions. These calculations are external to Lean.

## Reproduction

Use Python 3.9 or later with assertions enabled and a C++17 compiler. The two Python entry points check the square trace and the signed residual systems separately. The latter needs the former. For the ordinary cases in dimensions 10 through 14, use the direct endpoint records in the finite supplement.

From the repository root, to reconstruct all integer counts and audit the metadata and certificate headers against the historical transcripts, run

```sh
python3 code/quintic.py --log logs/verify-quintic.log
python3 code/quintic_schedule.py --log logs/verify-quintic-signed.log
python3 code/integer_quintic.py
```

[integer_quintic.py](../code/integer_quintic.py) gives a second reconstruction without importing either schedule. It enumerates candidate residues directly and compares sets of tests with both transcripts regardless of ordering. The options `--trace FILE` and `--signed FILE` select other transcripts. This mode assumes transcript authenticity. For fresh replay including determinants use

```sh
mkdir -p build
c++ -O3 -std=c++17 code/verify.cpp -o build/check
python3 code/test_verify.py build/check
python3 code/quintic.py --verify build/check > build/quintic-trace-replay.log
python3 code/quintic_schedule.py --verify build/check > build/quintic-signed-replay.log
```

For the optional macOS path add `-DTR31_ACCELERATE -framework Accelerate` when compiling the verifier. The arithmetic bounds in [verification.md](verification.md) are unchanged. There are at most 256 products per reduction in the panel and in the dense products. An accumulated value is bounded above by 250+256·250² = 16,000,250, below 2²⁴. This requires ordinary single-precision dot products with no reduced-precision intermediates. The default executable uses unsigned integer operations. C++ reconstructs each signed four-by-four cofactor by modular elimination, using neither the search's direct determinant formula nor a proposed pivot order. Verification uses no random choices.

To list the required records without replaying determinants use

```sh
python3 code/quintic.py --jobs
python3 code/quintic_schedule.py --jobs
```

Each line lists the path, order and triples of frame counts by tag. Record format `-6 5 n t h1 h2 h3 h4 h5 m det` specifies the marker, degree, dimension, number of frames, five widths, order and residue. Unused widths are zero. The first four nonempty widths are five and the fifth, if present, is 2, 3 or 5 here. The first t records after the header contain a tag, kind and row-major frame entries. Ordered row and column lists follow as in [verification.md](verification.md). The checker validates the support conditions and every variation.

* Kind 0 allows all slots.
* Kind 1 allows slot 4 alone, using zero-based indexing.
* Kind 2 requires zero in slots 0 through 3 on block A, a nonzero projection of slot 4 on A and a tag other than A. Only a free carrier can vary slot 4, and only into A.
* Positive tag t means zero entries on block t and all replacement coordinates in block t.

Discovery is optional. To repeat it, work in a separate copy because it writes the certificate files. Run

```sh
mkdir -p build
c++ -O3 -std=c++17 code/quintic.cpp -o build/quintic-search
python3 code/quintic.py --discover build/quintic-search
python3 code/quintic_schedule.py --discover build/quintic-search
```

On macOS the optional discovery flags are `-DUSE_ACCELERATE -framework Accelerate`. The search starts at seed 42 and retries at successive integer seeds on a failed rank test. It computes each four-by-four cofactor by expanding along a pair of rows. Each two-by-two minor has absolute value at most 62,500. The six products in the expansion fit in signed 64-bit arithmetic. The elimination routine in [discover.cpp](../code/discover.cpp) uses at most 128 products of residues between reductions, so the absolute bound there is 8,000,250. These discovery details are unnecessary for replay.

## Chronology and design choices

1. At width five the fourth difference of a degree-four full count must be 25. Put n=10+r+5t and write w=5a+c, so 4a=(n−4)w−M. Matching the leading terms of w with 5P prescribes its last two Newton coefficients, 405+25r and 125. Trying the remaining integer coefficients subject to the divisibility by four gives third difference 30 for c and third difference 1 for X. The first and second coefficients were chosen to keep short initial systems nonnegative. The paper's table needs no optimization claim. Six exact substitutions per residue prove the polynomial identity.
2. The first square trace was attainable at all 26 initial inputs using seed 42. The largest order was 9,626 at h=1, n=19. For partial frames the discovery chart allows the first four vectors to vary on the fifth pivot row. They are the only vectors entering a partial column.
3. For one-block residuals, independently rounding the closest full count created negative free counts or negative first tags at the fourth level. Varying the carrier count by multiples of five lets the full count move while keeping its residue modulo five. The score controls both the full count discrepancy and its weighted sum with the carrier discrepancy.
4. With third differences 1 and 30, the second difference of X changes by just one per step. A correction at the third level of 12 in all residues gave two negative first-tag slopes on the tested strip, at n=31,399 and 73,449. Taking 11 in residue four and clipping the second-level count by its future feasible interval repaired these. A short initial correction at n=42 to the one-block system and at 37,42 to the two-block system handles the remaining negative first tags. These corrections are auxiliary choices, unrelated to secant defects.
5. Direct initial three-block tests at dimensions 25 through 29 would have reached order 24,125. Instead we give independent small square C and D systems at 15 through 19. They permit the first four-block tests at dimensions 20 through 24. The resulting signed inventory has maximum order 9,626. After deduplication there are 44 initial tests before the terminal seeds and steps.
6. The terminal free carrier count is divisible by five throughout. This permits squares with final width two or three. Width one loses one normal direction for a full frame tagged on an old block. Indeed the unchanged four vectors must still meet the one-dimensional new block, so the normal derivative whose omitted vector is the only vector crossing it vanishes after restriction. We therefore distribute a width-five step as 3+2. Other widths use twos with one leading three for odd totals.
7. The finite program checks every one of the five systems at n=25 through 80,099, a total of 400,375 systems. In the periodic tail starting at 1,975, each of the 78,125 progressions per type has its complete increment checked. The infinite extension uses the polynomial and congruence argument in the paper. The extra 1,950 inputs per type are handled without a periodicity assumption.

## Logical checks on the signed schedule

[quintic_schedule.py](../code/quintic_schedule.py) imports the trace polynomials from [quintic.py](../code/quintic.py). X and P in the signed implementation are multiplied by 15,625. B uses type −1, 0 or 1. C adds auxiliary type 2. D and E also have type 3. M, d and g refer throughout to the current vector dimension. The residual function subtracts every old count and appends precisely the first two counts of the trace.

- The check computes all endpoint inequalities, square and signed slacks and finite order identities. The four-block free pair is unchanged after the period. Every old tag increment is checked including the signed first-tag correction. The nonperiodic choices at 37 and 42 occur only in the initial region.
- Strengthening adds old tags for independence and deletes them for filling. It verifies the sign of each change, nonnegativity and the slack inequality. Each deleted full tag costs at most 25 columns. Each deleted tagged carrier costs at most 20.
- For a seed in dimension 20 the target weight W is (5000−76q−65u−G*)/5. The chosen total number F of old full tags is near W/13 and congruent to W modulo four. The old carrier total is (W−5F)/4. There are no A tags in these seeds. Full and carrier totals are divided nearly equally among the other three tags. The resulting nominal slack is checked exactly.
- For a step of width w the required weight is wK, where K=125−q−4u/5. The number of full tags must be congruent to wK modulo four. The proposal chooses a proportional number of full tags, restricted to allow the remaining totals. It then distributes full and carrier tags separately. The checks require nonnegative entries, exact weight, exact coordinatewise sums and exact total width. Only those checks and the independently replayed minor orders are used in the proof.
- The full signed inventory consists of 325 dimension-20 seeds, 5,704 width-two steps and 982 width-three steps in addition to the 44 initial tests. The 26 trace records have prefix `tr-`. Signed records have prefix `q-`. The verifier checks the file contents before printing the metadata used by the Python comparisons.

## Recorded checks

The [signed discovery transcript](../logs/quintic-signed-discovery.log) contains 7,079 attempts. All 7,055 tests were attempted at seed 42. Exactly 24 required a retry at seed 43. The last entry for each test agrees with the independently computed residue. The discovery filenames omit the directory prefix.

The bounded BLAS replay succeeded on all [26 square tests](../logs/verify-quintic.log) and [7,055 signed tests](../logs/verify-quintic-signed.log). The C++ times sum to 27.04 and 1,014.90 seconds respectively. Each successful record gives a lower bound over the complex numbers via reduction of an integer determinant. The scheduling argument and the determinant computations in this section have not been formalized in Lean. The second arithmetic checker produces [a short transcript](../logs/quintic-arithmetic.log).

[The optional terminal splitting experiment](packet-slices.md) explores a smaller sufficient family. The recorded proof uses the full terminal inventory.
