# Independent minor replay

The checker uses the submitted frames and the two index lists. The [mixed quartic notes](general-investigation.md) and [quintic notes](quintic.md) cover the additional inventories with frame kinds. It makes no calls to the discovery code. A successful replay proves a lower bound by exhibiting a nonzero determinant. The exceptional upper bounds require separate arguments.

## Reproduce from the project root

A C++17 compiler and Python 3.9 or later suffice. The default build uses unsigned integer arithmetic for the dense matrix. No numerical or algebra packages are needed.

```sh
mkdir -p build
c++ -O3 -std=c++17 code/verify.cpp -o build/verify-int
python3 code/test_verify.py build/verify-int
python3 code/inventory.py --verify build/verify-int > build/cubic-replay.log
python3 code/inventory.py --quartic --verify build/verify-int > build/quartic-replay.log
```

For a single file use, for example, `build/verify-int certificates/q4.txt`. To recheck the coverage of a historical transcript, run the following commands. They check the required records against input headers and the mathematical counts. They skip matrix computation and assume the transcript is authentic.

```sh
python3 code/inventory.py --log logs/verify.log
python3 code/inventory.py --quartic --log logs/verify-quartic.log
```

The ordinary inventory requires 54 A records, 54 B, six C and one D from `TR31.Cubic.Bases`, plus 14 small examples. The quartic inventory requires 16 A, 16 B, 16 C, eight D and one E from `TR31.Quartic.Bases`. The two labels agree at the perfect ordinary quartic formats N=9 and N=12. The inventories accept unrelated extra records. Each required filename must occur exactly once.

## Input and indexing

The ASCII header consists of `p n t h1 h2 h3 m det` or `-4 p n t h1 h2 h3 h4 m det`. The latter includes an additional block. The nonempty blocks are consecutive initial intervals of the coordinates starting from zero, and unused coordinates follow the last block. The order of the selected square minor is m. The determinant residue must lie between 1 and 250 inclusive.

Each of the next t records consists of a tag and np entries of an n by p frame, in row-major order. Entries lie between 0 and 250. For ordinary records the checker requires full column rank modulo 251. Tag zero means unrestricted. For every positive tag, all entries on that coordinate block must vanish. The last two lists each have length m.

Mixed records use `-5 p n t h1 h2 h3 h4 m det` in degrees three and four, and `-6 p n t h1 h2 h3 h4 h5 m det` in degree five. Each frame has an additional kind immediately after its tag.

* Kind 0 allows all replacement slots in the tag's permitted directions. Kind 1 allows only the last slot in those directions.
* A carrier has kind 2 for the first block or, in degree three only, kind 3 for the second block. The carrier block must be nonempty and distinct from the tag. The first p−1 vectors vanish on this block, and the last vector projects nontrivially to it. For a free carrier, the first p−1 slots may vary in all directions and the last only into the carrier block. For a tagged carrier, only the first p−1 slots may vary and their directions are confined to the tag.
* All mixed frames must have full column rank modulo 251 with one exception. In a tagged cubic carrier with fewer than two coordinates outside the tag and the carrier block together, the first two vectors are necessarily dependent. The checker allows such a specialization and still checks every requested entry and the entire determinant. The polynomial columns are defined on the whole parameter space even when the displayed frame drops rank. For example, with two blocks of width two in dimension five the frame (e₄,e₄,e₀) has rank two and vanishes on the second block. Replacing its first column by e₂ gives a nonzero exterior product. Such a tagged auxiliary system has its own support conditions. A witness there does not assert that the singular frame represents a point of a Grassmannian.

Both ordinary and mixed records use the following indexing.

* The row indices start at zero among the lexicographically ordered increasing p-tuples of coordinates meeting every nonempty block. The program counts allowable suffixes of each prefix according to the mask of blocks still to be hit. At each coordinate it counts the completions that include the coordinate, which precede those that skip it.
* A column index is `(frame*p+slot)*n+e` with all three indices starting at zero. It denotes replacement of the given slot by the e-th basis vector. For a tagged frame, e must belong to that block. A global frame index corresponds to its tag and its ordinal among frames of that tag in the Lean notation. Repeated row or column indices fail the check.

For a selected tuple I, an entry is zero unless e lies in I. If e is the r-th element of I and the replacement slot is j, expansion along that column gives the signed minor with row r and column j deleted. The sign is (−1) raised to r+j. Specialized two-by-two and three-by-three formulas and modular elimination for larger sizes implement this rule. The independent small-case test uses literal column replacement followed by fraction-free integer elimination for both levels of determinant, following the [Bareiss algorithm](https://doi.org/10.1090/S0025-5718-1968-0226829-0).

The implementation supports 3≤p≤64, 2p≤n≤4096, and tpn fitting a signed int. Mixed cubic auxiliary tests also allow n=5. The dynamic program checks for overflow of its unsigned 64-bit counts. These are implementation bounds.

## Exact arithmetic

All arithmetic in the dense elimination is modulo 251. The code builds and checks a complete inverse table. A panel has at most 256 columns. Swap a nonzero pivot to the top of each trailing column, tracking the determinant sign. Store additive elimination multipliers below the diagonal of the panel. The trailing columns undergo the same swaps. For the pivot rows let R denote their trailing entries after swaps, and L the strictly lower triangular array of additive multipliers, also permuted by the later swaps. The eliminated trailing entries of these rows satisfy U = R + LU. Form (I−L)⁻¹ by forward substitution, then compute U and add the product of the remaining multipliers and U to the remaining trailing block. These are row additions, so the product of signed pivots gives the determinant.

Within a panel a value receives at most 256 products of nonnegative residues before reduction. The largest possible sum is 250 + 256·250² = 16,000,250. This fits both unsigned 32-bit integers and the exact integer range of binary32. An optional macOS build uses ordinary single-precision BLAS matrix products with that bound. This relies on the BLAS implementation computing ordinary dot products with at least binary32 precision, in any summation order. There are no floating-point tolerances. The portable build removes the BLAS dependency.

```sh
clang++ -O3 -std=c++17 -DTR31_ACCELERATE -framework Accelerate code/verify.cpp -o build/verify-accelerate
python3 code/test_verify.py build/verify-accelerate
```

For fixed p, matrix generation takes O(m² + mn + tnp²) operations with a constant depending on p. Elimination takes O(m³) field operations and O(m²) dense storage. Including the finite supplement, the largest matrix has order 24,310 and occupies 2,363,904,400 bytes before scratch storage. The matrix has integer entries before reduction. Since determinants commute with reduction, a verified nonzero residue implies a nonzero integer determinant and hence a nonzero determinant over the complex numbers.

## Run record, 2026-12-29

The recorded host was macOS arm64 with Apple clang 21.0.0 and Python 3.15.2. Timings below sum the per-file elapsed times in the logs. Some runs overlapped, so use these as rough reproduction estimates.

| Transcript | Arithmetic | Records | Seconds |
|---|---|---:|---:|
| `logs/verify.log` | bounded BLAS | 129 | 632.67 |
| `logs/verify-quartic.log` | bounded BLAS | 57 | 15.26 |
| `logs/verify-quartic-integer.log` | portable integer | 57 | 139.25 |
| `logs/verify-sample-integer.log` | portable integer | 71 | 97.60 |
| `logs/verify-mixed.log` | bounded BLAS | 3262 | 409.90 |
| `logs/verify-anchor-integer.log` | portable integer | 9 | 0.07 |
| `logs/verify-quintic.log` | bounded BLAS | 26 | 27.04 |
| `logs/verify-quintic-signed.log` | bounded BLAS | 7055 | 1014.90 |
| `logs/finite-verify.log` | bounded BLAS | 62 | 380.71 |

The 71-file sample used all 68 ordinary files in the cubic inventory, plus r3 and the two r1-30 records. The two arithmetic paths agreed on every repeated result. The four-block extension was added during the cubic replay. The original three-block format and elimination were unchanged. The test transcript `logs/test-verify.log` includes four exceptional lower bounds computed by integer elimination, checks across panel boundaries, tagged frames, three quartic mixed-kind checks, two cubic rank-drop checks, a five-block test and rejection of 35 malformed or false inputs across all formats. These computations were performed externally to the Lean kernel.

### Optional Arm integer arithmetic

In the extended integer replay we also used the [8 by 8 integer implementation](../code/product_arm.h) on arm64. The [transition record](../logs/replay-backends.log) identifies the point in the long replay where new invocations started using it. Previously launched processes finished using the original binary. Both paths compute the same matrix entries in the same field. They share the panel logic and the certificate parser.

The right update is called only if at least one column follows the panel. In that case the panel has exactly 256 columns. Each factor lies in 0 through 250. Packing into bytes is exact. For four consecutive inner indices and each output row, a lane dot product forms four sums of four products. Sixty-four such instructions for a fixed accumulator lane cover the 256 indices once each. Each unsigned 32-bit lane including its initial value stays at most 16,000,250. Incomplete tiles have zero padding and only valid columns are stored. The final scalar residue reduction is shared. [Comparison tests](../logs/products.log) include nontrivial strides, each edge width, cases on both sides of the panel boundary and the maximum possible entry.

```sh
c++ -O3 -std=c++17 -DTR31_ARM_DOT code/test_product.cpp -o build/products
build/products
TR31_ARM_DOT=1 ./check.sh integer
python3 code/compare_replays.py --directory build/recheck
```

On other platforms omit the compiler flag and the environment assignment. The [log comparison](../code/compare_replays.py) checks the filename, specialization metadata, order, determinant and integer-record header for every replay, ignoring elapsed times. It does not itself reevaluate matrices.

### Completed integer replay

The [comparison transcript](../logs/replay-comparison.log) records 13,493 distinct dense certificates. Each file had its determinant evaluated in an integer run. The comparison includes nine anchors for which the reference and integer transcript are the same. It is a consistency check on those nine. Times are sums of the per-matrix elapsed seconds reported by the C++ executable. Several runs overlapped one another and the Lean build, with substantial memory pressure. These numbers do not estimate isolated performance.

| Integer run | Matrices | Largest order | Seconds |
|---|---:|---:|---:|
| [Six-step](../logs/verify-six-integer.log) | 36 | 360 | 0.08 |
| [Cubic anchors](../logs/verify-anchor-integer.log) | 9 | 729 | 0.07 |
| [Cubic cells](../logs/verify-cells-integer.log) | 2,857 | 644 | 6.45 |
| [Cubic supplement](../logs/verify-cubic-integer.log) | 129 | 24,066 | 2,977.44 |
| [Quartic supplement](../logs/verify-quartic-integer.log) | 57 | 8,960 | 139.25 |
| [Ordinary supplement](../logs/finite-integer.log) | 62 | 24,310 | 6,944.10 |
| [Mixed quartics](../logs/verify-mixed-integer.log) | 3,262 | 15,120 | 8,573.06 |
| [Quintic trace](../logs/verify-quintic-integer.log) | 26 | 9,626 | 249.17 |
| [Signed quintics](../logs/verify-quintic-signed-integer.log) | 7,055 | 9,626 | 6,145.97 |

The [quartic count check](../logs/mixed-replay-audit.log) and [quintic count check](../logs/quintic-replay-audit.log) link the additional mixed schedules to these replayed inputs. The 13,493 entries exclude the [separate orbit replay](../logs/orbit-integer.log) and the binary calculations. The number of distinct files is not a count of distinct Grassmannian formats. Many tests use auxiliary spaces with prescribed blocks.
