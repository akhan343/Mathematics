# Last cuts and cubic alternatives

## 2026-12-29

The mathematical arguments are in `tiling.tex`. Version and indexing conventions follow [the replay notes](verification.md).

### Lean

* `TR31.Split.HasTiles.unit_witness` in `TopMatrix.lean` supplies admissible rows and columns and an integral determinant which is a unit, for any tiling and enough frames per tag. It makes no assertion about untagged secant ranks on its own.
* `TR31.Split.Canonical.top_test` in `Top.lean` proves the shared top test at width $p^{p-1}p!$ for every $p\ge 4$ and all nonnegative extra dimensions. `TR31.Split.Canonical.reduction_of_strip` assumes both orders for every level strictly below $p$ in one strip. The resulting conclusion is the geometric secant dimension in every dimension at least the strip start and for every rank. This remains a sufficient condition until the required strip hypotheses are supplied.
* `TR31.Quartic.four` in `TopQuartic.lean` applies the binary coloring to width 8 in degree 4 and supplies the order 4096 witness.
* The binary coloring uses the first three coordinates only. In degree 3 it leaves two of the eight triples for the fourth direction, so the same construction does not directly work there. Forcing a balanced coloring of a three-dimensional product by complete axis lines also fails. Lines parallel to axes 1 and 2 cannot occur in the same slice perpendicular to axis 3. If a line in direction 3 occurs, the uncovered set in every such slice must be identical, while a nonempty proper union of rows cannot equal a union of columns.

### Reproduction of the optional cubic cases

These are separate conventional reductions. They do not change the hypotheses of the Lean theorem. All generated certificates go under `build/`.

```sh
mkdir -p build
c++ -O3 -std=c++17 code/verify.cpp -o build/replay
c++ -O3 -std=c++17 code/tiling_extract.cpp -o build/tiling-extract
python3 code/tiling_cells.py build/tiling-cells
build/replay build/tiling-cells/*.txt
python3 code/tiling_one.py >build/tiling-counts.log
python3 code/tiling_one.py --extract build/tiling-extract
python3 code/tiling_one.py --verify build/replay
```

The last two commands can be combined by passing both flags to a single invocation. On macOS optional acceleration uses `-DTR31_ACCELERATE -framework Accelerate` for replay and `-DUSE_ACCELERATE -framework Accelerate` for extraction, with the arithmetic bounds described in the replay notes. The recorded run used these accelerated variants and a single process at a time. Both phases are deterministic. A new run of the verification command requires no extraction executable. Its Python layer checks allocation, admissibility of the generated restricted frames, and which columns are allowed in addition to the checks in `verify.cpp`.

Each one-cut trace begins with $m=3,\ldots,29$, $F=3m+40$, $G=0$ and $T=\lfloor(9m^2-3m+10)/162\rfloor+e$. The script enumerates widths and diagonal counts with signed row surpluses in the interval between zero and the parent surplus. It gives each side as many of its requested pairs as possible from the inherited pairs, in left-to-right order. The remaining pairs are supplied by frames with the first two vectors supported on that side together with the uncut coordinates. It minimizes the maximum row count among the permitted choices and breaks ties by preferring fewer splits and fewer first-level pairs. The script checks that all three target orders add to the parent target before testing any minors. The 54 initial one-cut orders reduce to 240 orders at most 6226. The two- and three-cut proofs use ten orders at most 1053. The generated frame assignments certify nonvanishing of individual factors. A single common integer witness exists by multiplication of nonzero polynomials. Local residues cannot be multiplied as though the assignments agreed.

### Failed variants and design choices

* Requiring every one-cut free frame to be either entirely on one side or entirely unrestricted failed the signed count equations in several formats, including $m=16,e=1$ with one excess column. Allowing the two-vector trace is what makes the count search feasible.
* Splitting into three slices directly and testing each pair before rows with three distinct slices gave no feasible allocation in several near-square cases in a restricted search. The binary construction allows an unrestricted frame to contribute to more than one of those pairs in a single crossing test.
* With narrow slices in the smallest formats, the count equalities alone were insufficient. For example the trial split $6+21$ at $m=3,e=0$ produced a rank shortfall of two in one local test. The final search uses widths at least eight for $m<10$ and avoids a second split in this range. These failed specializations do not establish a defect.
* For the two-cut problem, nine free frames per pair of slices account for the whole free count. Using only whole tagged frames on individual slices and their unordered pairs leaves incompatible divisibilities. A cyclic choice of three frames with two vectors on one slice, plus a transversal frame, separates the missing single two-vector products from the pair contributions.
