# Independent audit of the exterior-power recursion

The scripts [orbit_audit.py](../code/orbit_audit.py) and [orbit_verify.cpp](../code/orbit_verify.cpp) validate the finite part of the orbit argument. They do not import any discovery module. This is an exact computer-assisted proof component. Neither the tree audit nor these determinants have been checked by the Lean kernel.

## Reproduce

Use Python 3.10 or later with assertions enabled, a C++17 compiler and the repository's `certificates/orbits` directory. Run these commands at the project root.

```sh
mkdir -p build
c++ -O3 -std=c++17 code/orbit_verify.cpp -o build/orbit-check-int
python3 code/test_orbit_verify.py build/orbit-check-int
python3 code/test_orbit_audit.py
python3 code/orbit_audit.py --verify build/orbit-check-int > build/orbit-integer.log
```

Python checks all roots and sends reconstructed cases directly to the C++ process. A successful full run must exit with status zero and report that every numerical leaf was replayed. Compare [the structural transcript](../logs/orbit-audit.log) and [the integer replay transcript](../logs/orbit-integer.log). [The C++ checker notes](orbit-verification.md) describe the stream format, exact arithmetic and tests. The option `--routes-only` omits the numerical certificates. The option `--jobs` outputs the raw stream and also omits the determinant verification. Either `--partial` or `--max-n` restricts the root check, so neither suffices for a full audit.

The full inventory contains 2,830 critical-rank roots. Their trees use 8,332 internal splits, 12,513 stationarity checks and 1,479 occurrences of numerical leaves with 1,045 distinct keys. Counts of internal and terminal nodes satisfy 12,513 + 1,479 = 2·2,830 + 8,332, since each root has two initial children.

## Mathematical audit

Work over the complex numbers. Capital N and lowercase n are dimensions of vector spaces. All ranks are affine. For a parent of degree a in dimension n let b=n−a. A node asks for independence of a list of spaces translated separately by general elements of GL(n). The list has four standard counts followed by special coordinate spaces with positive multiplicities. Each copy in a multiplicity has a separate group parameter.

| Count | Space in degree a | Dimension |
|---|---|---:|
| T | Affine tangent at an a-plane | ab+1 |
| S | Products containing the volume of a fixed (a−1)-plane | b+1 |
| B | Exterior degree a in a fixed (a+1)-plane | a+1 |
| P | Single decomposable line | 1 |

A special coordinate space is the span of a strictly increasing tuple of distinct masks of weight a. Its dimension is the tuple length. A list's weight is the sum of its dimensions with multiplicities. A root begins with the ordinary tangent list, possibly above ambient capacity. Every subsequent node is required to have nonnegative counts and weight at most its capacity.

### Root coverage

The checker enumerates p≥6, N≥2p up to the first dimension satisfying

    p binomial(N,p) ≥ 41 N (p(N−p)+1)^3.

The monotonicity proof in [large.tex](../large.tex) makes each tail automatic, and p=17 is the first degree where the entire admissible interval satisfies the inequality. Remove the direct finite supplement at p=6 through N=18 and p=7,8 through N=17. Each remaining pair needs its ordinary floor and ceiling critical ranks with duplicate endpoints removed. The checker requires the exact set of filenames, independently of the discovery procedure. This gives coverage conditional on the separate large-format theorem and supplement.

### Root splitting and transfers

Each root JSON file specifies an integer delta and two subtrees. Let d=p(N−p)+1, rho=binomial(N,p)−sd, M₁=binomial(N−1,p). The checker requires delta between zero and rho, in either order. Divide s(d−p)−M₁+delta by d−N with remainder h. The quotient counts planes containing the new coordinate. Each such plane changes the first weight by −(d−N) relative to one avoiding it. For h=4r+z use r two-plane transfers and z three-plane transfers among the remaining planes. Their contribution changes that first weight by −h. The checker verifies both child weights directly as M₁−delta and binomial(N−1,p−1)−(rho−delta). The second child is dualized, so its degree in dimension N−1 is N−p.

For the two-plane transfer choose a coordinate common part C of dimension p−2 and disjoint coordinate pairs X,Y. The two tangent balls in the hyperplane overlap on exactly the four coordinates C∪{x,y} for x in X and y in Y. The transverse cofactor spaces have 2p independent coordinates. Replace one common basis vector c in the second frame by c+t e, where e is the new coordinate. For each duplicated column subtract the matching column of the other tangent, adjusting the sign, and divide by t. The limit gives the transverse coordinate with c removed and x,y retained. These four new coordinates are distinct from all original cofactors. This proves the transfer counts and the explicit coordinate shapes in `double_transfer`.

For the three-plane transfer use [the one-column transfer proof](../large.tex) in a fixed eight-dimensional summand F. The checker recomputes the required pivot sets using only integer exterior expansion and fraction-free row elimination. It expands the coordinate four-planes and diagonal by enumerating choices from their vector supports with inversion signs. The five matrices have ranks 50, 12, 12, 3 and 4 for the tangents, deleted-factor products, products with one extra vector, radial lines, and radial lines together with the opposite-scaling derivative. The derivative also lies in the span of the first two tangents, checked by two rank-34 computations. This tests the relation used to extract the extra transverse column.

To justify replacing these lists by coordinate masks, act on the eight basis vectors by scales t raised to 1, 2, 4, …, 128. The weights on the exterior rows are distinct integers equal to their masks. Select the earliest independent rows in increasing order. Change the spanning columns so their restriction to these rows is the identity matrix. Every nonpivot row is a combination of earlier pivot rows, hence each column has no nonzero coordinate before its own pivot. Divide each scaled column by the power corresponding to its pivot. The limiting span is exactly the indicated coordinate space. The direct summands indexed by the retained common coordinates and extra coordinates outside F are disjoint. The same diagonal action realizes all their limits simultaneously. Apply exterior duality to the transverse child after taking these limits. It complements the masks and introduces only harmless column signs.

If the target is filling, the initial children may exceed their capacity. The function `trim` removes the precise excess of individual basis vectors, using a coordinate tangent basis when necessary. The truncated spaces are literal subspaces, hence independence of the retained vectors suffices. The checker verifies that the two resulting weights sum to the desired endpoint rank.

### Recursive splitting

An internal node consists of an axis list, five integers (i,j,l,x,y) and the two child instructions. Split off one coordinate e, leaving the hyperplane H. The first child has degree a in H and the second has degree a−1 there. The checker verifies all ranges, including 2x≤j and 2y≤B−l. It uses these rules.

- For i tangents containing e obtain S on the left and T on the right. For the T−i avoiding e obtain T on the left and B on the right.
- For S−j stars avoiding e obtain S on the left and a vector on the right. The j containing e give stars on the right. Among them use x disjoint pairs with common (a−3)-plane and one differing vector in each defining plane apart from e. Their right star spaces meet in one coordinate. Perturb e in one plane and divide the difference of the two coincident columns by the parameter. This recovers an arbitrary decomposable vector on the left. The right group is the coordinate union of two stars, of dimension 2b+1.
- For l dual stars from (a+1)-planes containing e obtain a vector on the left and B on the right. Those avoiding e give B on the left. Pair y disjoint pairs among the latter by the exterior dual of the preceding construction. This gives left groups of dimension 2a+1 and y vectors on the right. Duality reverses the two children.
- Each inherited special shape uses its own prescribed axis. Send this axis to e by a coordinate permutation. The masks missing it belong to the left and the masks containing it to the right. Deleting the axis preserves strict order within each part. The checker recognizes an exact star by a common (a−1)-subset and the required number of distinct coordinates, and a dual star by union of size a+1 and the required count. Repeated shapes are grouped only for counting.
- Reserve the existing P vectors until after verifying both children. A general decomposable vector increases rank by one whenever the current span is proper, since coordinate products span. The checker verifies equality of total weight after reserving those vectors and checks capacity in each child separately.

All independence assertions concern nonempty open rank conditions. Independent changes of coordinates in H are available for each individual parent summand or deliberately formed pair. Each group contributes at most one group to each child. Thus each child's group parameters can be arbitrary independently within that child. The two children can share parameters. The inverse images of their open rank loci are nonempty open subsets of the same irreducible product of general linear groups, so both conditions hold together. When taking a limit, a nonzero minor of the limiting rescaled columns remains nonzero at some nonzero parameter value. The original span contains those rescaled combinations. This explains the transfer of the rank bound back through each node and through successive limits.

### Leaves

At a `bc` leaf the checker orders all groups except P by decreasing dimension. For a group of dimension m, let D be the maximum dimension of an earlier group. With an independent prefix of weight w, the condition w+(m−1)D < binomial(n,a) implies independence after adding this group by the stationarity lemma. The first group is independent by construction. For repeated equal dimensions only the last copy needs the inequality, since the earlier prefix weights and maxima are no greater. The P vectors are then restored.

The labels `num`, `direct` and the historical search label `fail` all require actual numerical certificates. None is accepted by its label alone. Remove the P vectors and use one block per translated shape. A dual leaf with a>b is converted to degree b by complementing masks. The exterior pairing sends the action on complementary vectors to inverse transpose up to a determinant scalar, so this conversion preserves attainability. Sort masks within each block and then sort the list of blocks. Their positions and multiplicities are retained. Reusing a verified key for several occurrences is legitimate since each occurrence asserts existence for general choices of its own parameters.

Each line of `minors.txt` in sorted key order stores an unsigned 64-bit seed, a residue and an ordered list of distinct row indices. Starting at the seed, advance x to (6364136223846793005 x + 1442695040888963407) modulo 2⁶⁴ before each entry. Use floor(x/2³²) modulo 251. Read one n by n row-major matrix per block without restarting the generator. The ordered selected columns are the entire concatenation because the target is independence. The verifier checks every matrix for invertibility, reconstructs every required minor and checks the signed determinant. A nonzero residue lifts to a nonzero integer and complex determinant. No probabilistic guarantee is used.
