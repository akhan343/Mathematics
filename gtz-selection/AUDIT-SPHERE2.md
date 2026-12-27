# Independent replay of the spherical certificates

The spherical theorem concerns real unit directions in dimension three with nonnegative isotropic masses. For equal row lengths this gives the rank-three and corank-three instances of RA-18. No part of this audit removes the restriction to unit directions with isotropic masses. The classification in `dualstress-sphere.tex` uses the same finite certificate.

This is an AI-assisted independent implementation and mathematical review. It shares the geometric reduction, binary proposal format and proposed certificate bytes with the primary checker. I read the paper and checker to learn that specification. The secondary C++ source depends only on standard headers and a compiler supporting signed `__int128`. It recomputes every exclusion, including coverage of continuous families of directions. No search, LP output, original checker function or pass/fail table enters an exclusion. The independent Python driver checks hashes and per-root structural counts as extra consistency tests. This is an external computation, with no claim of kernel verification of the full proof or of independent human review.

## Reproducing the audit

Run these commands in the directory containing `gtz.tex` with Python 3.11 or later and a C++20 compiler. The sanitizer option also requires UndefinedBehaviorSanitizer support. The driver accepts either the archive or an extracted directory as its first argument. It compiles in a temporary directory. The ZIP route also requires about 600 MB of temporary space.

```sh
python3 -IB experiments/sphere/second.py RA18-Sphere.zip --sanitize --jobs 4
python3 -IB experiments/sphere/second_tests.py RA18-Sphere.zip
```

The replay environment used Python 3.15.2, Apple clang 21.0.0 (clang-2100.4.1.1), arm64 Darwin 27.2.0. Compiler options were `-O3 -std=c++20 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all` for the full sanitized replay.

| Input | Bytes | SHA-256 |
| --- | ---: | --- |
| `RA18-Sphere.zip` | 459286873 | `4a64f0ca16e7560266cebf86ffe688e18583e22fd2c280c110badd057ad24191` |
| `certificates/sphere.txt` | 429691 | `b4956f3640b12d1c4d639b92d3a14b114b7ab9c84f7104d71881c03d0d30e3ff` |

### Replay logs

The following lines are from the successful sanitized archive run on 2026-12-27 UTC. The first three display selected input trees. The fields after the three integer indices give bytes, boxes, fourth-direction patches, separators, joint cuts, remaining-direction subdivisions, redundant proposals and maximum remaining-direction depth.

```text
verified 18 9 1 55639726 41465 2775425 1777753 89546 111161984 40 14
verified 10 10 10 5162486 82761 661157 157188 0 31092618 618 18
verified 18 10 0 123236378 84233 5566431 3833844 301082 239169189 45 15
Root boxes 4760
Bytes 595698529
Boxes 741656
Fourth patches 30225883
Separators 18104169
Joint cuts 1675722
Subdivisions 1110271413
Redundant proposals 27980
Maximum remaining-direction depth 18
```

The structural counts of bytes, boxes and fourth patches agreed with the original manifest for each of the 4,760 trees. The counts of individual arguments inside the trees can differ. For example the secondary program proves more fourth patches empty before reaching a proposed separator. Both the looser and tighter passes have to justify every retained branch. The maximum depth of 18 is below the secondary checker's depth limit of 30.

The mutation tests bypass archive fingerprint checks and feed data straight to the sanitized C++ binary. Invalid proposals produced diagnostics on stderr. The following is the final summary line.

```text
Two baseline trees and an alternative accepted, 15 invalid inputs rejected
```

The tests include premature termination, trailing bytes, an invalid root, unsupported discards, bad nesting, malformed deferred data, failing score and direction tests, and three different joint-test errors. The alternate successful tree replaces all coefficients and a threshold by the largest positive signed 32-bit integer in a valid separator. Acceptance does not depend on the original answer sequence.

## Mathematical audit

### Reduction to six labels and a reference triple

For a finite unit-direction isotropic decomposition in dimension three the total mass is three by the trace. A nonzero dependence among the outer products has coefficients of sum zero. Move along it up to a first vanishing coefficient and delete the zero term. This preserves the covariance and terminates on at most six positive masses. The new coefficients can differ from the original ones. A row selection still comes from the original list.

For the strict improvement question, a non-strict selection result on five or fewer labels alone would not suffice. Instead, pad the compressed family to six with copies of existing positive-mass rows, giving the copies mass zero. Triples using the same row twice are singular. A nonsingular maximizing triple can always be represented by positive-mass rows. All subsequent mass restrictions apply to this padded decomposition. After obtaining the tetrahedral lines, pair tests apply also to every original label left out by compression.

I checked the determinant estimate from `recompress.tex` separately. For dimension k+1, the function t(z-t)^k has derivative (z-t)^(k-1)(z-(k+1)t) for k positive. It decreases up to 2z/(k+1) and is nonpositive afterwards, so the tangent at z/N is an upper bound when N is at least k+1. Here the decrease refers to the derivative. Summing over the reduced masses and using the trace gives the pivot inequality. Orthogonal projection preserves the identity covariance on the perpendicular space, and each squared volume picks up a factor equal to the squared pivot length. The recurrence yields K1 = 1, K2 = 3 and K3 = 324/25. Consequently the largest squared determinant D is at least 12/25 and D(3-d_i)^2 is at least 3 for every label.

If no triple strictly exceeds the target I/3, the least eigenvalue t of a triple Gram matrix is at most 1/3. The determinant is at most t(3-t)^2/4, increasing on [0,1/3]. Thus D is at most 16/27, giving the mass cap c = 3 - sqrt(3/D) at most 3/4. These are closed bounds. The spectral criterion only uses a determinant sign when a two-dimensional principal block of the shifted Gram matrix is positive definite. Its off-diagonal must have magnitude strictly below 2/3. This holds for at least one pair in the reference triple, by D at least 12/25 and the two-factor bound 25/81 if all three magnitudes are at least 2/3. For correlations u,v,w the determinant after the shift is 8/27 - 2(u²+v²+w²)/3 + 2uvw. The resulting closed inequality for a triple without strict improvement is F at least 4/9, equivalently the squared determinant plus uvw at most 5/9.

### Tetrahedral neighborhood

I checked both branches of `near_axis.tex`. The argument for positive delta survives replacing the failure sign by a weak inequality because the reference polynomial at (x,x,1-2x-4 delta²) is strictly below 4/9 by delta²(1-2 delta-4 delta²). Some numerical margins of the rational calculations are recorded here.

* The interval [.33308,.33384] enlarged by the two off-diagonal magnitudes, whose sum is at most .00075, lies in [.332,.335]. In the signed test, u_i²-(u_j-u_k)² lies between -.67 and .335. This gives the coefficient bound 1.68 for the substitution of 1/3 for the pair magnitude.
* In the small-S branch the weighted mean is at least (.33308-.016875)/3 > .105. Starting at .030, two applications of .332-2(.036)²/t yield the advertised successive bounds .245 and .321. The final pairwise upper bound is (.066+.038)/.33308 < 1/3. Thus the three labels are distinct and give strict improvement.
* For the large-S branch, (4/3+.013)/2 + .334² + .00303 - 4/9 < .345. The convex expression at .39 and .97 is below 4/3-.013 at both points. These bounds force s > 2.9. From 2 alpha at least .56 times the sum of the deficits, the norm error is at most 15 delta². In the complementary pair tests, 4 times 19 plus 3.5 times 15 is less than 130.
* The product bound uses 1.01 + 130/2000 + 1.68 times 2.01 < 5. Both .004 times .329 and .328 times .005 exceed 2.5/2000. In the small-coordinate alternative, the upper bound is at most 259.17 delta² - delta/3, strictly below -130 delta². At the last step, q at least .73 delta and at most .05 makes 139 delta² - .33 q + .60 q² strictly negative.

At delta zero the argument uses a different endpoint test. A maximal reference triple with no strict improvement must have all three switched inner products equal to -1/3. In the orthogonal half-sum coordinates the weak tests give u_j u_k at most u_i². The sum of pair products has weighted mean zero and is strictly negative at the three positive-mass reference rows. Any row with positive sum has three nonzero coordinates with the same sign, hence all magnitudes equal. This supplies the fourth tetrahedral line. Tests against all four lines give the stronger absolute-product inequalities, forcing every original direction to be tetrahedral or axial. Isotropy and the impossibility of all three axes then leave positive masses only on the four lines, each with total 3/4. The converse follows by direct triple tests. This is the extension in `dualstress-sphere.tex`.

### Coordinates, linear separators and joint cuts

For B the matrix of reference rows, writing a unit vector as Bᵀb gives bᵀGb = 1 and covariance of the coefficient columns equal to H = G⁻¹. Replacing a reference row multiplies the squared determinant by b_i². Replacing two gives the square of a two-by-two minor of the columns. These comparisons use the actual maximal triple, so both hold for all subsequent columns. Expressing the correlation product as a symmetric bilinear form gives the two triple tests in `sphere.tex`. Repeated labels and singular triples cause no exception.

The reference signs give 1ᵀG1 < 3 and 1ᵀH1 > 3 by Cauchy. The three reference scores are one. Therefore the largest remaining squared coefficient sum is at least 1+(1ᵀH1-3)/(3c). This also holds with an upper bound on c. The score is at most 9 since each coefficient has magnitude at most one.

For any six score upper bounds s_i, any real threshold r gives an upper bound on the weighted total of
`3r + c sum_i max(s_i-r,0)`. The implementation takes the minimum over the six choices r=s_i. Its initial sentinel exceeds the value at r=max(s_i). This computation replaces sorting and also works for negative scores. A separating form L requires strict excess of tr(LH) over that upper bound, and an independent exclusion of every direction scoring at least the proposed threshold.

For a joint cut the two test rows in Euclidean space correspond to B⁻¹l and B⁻¹u. Their Gram matrix uses H. Projecting the two candidate directions perpendicular to the fourth gives a two-row matrix whose squared nuclear norm is 2 minus the sum of the squared axial coordinates plus twice the square root of the three-vector Gram determinant. This follows from the two singular values and the Schur complement. Cauchy with the two axial terms gives the bound in the joint lemma. The test uses an upper bound on the **operator** norm squared of the two test rows. It proves that value by a two-by-two positive-definiteness test on the difference from a scalar matrix. The determinant cap holds also if the two candidate labels coincide. Signs of the two candidates may be changed independently, so ruling out simultaneous absolute-value violations justifies the disjunction used by the two child proposals.

## Coverage and arithmetic audit

* Rounding x, y, |z| down to multiples of 1/32 gives all required roots with 10 ≤ i ≤ 23, 0 ≤ j ≤ i and -j-1 ≤ k ≤ j after reflecting the last coordinate. The ordered interval x > 1/3 + 1/2000 and x < 3/4 suffices by the previous reductions. The two reference comparisons F ≥ 4/9 and D ≤ 16/27 are retained with their equality boundaries.
* The input tree specifies directions by four signed octants of the projective plane. Four midpoint subtriangles cover each triangular patch. Two initial rounds give 64 fourth-direction patches. A deferred patch is passed to all eight parameter children. A discard requires proof, and all bytes must be consumed. A proposal in a region already proved empty can be skipped after reading its grammar.
* For a triangular patch, dividing a quadratic numerator by the squared length gives a weighted average of six polarized ratios when all six denominator controls are positive. The code verifies positivity. The same construction bounds the entries of the normalized outer product, with additional clipping by the maximal-determinant constraints. The joint axial score uses the six ratios directly.
* For each coordinate interval [a,b], the quadratic Bernstein controls of 1, x, x² are (1,1,1), (a,(a+b)/2,b), (a²,ab,b²). Their tensor products enclose the determinant and each numerator of the inverse using 27 controls. The determinant is verified positive at every control before division. Common denominator weights give a convex combination of the inverse control matrices. Thus linear comparisons and positive-definiteness tests at all controls suffice. The score lower bound also uses the independent formula for the sum of the adjugate entries, 3-x²-y²-z²+2(x+y+z+xy+xz+yz), divided by the clipped determinant.
* Remaining directions are eliminated by a fresh recursive subdivision, independent of the tree proposal. Upper coefficients are valid on the nonnegative simplex in each signed chart. A form excludes a patch when every diagonal plus the positive off-diagonal row sum is strictly negative, by 2ab ≤ a²+b². Dropping a constraint with all upper coefficients nonnegative enlarges the feasible set. Child coefficients come from the polar pairings of vertices and midpoints rounded upwards. Each child must be excluded. An unresolved patch or a depth limit aborts the verifier.
* Endpoints are multiples of 2⁻⁴⁸ and are checked against an integer cap of 2⁶⁰. Sums of four endpoints with rounding offsets fit in signed 64 bits. Products before rescaling have magnitude at most 2¹²⁰ and fit signed 128 bits. Scaled division uses the positive endpoint appropriate for the sign and corrects truncation to floor. Signed right shifts use the C++20 floor convention. Square roots come from binary search with final squared-integer inequalities. Joint determinant products use signed 128 bits, including differences of interval endpoints. Little-endian signed input fields are decoded explicitly. No floating arithmetic enters the checker. The sanitized run completed without an undefined-behavior diagnostic.

The original and secondary implementations use the same mathematical constraints and certificate bytes, so agreement alone could not catch an incorrect geometric restriction. This is why the reduction, endpoint tests, signs, norm choice, treatment of degeneracy and root coverage are also reviewed above.
