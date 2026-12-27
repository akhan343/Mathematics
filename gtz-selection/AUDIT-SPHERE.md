# Spherical selection and its finite check

## What the proof covers

For unit $a_i\in\mathbb R^3$ with $\sum d_i a_i a_i^\top=I_3$, $d_i\ge0$, some three distinct labels give $\sum_{i\in S}a_i a_i^\top\succeq I_3/3$. This uses different masses for isotropy but counts each selected unit vector once. The proof does **not** extend to arbitrary lengths by normalizing rows individually. Such normalization changes the contribution of the chosen rows. See [the selection proof](sphere.tex), [equality argument](dualstress-sphere.tex), [stability](stability.tex) and [effective local test](stablebound.tex).

For an equal-length isometry of rank three take $a_i=\sqrt{n/3}\,U_i$, $d_i=3/n$. The Gram matrix in the conclusion has the same spectrum as the row Gram matrix on that triple. A singular triple cannot pass. Orthogonal completion of the columns and complementary row sets give the corank-three result. Equality in the equal-length problem requires four tetrahedral lines with equal counts, so $4\mid n$. The near-equal-length extension is an existence statement for a fixed absolute neighborhood. The paper does not compute its width.

## Reproduction

From the parent of `gtz-selection` run `sh gtz-selection/check.sh sphere`. This uses two separate integer verifiers and also attacks the primary verifier. The optional raw archive `gtz-selection/RA18-Sphere.zip` has SHA-256 `4a64f0ca16e7560266cebf86ffe688e18583e22fd2c280c110badd057ad24191`. Without it [both.py](experiments/sphere/both.py) generates proposals into a temporary directory. It compares the new manifest to [the reference](certificates/sphere.txt) and passes the generated inputs to the second verifier. Decisions in the floating-point search may depend on the build. A byte mismatch calls for inspecting the new manifest. Acceptance of a new tree rests on its mathematical checks.

For separate passes from this directory, choose a fresh directory `out` and run

```sh
mkdir out
python3 -IB experiments/sphere/replay.py --jobs 2 --keep out/trees --new-manifest out/manifest.txt
python3 -IB experiments/sphere/second.py out/trees --manifest out/manifest.txt --jobs 2
cmp certificates/sphere.txt out/manifest.txt
python3 -IB experiments/sphere/pack.py out/trees out/RA18-Sphere.zip
python3 -IB experiments/sphere/replay.py --archive out/RA18-Sphere.zip --jobs 2 --sanitize
python3 -IB experiments/sphere/attacks.py
python3 -IB experiments/sphere/second_tests.py out/RA18-Sphere.zip
```

The packer requires the reference hashes. A regeneration produced the same manifest on the test machine. See [generation](logs/sphere-search.txt), [replay](logs/sphere-both.txt), [sanitized primary replay](logs/sphere-sanitizer.txt), [primary attacks](logs/sphere-attacks.txt) and [secondary attacks](logs/sphere-corrupt.txt).

## Coverage and arithmetic

1. [Recompression](recompress.tex) bounds the maximum squared determinant $D$ below by $12/25$ and caps each mass by $3-\sqrt{3/D}$. Positive weights on fewer than six directions allow padding. The sign and order reduction keeps **both** signs of the third off-diagonal parameter. For a failure outside the analytic neighborhood, $1/3+1/2000<x<3/4$ and $x\ge y\ge |z|$. Root indices are floors on a grid of step $1/32$, using $-h-1$ on the negative side for absolute index $h$. Closed cells cover endpoints. Each driver builds all 4,760 required keys independently.
2. [search.cpp](experiments/sphere/search.cpp) proposes dyadic separating forms. [check.cpp](experiments/sphere/check.cpp) recomputes every needed inequality at scale $2^{44}$. [second.cpp](experiments/sphere/second.cpp) uses separate code at $2^{48}$. Signed 128-bit intermediates support outward rounding. The second verifier can close a region earlier with its different interval bounds. Only the structural counts and bytes need agree. Hash checks identify inputs and cannot establish an inequality.
3. A box can be discarded only by a verified domain test or by a test excluding its remaining directions. The adjugate and determinant of the three-row Gram matrix have degree at most two in each variable. Positive denominator coefficients give convex weights for the 27 ratio controls, bounding the inverse over the entire box. The mass comparison maximizes a linear objective with a known total and common cap. The joint test uses the two-by-two eigenvalue formula and a bound on the fourth direction to force a disjunction. Each alternative has its own proof. Recursive tests on directions use homogeneous polynomials on closed triangles, including their edges.
4. The primary run processed 595,698,529 bytes, 741,656 boxes, 30,225,883 fourth-direction triangles, 18,131,392 separating inequalities, 1,677,368 joint tests and 1,124,890,311 remaining-direction subdivisions. The 757 redundant records occur on already excluded domains. They cannot serve as certificates elsewhere.

## Tree grammar

Each file traverses a root in prefix order. Integers in proposal records are signed little-endian 32-bit words. A linear test is `E` for exclusion by the existing walls or `C` followed by six coefficients at scale $2^{28}$ and one threshold at $2^{26}$. A box uses a linear test, `X` for checked deletion, or `N` to process the current fourth-direction patches. A patch uses a linear test or one of the following records.

| Code | Obligation |
| --- | --- |
| `X` | Verify the patch is already excluded. |
| `S` | Check its four midpoint children. |
| `R` | Carry the patch into every child box. |
| `P` | Read two vectors and two thresholds, eight words at scale $2^{26}$. Verify the joint bound and both following linear tests. |

If any patches are deferred, all eight children of the box must follow. EOF must coincide with the end of the tree. Corruption tests bypass the hashes, exercising omissions, zero and invalid separators, wrong joint thresholds, incomplete subdivisions and trailing bytes. The secondary test also accepts a different valid separator.

## Lean boundary

[SphereScript](lean/RA18/SphereScript.lean) and the surrounding [formal development](sphere_lean.tex) reason about mathematical integers and real bounds. They include the checker soundness implication. Two verified filters reduce the obligation to 1,145 and then 830 roots. The formal implications `RA18.Sphere.Fixed.short_bound`, `short_strict`, `short_three` and `short_corank` require `Fixed.ShortReplay`. **No kernel proof of that finite premise is claimed.** The C++ results are a computer-assisted part of the conventional proof. The binary decoder is optional. The sharp repeated examples and all-rank determinant estimate have unconditional proofs in Lean. No C++ output is imported as a Lean axiom.
