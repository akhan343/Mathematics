# Independent exterior-orbit determinant checker

[orbit_verify.cpp](../code/orbit_verify.cpp) reads a stream of finite cases from standard input until end of file. It checks a nonzero Jacobian-style minor of a list of exterior-product columns. Relating each listed block to the required mathematical subspace and validating that the list covers a proof tree are separate tasks. This checker never calls the discovery code.

## Build and test

Run from the repository root.

```sh
mkdir -p build
c++ -O3 -std=c++17 code/orbit_verify.cpp -o build/orbit-check-int
python3 code/test_orbit_verify.py build/orbit-check-int
```

An optional macOS build uses bounded single-precision matrix products.

```sh
c++ -O3 -std=c++17 -DTR31_ACCELERATE -framework Accelerate code/orbit_verify.cpp -o build/orbit-check
VECLIB_MAXIMUM_THREADS=1 python3 code/test_orbit_verify.py build/orbit-check --benchmark 3
```

Use `build/orbit-check-int < cases.txt` to verify a stream of records. Check the exit status as well as the count and metadata of successful cases. The program stops on the first rejection. Earlier successful records remain in the output.

## Format

Each case consists of the following whitespace-separated integers, in order.

1. A header `a n r m det` supplies the exterior degree, vector-space dimension, number of blocks, requested order and nonzero residue in the field of 251 elements. The supported degrees are 1 through 10 with a ≤ n ≤ 26.
2. Exactly r blocks follow. In each block the first integer c specifies the number of columns. The next c integers are distinct n-bit masks of weight a, with bit zero representing coordinate zero. The block ends with n² entries between 0 and 250 inclusive of a row-major matrix G. Invertibility is checked even for a block with no selected columns.
3. Two lists of length m specify the ordered indices of selected rows and columns. Both index sets start at zero. Rows are all weight-a masks sorted by increasing numeric value. Columns are indexed in the concatenation of the given block lists. Duplicates and out-of-range selections fail.

On success the output line is `OK a n r m det`. The determinant is computed on the specified ordered lists, including signs. For example this record gives a diagonal map with entries 1, 2, 3. The first two exterior-square coordinates have diagonal entries 2 and 3, giving residue 6.

```text
2 3 1 2 6
2 3 5
1 0 0
0 2 0
0 0 3
0 1
0 1
```

## Exact computation

The column for a mask J is the exterior product of the G columns indexed by J in increasing order. Its entry at I is the determinant of G on rows I and columns J, also in increasing order. If I has entries i₁ < ⋯ < iₐ, its index is the sum of binomial(iⱼ,j) over j=1,…,a. This follows by removing the largest index, since there are binomial(iₐ,a) earlier masks omitting that index and all higher indices. The verifier inverts the formula to unrank rows.

For each block the selected column tuples are sorted lexicographically while retaining their requested output positions. Consecutive tuples can share their increasing column prefixes. For each new prefix of length k the checker expands the subdeterminants along the last column, using the precomputed indices of the k−1 row tuples obtained by removing one entry. At k=a only the requested rows are needed. The signs are incorporated by using the field residue or its additive inverse. Each sum is bounded by 10·251·250 before reduction. For small selected orders in much larger ambient spaces direct modular elimination of each requested submatrix avoids the cost of all lower minors.

Contiguous column storage computes the transpose of the selected matrix, which preserves its determinant. The blocked elimination and exactness bounds are those of [verification.md](verification.md). All matrix and minor computations are over the field of 251 elements. A nonzero residue lifts to a nonzero integer determinant. For the selected order m the final elimination uses O(m³) operations and O(m²) entries. The comparison with the arithmetic of the proof tree is external to this C++ program.

The [test script](../code/test_orbit_verify.py) compares small cases with integer Bareiss determinants and checks the identity det(Λᵃ G) = det(G)^binomial(n−1,a−1) for an entire compound matrix, including a row swap. It exercises all supported degrees, empty blocks, a sparse selection in dimension 26, panel boundaries, and malformed or false records. The outputs are in [the regression log](../logs/orbit-regression.log).
