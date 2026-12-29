# Adversarial review of the TR-31 argument

This is a second AI review by GPT-6 through Codex, dated 2026-12-29. It supplies neither independent human review nor a Lean proof. I found no counterexample or missing implication in the main reductions I examined. The conclusion depends on exact external computations. I inspected both C++ checkers and the count scripts, reran the structural and metadata checks below and independently recomputed a sample of determinants. I did not rerun the full numerical inventories or the Lean build in this review.

## Points to make explicit in the paper

1. The three-plane transfer in [large.tex](../large.tex) is a limit of spans. Substitution of zero into the original three frames gives only (3d-1) dimensions. The divided relation produces the additional direction. In the first summand the derivative on the diagonal has no component of bidegree ((2,2)), so it belongs to the first two tangent spaces. After deleting the common factor, this derivative is independent of the three radial vectors. The two limiting ranks add to (3d).
2. In [mixed.tex](../mixed.tex) and [quintic_signed.tex](../quintic_signed.tex), continuing a signed seed uses a possibly nonsquare trace and a square residual. The earlier discussion emphasizes the other order. The rule works in either order. Adding a square block of order (r) changes the target from (min(R,C)) to (r+min(R,C)). The old tagged frames that are later deleted have at most their nominal number of literal columns. This justifies the cost even when free frames provide redundant columns.
3. In [orbits.tex](../orbits.tex), each parent group or deliberately coupled pair contributes at most one group to each child. This is essential for the simultaneous rank argument. Within one child the group transformations can therefore be varied independently. The two children may share each transformation, including through inverse transpose. The inverse images of the two nonempty open conditions meet in the common irreducible product. Truncating an excessive shape selects a subspace with the same transformation. Splitting it into independently moved individual masks would require a different argument.
4. A bounded binary32 run relies on ordinary dot products with at least that precision. The integer bound (250+256\cdot250^2<2^{24}) is sound under this assumption. State which inventories used the portable integer path and which used accelerated multiplication. A transcript alone does not establish a determinant. The finite supplement command `python3 code/finite.py --verify` uses the specific executable `build/verify`.

## Checks performed

From the project directory with assertions enabled I ran

```sh
python3 -B code/inventory.py --log logs/verify.log
python3 -B code/inventory.py --quartic --log logs/verify-quartic-integer.log
python3 -B code/graph_check.py
python3 -B code/integer_mixed.py --log logs/verify-mixed.log
python3 -B code/integer_quintic.py
python3 -B code/orbit_audit.py --routes-only
```

The first two inventories had 129 and 57 entries. The cubic graphs used 6,274 curves and 2,857 distinct tests. The quartic reconstruction matched 3,262 tests and checked 65,664 terminal systems. The quintic reconstruction matched 26 square trace tests and 7,055 signed tests. The integer schedules check full vectors, including old tags, extension widths, nominal orders and signed corrections. I also checked the argument extending each finite strip. In degree five the adjustment interval translates by the change of the first difference of (X), since the change of the second difference is (L). Thus its nonemptiness persists.

I enumerated the first dimensions meeting the large-format cutoff independently using integer binomial coefficients and compared the missing endpoint set with the JSON filenames. There were 1,444 pairs and 2,830 roots. I checked the 62 ordinary supplement endpoint records against their expected dimensions and matched the reconstructed ordered numerical requests from `orbit_audit.jobs` to the 1,045 entries in `logs/orbit-integer.log`. The route check counted 8,332 splits, 12,513 stationarity leaves and 1,479 numerical occurrences. The labels `fail` and `direct` require numerical checks just as `num` does.

For separate spot checks I used direct column replacement and modular Gaussian elimination from the last column, enumerating rows with Python combinations. In the exceptional table order the four lower minors had residues 63, 125, 182 and 159 modulo 251. The three-by-three upper-bound probe for the fourth frame has determinant 7,644,119,040,000. The ordinary mixed quartic records at dimensions 8 and 9 gave 86 and 32. The quintic trace at 10 gave 92 and ordinary endpoints at 10 gave 204 and 149.

For each degree among the numerical orbit leaves I chose the smallest order, breaking ties by first index in the sorted list of reconstructed keys. I expanded the stored matrix seeds, checked invertibility and directly evaluated the determinants on the selected row and column subsets. The rows were sorted by reversed increasing tuple, equivalent to increasing binary mask. The resulting matrix was transposed before elimination.

| Exterior degree | Dimension | Order | Residue modulo 251 |
|---:|---:|---:|---:|
| 3 | 15 | 400 | 176 |
| 4 | 13 | 560 | 39 |
| 5 | 12 | 612 | 133 |
| 6 | 12 | 642 | 118 |

All sampled residues agreed with the supplied records. The reproducible checks of the entire inventories are described in [verification.md](verification.md), [integer-mixed.md](integer-mixed.md), [quintic.md](quintic.md) and [orbit-audit.md](orbit-audit.md).
