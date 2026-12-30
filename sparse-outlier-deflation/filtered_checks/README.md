# Exact checks for the filtered terminal and sampled Gram

These tests check [filtered.tex](../filtered.tex), [PowerApply.lean](../lean/KE01/PowerApply.lean), [PowerApplyRefine.lean](../lean/KE01/PowerApplyRefine.lean) and [PowerApplyBoost.lean](../lean/KE01/PowerApplyBoost.lean). They also check the adaptive product count from [powergram.tex](../powergram.tex) and [Wedges.lean](../lean/KE01/Wedges.lean). The Python code is an independent implementation. The proofs do not depend on its outputs.

## Reproduction

Use Python 3.11 or later with assertions enabled. All dependencies are in the standard library. The recorded runs used CPython 3.15.2 on Apple silicon. From this directory the first command verifies the checked-in numbers. The remaining commands reproduce them in a separate output directory.

```sh
python3 -B verify.py
python3 -B run.py --out replay
python3 -B verify.py --out replay
for f in terminal.json census.json wedges.json refinement.json binary64.csv
do
    cmp "results/$f" "replay/$f"
done
```

The optional flag `--time` records elapsed nanoseconds for each metered kernel. [timings.csv](results/timings.csv) contains one local run. It excludes construction of test inputs and separate mathematical checks. Wall times vary with machine load and the sizes of intermediate integers. The exact rational files are deterministic. The binary64 comparison expects IEEE round-to-nearest behavior and no extended-precision intermediates.

[fixtures.py](fixtures.py) generates [cases.json](cases.json) and the floating-point sweep. The programs check that the archived cases match the generators. All selectors, signs, probabilities, dimensions, powers and shifts are fixed. A fixed tape describes one possible path. No pseudorandom generator is involved.

## Two constructions of the same small inverse

Let C be an m by d matrix of N stored entries. C is obtained by keeping the first m rows and d columns of a square source A. Keeping the rows alone gives B. The dense checker verifies exact positive definiteness of AᵀA, a tail bound σₖ₊₁(A)² ≤ u by deleting the first k columns and bounding the Gram of the remainder, and both shifted Gram comparisons in [1/2, 3/2] for A versus B and Bᵀ versus Cᵀ. These are prescribed restrictions. The test skips the upstream ridge sampling process of the chain.

[terminal.py](terminal.py) uses coordinate products and Walsh butterflies. Set Z = CCᵀ, T = Z/(16u), ℓ = 10L, F = T^ℓ Ω, H = I + FᵀF, and P = uI + CᵀF H⁻¹ FᵀC. The stored matrix K has order r, the sketch width. The tests use L = 10, including the extreme cases. Two implementations must give identical K.

* The moment method applies Ω to a basis vector, applies T through its sparse factors, then applies Ωᵀ at powers 2ℓ and 2ℓ + 1. The two resulting matrices M₀ and M₁ give K = u(I + M₀) + 16u M₁.
* The fused method of `PowerApply.smallCode` computes y = Fx and then ux + Fᵀ(uy + C(Cᵀy)) for each basis vector x. Neither procedure needs the full F.

Both use the [mixed-column inverse algorithm](../lean/KE01/Invert.lean) on the same K. It forms KᵀK, inserts the columns successively into the identity using rank-one inverse updates, and multiplies by Kᵀ. Every application computes

```text
P⁻¹ b = (b − CᵀF K⁻¹ FᵀCb) / u.
```

The `lean` mode pads to a power of two and uses an unnormalized signed Walsh transform. The `normalized` mode pads to a power of four D and multiplies by 2^j/√D for inclusion rate 4⁻ʲ. Sign bit 1 means +1. A coordinate survives if its 2j-bit word is all zero. Some tests force a small rate or cap to provoke thinning and failure. If the specified width is exceeded the map is zero. Empty selectors and zero original rows are exercised. At these small dimensions the conservative Lean probability schedule would retain every coordinate.

[reference.py](reference.py) constructs Ω by parity, forms F by dense repeated squaring and computes H⁻¹, K⁻¹ and P⁻¹ by exact Gauss–Jordan elimination. The runner compares both moments, K, its inverse, the action on every basis vector and a test right-hand side. It checks P ≼ G = CᵀC + uI and finds the smallest positive integer ρ such that G ≼ ρP using exact Schur complements. The checker compares the independent dense results against the archived SHA-256 digests of signed hexadecimal numerator and denominator pairs. These digests keep large rational outputs compact.

Every original physical system Ax = b is also solved by a diagnostic exact preconditioned conjugate gradient iteration on AᵀA with right-hand side Aᵀb. For d < n the inverse action is extended by the direct sum with u⁻¹I on the omitted coordinates. When C differs from A, an additional run solves Gx = b' using the unextended action. All solutions agree exactly with separate dense solves and have zero squared residual. The diagnostic iteration uses at most the ambient dimension. It does not implement the paper's outer scale search.

## Operation counts and results

The [terminal log](results/terminal.json) records each addition, subtraction, multiplication and division. Every inner product accumulates from zero. The meter excludes integer control, comparisons, memory operations, supplied rational constants, selector generation and independent verification work. The bit count includes D signs and 2jD selector bits. The experiment uses classical arithmetic throughout.

For a non-overflowing sketch one transform costs W = D log₂ D + D in the unnormalized mode, with D extra multiplications for normalization. On overflow W = 0. Write S = 4N + m + 2 and V = W + ℓS. The two scalar slots in S recompute the reciprocal of 16u.

| Kernel | Field slots |
|---|---|
| Moments | r(3W + (2ℓ+1)S + 1 + 4r) |
| Fused basis calls | r(2V + 4N + 2m + 2r) |
| Small inverse | 4r³ + r(4r² + 2r + 2) |
| One Woodbury application | 2V + 4N + 2r² + 2d + 1 |

[verify.py](verify.py) checks each operation type separately, including the diagnostic solvers. In the next table setup uses one of the first two kernel columns plus the small inverse. Physical work includes the initial Aᵀb and all applications of the already constructed preconditioner. The single application column is a separate measurement.

| Fixture | r | Moments | Fused | Inverse | Apply | Physical work | Steps | ρ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| nonnormal | 4 | 27548 | 27472 | 552 | 6893 | 27857 | 4 | 2 |
| near_cutoff | 2 | 8958 | 8920 | 76 | 4465 | 18091 | 4 | 3 |
| tied_above | 2 | 6948 | 6908 | 76 | 3461 | 14075 | 4 | 2 |
| rectangular | 1 | 2666 | 2648 | 12 | 2647 | 10831 | 4 | 2 |
| scaled_shift | 4 | 20360 | 20264 | 552 | 5091 | 15432 | 3 | 2 |
| annihilated | 1 | 4073 | 4054 | 12 | 4055 | 8189 | 2 | 2049 |
| cap_overflow | 1 | 4427 | 4426 | 12 | 4427 | 13454 | 3 | 4097 |
| empty_selector | 0 | 0 | 0 | 0 | 1411 | 2885 | 2 | 10 |
| empty_rows | 1 | 410 | 404 | 12 | 411 | 454 | 1 | 1 |
| extreme | 1 | 1415 | 1410 | 12 | 1411 | 2885 | 2 | 2 |

In `annihilated` the selected Walsh row kills the large direction (1, 1). In `cap_overflow` an artificially small cap discards the transform. The identities remain valid even though these preconditioners have poor comparison constants. The `extreme` source has entries 2¹²⁸ and 1/2 on the diagonal. Its single stored K entry needs 50,657 bits in its numerator. The field-operation model gives no bound on bit complexity.

## Refinement and finite laws

[refinement.py](refinement.py) uses the rolling kernel of [RefineKernel.lean](../lean/KE01/RefineKernel.lean) with the implicit filtered action, including its last successor update. A two-dimensional test verifies GP ≠ PG and P ≼ G ≼ 4P. With interval [1, 4] and degrees 0, 1, 2, 4 and 8, it checks the exact error against the independently formed polynomial Tⱼ(w(P⁻¹G))G⁻¹b/Tⱼ(w(0)), where w(x) = (5−2x)/3. At degree 8 the squared relative G-energy error was about 8.44 × 10⁻⁹ and the count was 29,583. The short degrees and tight interval in [refinement.json](results/refinement.json) are chosen for a small rational check. The uniform Lean parameters use [1/256, 256] and degree 51,200 L.

[census.py](census.py) sums all 1,088 positive-probability sign and retention outcomes across eight normalized order-four experiments. Each matrix has k leading singular values equal to 16 and remaining values equal to 1, with u = 1. The high left singular space consists of the first k coordinates or their normalized Walsh rotation. Each successful lower embedding on the high space also passed G ≼ 33P. All four cases with full retention passed both tests with mass one. At the deliberately low rate 1/4, the exact success masses for the two tests coincided on these examples.

| k | Coordinate | Walsh rotation |
|---:|---:|---:|
| 1 | 175/256 | 239/512 |
| 2 | 49/256 | 65/512 |

The [recorded census](results/census.json) checks the effect of excessive thinning. It gives no estimate of the failure probability for arbitrary inputs at the theoretical rate.

## Adaptive wedges and the quarter-power bridge

[wedges.py](wedges.py) enumerates 256 pairs of selectors for each of four matrices X. For Y = XᵀX and the recorded shift v, the first probabilities are the ridge scores divided by two plus 1/256, rounded upward to powers of 1/4 and capped at one. The second probabilities follow the same rule for the transpose of the inverse-probability-scaled sampled rows. The program computes exact scores using dense reference inverses solely to specify these test laws. The product kernel itself filters each row support of X twice, counts its selected pairs, and uses exactly three multiplies and one add per pair. Every selected product matrix agrees with the corresponding weighted restriction of Y.

The program verifies the exact mixed moments and the equality of two expected-count formulas. The [results](results/wedges.json) include work after dropping paths with more than two rows or columns and the stronger variational bound proved in `Wedges.ridge_estimates`. For each support I let s be the sum over I of twice the ridge score plus 1/64 per coordinate. The last column sums s²+s over rows. Every fixture also passes the support-linear bound 2 nnz(X).

| Matrix | nnz(X) | Mean products | Mean nonzeros | Product of marginals | Bound |
|---|---:|---:|---:|---:|---:|
| diagonal | 4 | 0.0625 | 0.0625 | 0.00121689 | 0.194187 |
| shared | 8 | 0.109496 | 0.069513 | 0.0161835 | 0.592959 |
| cancellation | 8 | 0.533081 | 0.25 | 0.0661621 | 1.35036 |
| cycle | 7 | 0.152914 | 0.106039 | 0.0235243 | 1.40321 |

**Why the linear term matters.** In the general conditional-selector lemma take a singleton support, h = 1, p = a = 4⁻ʲ, f = p(1−p), and ξ Bernoulli with rate p. Let the second rate be 1 when ξ is present and p² otherwise. Both rates satisfy q ≤ a + ξf/p. The expected pair count is p, while multiplying unconditional marginals gives p(p + (1−p)p²). Their ratio tends to infinity as j increases. Hence no universal constant times the square term alone suffices under those hypotheses. The program checks six dyadic instances through j = 32. This is an obstruction to a particular estimate only.

The bridge check uses a rational noncommuting pair of compressed and uncompressed dual Grams. It verifies both sampling comparisons and evaluates J at shifts 16 and 256 for u = 4. The exact comparisons place BᵀB + uI between one half and one times Y + uI for B = J R₀. All eigenvalues of J(BBᵀ + uI)J lie in [1/2, 2]. This single example skips the high-row random compression and the full descent.

## Binary64 stress

[binary64.csv](results/binary64.csv) compares the same scalar loops with exact P⁻¹b on 22 scalar and coupled tests. Six results had relative error below 10⁻⁶, ten reached or exceeded it, and six overflowed. The first failures appear already at leading entry 17/4. In the scalar case the computed value is 2 against an exact result near 0.104918. The control column supplies a separately rounded exact K⁻¹ to the binary64 action. Its scalar error there drops below 10⁻¹³, exposing instability in setup. In the coupled case with leading entry 9/2, even that control has relative error above 10⁴. The control is a diagnostic and does not enter the measured solver. Errors are reported as base-ten logarithms of relative Euclidean errors. The arithmetic identities and the exact-real complexity arguments provide no floating-point stability guarantee.
