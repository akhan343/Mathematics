# Exact checks of packed sparse moments and inverse actions

These are independent, finite tests of the arithmetic in [packed.tex](../packed.tex) and [quadratic.tex](../quadratic.tex). The tests exercise signed decoding, masked Walsh transforms, sparse powers, dense inverse applications, Newton–Schulz inversion and one fixed-trial physical solve. They use exact signed integers and rationals throughout. Parameter choices deliberately include rounding failures.

## Reproduction

From this directory, use Python 3.9 or later with the standard library. Leave assertions enabled.

```sh
python3 -B verify.py --check results.json
python3 -B verify.py --output my-run.json
```

Both commands run all checks. The first compares exact values and operation counts against the saved data. The second writes a fresh snapshot. [results.json](results.json) records one run on macOS arm64 with CPython 3.15.2. The same deterministic fields also matched CPython 3.9.6. Source hashes and the Python version are recorded. Times vary between runs.

* [kernels.py](kernels.py) implements the measured algorithms. A single real register may hold an integer of arbitrary size. Its signed digits are recovered in descending order by comparison with half-integer thresholds after clearing denominators. Grid truncation uses comparisons to integer thresholds. The algorithms use no integer-part or bit-extraction primitive on packed data.
* [verify.py](verify.py) contains separate oracles and charge formulas. Dense matrix products, index parity for Walsh entries, exact Gauss–Jordan inversion, ordinary integer rounding and direct scalar recurrences provide cross-checks. Integer bit lengths measure packed values and choose diagnostic widths from dimension bounds outside the kernels. Only the oracles use floor or conversion to integer for arithmetic rounding.
* The timing field `wall_seconds_including_oracles` includes reference calculations. The separate `physical_kernel_seconds` timings omit dense reference calculations, but include counters and copying references to each observed vector. No statistical timing inference is intended.

## Tests

| Suite | Checks |
|---|---|
| Signed digits | All 6,561 vectors of length four in the alphabet from −4 through 4. Also zero length, alternating endpoints, and 257-bit coefficient bounds. Each recovered vector and its scalar encoding are compared independently. |
| Moments | Ten cases up to order 33 including a zero matrix, a single entry, triangular matrices, row and column hubs, cancellations, shuffled coordinates, empty and full selections, and non-power-of-two dimensions. Direct matrix products check both moments. |
| Dense action | Nine shapes through order 128. Each setup serves 13 applications including feedback from previous outputs, both clipping endpoints, inputs over 1,000 bits beyond the grid scale, and entries just below the first grid point. |
| Newton–Schulz | Thirteen cases at orders 1 through 8. Spectral endpoints, rational rotations and reflections, non-dyadic input and exact positive and negative rounding ties are included. Every iterate matches a direct rational recurrence. The Frobenius error before final rounding is at most $2^{-4p}$ on the tests. Final maximum entry error is at most $2^{-p}$. |
| Physical solve | Ten tests on one nonsymmetric system. These check every rounded action, the full solution against an independently evaluated recurrence, and the true relative residual. One run uses packed Newton inversion throughout. |
| Coupling | A two-column sketch of a sparse matrix with a dense row and column gives a non-dyadic core with $h=83/57$. Its moment-based construction matches the explicit Gram formula. Both exact inversion and the rounded Newton iteration are checked. |

## Counting convention

Every addition, subtraction, multiplication and division on data costs one field operation, including in sums starting at zero. Bounds and truncation searches count comparisons separately. Copying, memory, loop indices, input generation, random selections, assertions, test oracles and timing instrumentation are outside these kernel counts. Sketch coordinates and signs are fixed inputs. The counts do not include the adaptive outer trial loop, its sampling law or the baseline branch. Values of `max_sampled_packed_bits` measure selected packed scalars entering decoders or leaving the packer. These samples can understate the largest temporary register.

With $q$ digits of magnitude at most $2^w$, radix $2^{w+2}$ costs $w+3+q$ field operations to initialize in this implementation. Packing costs $2q$. Decoding each digit costs $D(w)=3(w+2)+6$ field operations and $w+2$ comparisons. A candidate step adds a power of two, doubles the candidate and multiplies by the current digit weight. The initial threshold and final signed subtraction use six more field operations. Both endpoints are included.

With $N$ supplied coordinates, $d$ padded rows, $r$ selected columns and filter power $\ell$, the two moments share the same sparse trajectory. Their joint field count is

$$
 w+3+r + 3(d\log_2 d+n) + 4(2\ell+1)N + 2r^2 D(w).
$$

The encoder uses one signed Walsh application. The two requested powers each use a reverse transform. Only the $2r$ resulting packed outputs are decoded. For an integer input with entries bounded by $2^s$, the diagnostic width is the bit length of $n$ plus $2(2\ell+1)$ times the bit length of $n2^s$. This covers the moment entry bound $n(n2^s)^{2(2\ell+1)}$.

A dense repeated action sets $w=5p$. Its one-time charge is $w+4+r+(2p+6)r^2$. A call costs $r(2p+4+2+D(w)+1)$ field operations and $r(7p+5)$ comparisons. This includes clipping and truncation, the packed dot product, extraction and rescaling. At $p=20$ the measured counts were

| Order | One-time field operations | Per-call field operations | Largest sampled packed integer in bits |
|---:|---:|---:|---:|
| 16 | 11,896 | 5,744 | 1,613 |
| 32 | 47,240 | 11,488 | 3,244 |
| 64 | 188,584 | 22,976 | 6,510 |
| 128 | 753,896 | 45,952 | 13,039 |

The Newton tests use $4p+4$ iterations, initial $2^{-p-1}I$ and nearest rounding on the $2^{-20p}$ grid, with ties toward the larger value. Numerators of the core and iterates use the same denominator. Two applications of the packed matrix product give the numerator of $X_i K_1 X_i$ at denominator $2^{60p}$. The chosen width $66p+8$ covers both products on the tested spectral range. In particular, the input numerators are bounded by $2^{21p+1}$ and $2^{21p+2}$, and $r\le 2^p$. Each square product uses $r^2(4+D(66p+8))$ field operations after radix initialization. The executable checks the total including initial, intermediate and final rounding. The eight-dimensional reflection case at $p=8$ cost 8,770,148 field operations and 2,902,272 comparisons. Exact real arithmetic hides register size. The Python timings reflect arbitrary-precision integer costs.

## Fixed-trial residuals

The matrix has row entries $1,-1/2,1/8,1/8,-1/8$ at distinct zero-based columns $3,4,1,0,2$. Its singular values are the corresponding absolute entries. The right hand side is $(1,-1/2,1/3,1/5,-1/4)$. The sparse dyadics and their integer numerators are supplied. Use $d=16$, selected columns 0 and 1, signs $(1,-1,-1,1,-1)$, Walsh denominator 2, $h=1/16$, $\ell=2$ and degree 48. The unrounded reference preconditioner satisfies $P/16\prec A^\top A\prec 2P$, checked by exact Schur complements. The physical iteration uses this interval. The table shows the relative norm rounded for display. Exact squared ratios appear in the JSON. A clip counts a single coordinate of the dense right hand side exceeding the search range.

| Bits $p$ | Core inverse | Clips | Relative residual | Field operations | Comparisons | Setup ms | Iteration ms |
|---:|---|---:|---:|---:|---:|---:|---:|
| 8 | Exact | 94 | 9.271e+63 | 32,570 | 6,452 | 0.164 | 8.067 |
| 16 | Exact | 56 | 2.486e+36 | 45,730 | 11,892 | 0.167 | 9.142 |
| 18 | Exact | 48 | 1.472e+31 | 49,020 | 13,252 | 0.165 | 9.434 |
| 20 | Exact | 0 | 1.635e−8 | 52,310 | 14,612 | 0.170 | 10.257 |
| 24 | Exact | 0 | 1.680e−8 | 58,890 | 17,332 | 0.178 | 10.843 |
| 48 | Exact | 0 | 2.174e−8 | 98,370 | 33,652 | 0.241 | 15.010 |
| 96 | Exact | 0 | 2.174e−8 | 177,330 | 66,292 | 0.364 | 28.624 |
| 24 | Newton | 0 | 1.680e−8 | 4,521,158 | 1,500,612 | 2,101.193 | 10.889 |

Even the exact inverse branch truncates the core inverse before packing. At low precision that truncation can damage the preconditioner, and the iterates can reach the clip threshold. This illustrates why the perturbation and iterate-growth arguments matter. The reduced bit budgets, degree, filter power, chosen shift, interval, and fixed sketches here serve only as finite diagnostics. They do not implement the paper's full schedule. These experiments establish neither the worst-case asymptotics nor the success probability of the solver.

## Supplement for the Lean iteration

Run the checks below from this directory. Both programs use only Python's standard library. The supplementary script reuses the independent dense reference functions in `verify.py`.

```sh
python3 -B check_variant.py --check variant_results.json
python3 -B check_variant.py --output my-variant-run.json
```

[lean_variant.py](lean_variant.py) models the operations in the Lean [Radix](../lean/KE01/Radix.lean), [RoundedInverse](../lean/KE01/RoundedInverse.lean) and [Doubling](../lean/KE01/Doubling.lean) modules. [check_variant.py](check_variant.py) checks the values, comparison counts, and bounds on the charged slots. [variant_results.json](variant_results.json) records the exact outcomes, including expected failures. Both the CPython 3.15.2 and 3.9.6 runs matched. The model counts the scheduled arithmetic slots of the Lean recursion, including its slack for scalar coefficients and one reserved reciprocal even for a zero operand. This supplement was written in Python separately from the formalization.

The packing direction here places the first coefficient at weight one. Each input is clipped to $[-2^U,2^U]$ and rounded to grid $2^{-B}$ with half ties toward the larger number. For an inverse with range parameter $p$, start at $2^{-4p}I$ and perform $8p$ updates. Both operands of each multiplication are quantized afresh. In particular the first product is rounded again before entering the second product. All eight inverse cases are checked at every iteration against direct rounded matrix arithmetic. These tests deliberately replace the Lean choices $U=120p^2$ and $B=10000p^2$ by much smaller values. For example, with $p=10$, $U=14$ and $K=\operatorname{diag}(2^{-10},2^{10})$, the final maximum entry error is about $4.85\times10^{-20}$ at $B=72$. At $B=4$ the first eigenvalue rounds to zero and the error exceeds $10^{21}$. A separate case forces range clipping.

The 18 doubling checks use $F=I$, $h=1$, $J=A^\top$, $K=2I+AA^\top$ and $P=I+A^\top A/2$. They operate on negative diagonal, nonnormal triangular, and mixed-sign rational matrices of order two. For each matrix the interval $P/16\prec A^\top A\prec2P$ is certified by exact elimination. With a supplied computed inverse, the solve count includes its packed preparation, $A^\top b$, normalization by the peak with a zero guard, sparse matrix products and the full recursive traversal. Inverse costs are recorded separately. The independent checks compare the computed solution with the composed nonlinear error map. They also compare the exact linear error map with ordinary degree-by-degree Chebyshev evaluation. Scaling $b$ by $2^{-130}$ scales the computed result identically in the tested cases. Zero right hand sides exercise the reciprocal guard.

For $A=\left(\begin{smallmatrix}1&3\\0&-1\end{smallmatrix}\right)$, the degree-32 run with $B=48$ has a relative residual near $7.87\times10^{-6}$ and costs 51,924 slots after the inverse computation. With this same matrix and a separately supplied exact core inverse, the peak-normalized action $q$ at $B=8$ satisfies

$$
 q((1,3))-q((1,0))-q((0,3))=(7/16384,7/8192).
$$

This exact nonzero defect illustrates why the doubled error proof tracks a nonlinear callback. The chosen frame, degrees, intervals and precisions are diagnostic inputs. The adaptive checks below exercise the outer control flow with reduced parameters.

## Adaptive sparse solves with reduced constants

Replay the saved paths, their cross-checks, and their operation counts from this directory with

```sh
python3 -B check_adaptive.py --check adaptive_results.json
```

[adaptive.py](adaptive.py) starts with coordinate triples and a nonzero right hand side. [check_adaptive.py](check_adaptive.py) defines the synthetic inputs and independent dense rational checks. [adaptive_results.json](adaptive_results.json) contains all scales, signs, selected coordinates, probes, decisions and charges. To save a new run, replace `--check adaptive_results.json` with `--output my-adaptive-run.json`. The saved times include reference checks. The pseudorandom bit streams are seeded for replay.

The experiment normalizes the matrix and right hand side separately. All inputs have $k=2$ and $\varepsilon=1/16$. The supplied $\kappa$ is one except in the bounded-tail case, where it is $3/2$. In that case the input has a leading block $\left(\begin{smallmatrix}16&8\\0&-8\end{smallmatrix}\right)$ and two additional diagonal entries $3,-2$. The checks verify by exact elimination that both leading singular values exceed three, so the tail is genuinely nonconstant. The strong-outlier input has leading block $\left(\begin{smallmatrix}12&2\\0&4\end{smallmatrix}\right)$ and remaining diagonal entries $1,-1$.

For trial $j$ starting at zero, set $s=n^2/4^j$ and $h=64\kappa^2s$. Draw fresh signs on the four padded coordinates, independently include each Walsh row with probability $1/2$, and draw one fresh sign probe. A selection above $k+1$ rows terminates the experiment with a recorded failure. Empty selections are legal. Round the sparse input to $j+2$ fractional bits. Use unnormalized signed Walsh transforms and filter power one. Two integer moments are recovered by the first script's signed decoder and rescaled into the small positive definite core. The inverse uses the Lean variant's 96 Newton steps with $p=12$, $U=16$ and 64 internal fractional bits. Repeated actions quantize to 32 fractional bits and normalize each argument by its peak.

Apply two steps of the shifted inverse power test to the probe, using the doubled Chebyshev solve with interval $[1/(128\kappa^2),4]$ and depth six. Advance exactly when the computed $y$ is nonzero and $\|Ay\|^2\le4s\|y\|^2$ in normalized coordinates. Otherwise solve the unshifted physical system, test its exact residual, restore the original scale and return an answer only on success. The experiment caps the search at eight trials. The separate exhaustion and residual-failure runs deliberately lower the trial cap to one or the depth to one, respectively.

| Case | Trials | Relative residual | Field slots | Comparisons | Bits |
|---|---:|---:|---:|---:|---:|
| Negative diagonal | 5 | 0.006394 | 1,867,589 | 515,927 | 55 |
| Nonnormal triangular | 5 | 0.003708 | 3,089,050 | 918,381 | 55 |
| Mixed signs | 5 | 0.006358 | 2,453,877 | 693,019 | 55 |
| Strong outliers | 8 | 0.001657 | 6,320,960 | 2,003,081 | 96 |
| Bounded tail | 7 | 0.036732 | 5,753,535 | 1,776,042 | 84 |
| Row cap | 1 | No candidate | 29 | 17 | 11 |
| Trial exhaustion | 1 | No candidate | 342,950 | 89,364 | 11 |
| Residual failure | 4 | 0.861537, rejected | 596,113 | 138,461 | 44 |

Each phase in the JSON records a triple of field slots, comparison slots and bit draws. Counted phases include normalization, sampling and shift, input rounding, moment construction, core rescaling, Newton inversion, preparation, shifted tests, Rayleigh decisions, advances, physical iteration, residual test and scale restoration. Slots use the scheduled charges of the underlying kernels, including the recursive coefficients' allowance. The ledger excludes index control, copying, PRNG internals, diagnostics and the independent dense observer. Only dimensions enter the diagnostic width calculation. The observer checks the scaling, core, inverse, every rounded callback output, every advance decision and every computed physical residual against the original unnormalized input. Exact comparisons govern the decisions. The JSON uses decimals for readability and includes a SHA-256 digest of each exact squared residual ratio.

These are complete sample paths of a reduced-constant solver. The fixed selection probability, cap, precision, filter power, probe count, iteration interval and depth are experimental. The physical solve runs only when the test stops. All cases exercise the packed branch. The examples do not cover the baseline branch or imply any probability bound.
