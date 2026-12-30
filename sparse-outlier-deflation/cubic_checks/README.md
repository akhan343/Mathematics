# Exact rational runs of KE01.Cubic.sparse_solver

This is an independent executable translation of the restricted deterministic solver in [deterministic.tex](../deterministic.tex), under the hypotheses of [KE01.Cubic.sparse_solver](../lean/KE01/Uniform.lean). The input is nonsingular and each column has at most d nonzeros. The parameters satisfy 1 ≤ d ≤ n, 1 ≤ κ ≤ k < n, σₖ₊₁ ≤ κ σₙ and 0 < ε < 1/2. The tested right-hand sides are nonzero.

## Run

Use Python 3.10 or later with assertions enabled. The recorded runs used CPython 3.15.2 and only the standard library. Run these commands from this directory.

```sh
python3 -B verify.py
python3 solver.py cases.json > replay.json
python3 -B verify.py --results replay.json --summary replay.csv
cmp results.json replay.json
cmp summary.csv replay.csv
python3 -B horizon.py > horizon-replay.json
cmp horizon.json horizon-replay.json
```

The first command checks the archived outputs and executes the solver with an audit at each inverse update and CG iteration. The second runs the solver alone. The final two commands check a case that stops before exact convergence. Each invocation took less than a second in the recorded environment.

To supply more examples, pass a JSON array with the fields used in [cases.json](cases.json). Each `entries` list contains unique zero-based triples [row, column, nonzero value]. Supply integers or quoted rationals such as `"3/5"`. Matrix entries, right-hand sides, κ and ε use exact fractions. Dimensions and indices are integers. The solver assumes the input satisfies the mathematical hypotheses. It ignores the two checker fields `spectral_lower` and `expected_keep`.

For the checker, give a positive rational Δ in `spectral_lower` with Δ ≤ σₙ² and σₖ₊₁² ≤ κ²Δ. Such a rational certificate is available for these fixtures. In `expected_keep` give the increasing list of retained row indices, or null on a direct branch. Pass matching `--input` and `--results` paths to `verify.py`.

## Implementation and field accounting

[solver.py](solver.py) uses the following definitions.

* [Uniform.lean](../lean/KE01/Uniform.lean) specifies the control integers. Starting from ε, double until reaching n, giving m doublings. Increment c to the least integer at least κ. Set j = 6 + 3m and t = 2dcj.
* [Reference.lean](../lean/KE01/Reference.lean) chooses direct inversion if n ≤ 2dk. Otherwise [Select.lean](../lean/KE01/Select.lean) retains precisely the rows having at most 2dk rows of greater or equal squared norm. Tied groups that extend past the cutoff are dropped in full. The retained rows are packed in original index order to form G. The shift β is d times the largest omitted squared norm.
* For r retained rows the code accumulates GGᵀ on ordered pairs within each column support of G. This computes every matrix entry required by the core inverse of βI + GGᵀ. The zero-order inverse is the empty matrix.
* [Invert.lean](../lean/KE01/Invert.lean) specifies the inverse of a square matrix V. Form M = VᵀV by dense products. Starting with X = I, insert column q of M by setting z = X(Me_q − e_q), scaling row q of X by 1/(1+z_q), and subtracting the outer product of z with that scaled row from X. Return XVᵀ. A zero pivot or zero shift raises an error.
* [Kernel.lean](../lean/KE01/Kernel.lean) uses dual CG and the sparse correction β⁻¹(u − GᵀKG u) with K the core inverse. The loop runs all t iterations. Each CG quotient with zero denominator returns zero and reserves one division slot. The final recovery runs once.

The meter counts one scalar field slot for every addition, subtraction, multiplication or division. Reductions start at zero. The guarded count is included in the division count. Conversion of constants, indexing, allocation, comparisons, sorting, integer control and the independent audit are outside this charge. Python fraction sizes and wall time are separate from the field model.

For N input entries, w entries of G and p equal to the sum of squared column support sizes of G, the verifier compares the metered stage totals against

```text
I(s)        = 4s³ + s(4s² + 2s + 2)
direct      = I(n) + 2n²
setup       = 2N + 2 + 2p + r + I(r)
CG          = t(4N + 4w + 2r² + 14n + 2)
recovery    = 2N + 4w + 2r² + 2n
iterative   = setup + CG + recovery
```

[verify.py](verify.py) independently checks each of the four instruction counts. It verifies the `total` bound from [Reference.lean](../lean/KE01/Reference.lean), its upper bound 256d³j(k³+Nc), and the displayed theorem bound using the sufficient inequality charge ≤ 4608d³(k³+Nκ) on these small examples.

## Independent mathematical checks

The verifier computes the inertia of AᵀA − ΔI and AᵀA − κ²ΔI by exact rational congruences. The first matrix must have no negative eigenvalues and the second at most k positive ones. It evaluates the selection predicate directly, checks every successive mixed matrix times its updated inverse against the identity, and verifies the final inverse.

For iterative cases, independent elimination solves (βI + GᵀG)U = Aᵀ. The checker uses D = AU to test each search-direction product, conjugacy of active directions, residual orthogonality and the identity z = b − Dy. It verifies stationarity after convergence and x = Uy at the end. Finally, it evaluates the squared physical residual directly from A, x and b. Dense matrices used for these checks never supply a value to the solver.

## Recorded outcomes

| Case | Inverse order | Active / scheduled CG steps executed | Guarded divisions | Slots |
|---|---:|---:|---:|---:|
| Direct at n = 2dk | 4 | 0 / 0 | 0 | 584 |
| Direct with a zero diagonal entry | 3 | 0 / 0 | 0 | 258 |
| All rows tied, empty core | 0 | 1 / 84 | 166 | 8,440 |
| Complete upper tie group retained | 2 | 3 / 84 | 162 | 17,168 |
| Tie crossing the cutoff | 2 | 3 / 72 | 138 | 9,208 |
| Exactly 2dk retained rows | 8 | 7 / 216 | 418 | 85,326 |
| Two wide rows, column degree three | 12 | 6 / 324 | 636 | 257,284 |

The counted and formula charges agreed on all seven cases. All squared relative residuals were exactly zero. The iterative horizons here exceed n, so these runs chiefly test inverse construction, finite termination and the cost of stationary steps. Full outputs and counts are in [results.json](results.json) and [summary.csv](summary.csv).

## An eighth run stopped before convergence

[horizon.py](horizon.py) constructs the 291 by 291 matrix diag(97, 61, I + sS) where s = 1/4 and S is the lower shift on 289 coordinates. Since S has norm one, the trailing singular values lie in [3/4, 5/4]. Take d = k = κ = 2, ε = 1/3 and b equal to the first coordinate vector of the trailing block. The two spikes are retained, β = 17/8 and the schedule gives m = 10 and t = 288.

Number the trailing coordinates from zero. At step i the residual is (−s)ⁱeᵢ. The direction starts at e₀ and each new direction is the new residual plus s² times the previous direction. Consequently Aᵀ applied to the direction is (−s)ⁱeᵢ, by cancellation of every preceding coordinate. The dual product is (−s)ⁱ(eᵢ + s eᵢ₊₁)/β. The step length is β and the next residual is (−s)ⁱ⁺¹eᵢ₊₁. The program checks these identities during the run. The returned vector is the truncated geometric series on the first 288 trailing coordinates.

The physical relative residual was exactly 2⁻⁵⁷⁶. Both the metered and formula charges were 1,848,502 slots, with no guarded divisions. [horizon.json](horizon.json) records the result. These finite examples do not prove a uniform complexity estimate. The Python translation is separate from the Lean verification.
