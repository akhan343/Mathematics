# Small multi-level checks for KE-01

These tests exercise the stacked row and column chain in [chain.tex](../chain.tex). They complement [the one-edge experiment](../experiments/stack_test.py). They test specific instances and do not establish an asymptotic work bound, a success probability or a Lean theorem.

## Reproduction

Run from this directory. The recorded environment was CPython 3.15.2, NumPy 2.5.5 and SciPy 1.18.1 on Apple silicon. Keep Python assertions enabled. The first command checks the deposited results with the standard library alone.

```sh
python3 verify_results.py
python3 -m venv /tmp/ke01-chain-env
. /tmp/ke01-chain-env/bin/activate
python -m pip install -r ../experiments/requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python -B rational_chain.py
python check.py --out /tmp/ke01-chain-replay
python verify_results.py --out /tmp/ke01-chain-replay
```

The output defaults to `results/`. Every fixture and seed appears in `check.py`. A different BLAS, floating-point implementation or QR sign convention can change the generated arrays, accepted draws or stress-case failures. The deposited witnesses preserve the specific inputs checked here.

## Exact checks

* `rational_chain.py` fixes a nonsymmetric, nonnormal 5 by 5 rational matrix, two transfer edges, and three weighted restrictions of sizes 5, 4 and 3. It checks the spectral promise, row and stacked-column inequalities, every preconditioning interval, every switched inverse, and the final all-right-hand-sides energy bound by rational elimination. It applies six Woodbury switches, seven degree-two polynomials and one terminal inverse. The final energy error is below 1/5. The example right-hand side has relative residual approximately 0.11704755. The samples and small test intervals are specified by hand. No sampling law or scale search is invoked here.
* The beginning of `check.py` compares the implemented recurrence against the exact identity
  `I - QG = T_m(w(ZG))/T_m(w(0))` for a noncommuting pair and degrees 1 through 12. It also checks equal endpoints, rectangular Woodbury in both directions, all 32 sign probes for a 3 by 2 matrix including the fourth moment, and all eight outcomes of three weighted row decisions.
* `verify_results.py` uses standard-library integers and fractions to audit the binary64 inputs and accepted outputs in `results/witnesses.json`. It reads a decimal through the original binary64 value before converting to a rational. It reconstructs the original sparse matrix and checks a proposed lower bound `d` for the smallest squared singular value by inertia of `H - dI`, with `H = AᵀA`. At most k positive eigenvalues of `H - κ²dI` certify the tail promise. The checker clears denominators and counts signs of the ratios of successive fraction-free pivots. A zero pivot stops the check. No such pivot occurred.
* For all fixtures the same checker reconstructs the terminal mask from exact coordinate counts and row energies. At `u = R κ²d` it checks `‖A - A′‖² < 2u` and both factor-five shifted Gram inequalities. At larger shifts the inequalities persist. For accepted outputs it checks every saved Rayleigh decision, the final scale bracket and `‖Ax - b‖² ≤ 10⁻¹² ‖b‖²` against the original input. These are exact checks of the saved values. The checker also checks the CSV dimensions, recorded bounds, shift sequence and selected counts. It does not reconstruct the floating-point trajectory from those rounded logs.

## Numerical chain

The nine ordinary runs all begin at trial zero. They use n = 24 or 40 and k = 1 or 2. The fixtures include localized spikes, row and column stars, mixed supports, a dense pair of independently rotated bases, a prescribed tie at the outlier boundary before floating-point rounding, and a scaled rank-one perturbation. The five targeted stress tests jump to the first trial with `s < a/4` by a diagnostic SVD. For all runs the supplied tail bound is the next dyadic upper bound computed from the fixture SVD. The SVD also supplies the masked-tail diagnostics.

The code materializes the linear maps and shifted Gram matrices in binary64. It descends by factors of four from the terminal starting shift. Row probes use the already constructed higher-shift map, refined for the mask when needed. For a row stack D, column probes first refine for `DᵀD + vI`, switch to the dual side, then refine for `DDᵀ + vI`. Both sketches use fresh signs in `X Q [Xᵀ, √v I]z`, a median of three blocks of 256 squared probes, the rounded probability `2 h (v/u) e + n⁻¹⁰` capped at one, and exact binary decisions for powers of 1/4. Direct solves at both shifts are used only for diagnostics. With a relative numerical allowance of 10⁻⁶, each p is checked against the lower bound min(1, h τ(u)) and the upper bound 16 h (v/u) τ(v) + 4 n⁻¹⁰.

Every edge uses the same weighted column restriction for both row sets. It switches with the higher compressed matrix, refines for the common-column dual, switches with the transpose of the restricted higher rows, and refines at the lower shift. Two more switches with refinements give the raw solver. The error for an inverse Q of G is measured by `‖LᵀQL - I‖₂`, with `G = LLᵀ`. For a polynomial preconditioned by `Z = LLᵀ`, the independent reference diagonalizes `LᵀGL` and evaluates scalar Chebyshev functions using cosine and hyperbolic cosine. The implementation itself multiplies in the order `Z(G r)`. Both the unsymmetrized error and skew are monitored before averaging a map with its transpose.

Practical changes from the theoretical schedule include the following.

* The ladder is 1, 4, 16, optionally 64. The unequal case uses 1, 4, 64 to exercise an adjacent ratio of 16. The ordinary multiplier h is 4. The code does not apply the large theoretical size caps. One targeted test caps the draw at a single row or column.
* The polynomial intervals are fixed as [1/(8g), 8] for an edge of ratio g, with g = 1 for equal-shift steps, and [1/(2g), 2] for the power and final refinements. The latter use g = λ₀/s and g = 1 + λ₀/s, respectively. Degrees target 10⁻¹⁰ in the scalar bound and use the ceiling of `log(2/θ)/acosh(w(0))`. The numerical rejection threshold for polynomial errors and reference disagreement is 10⁻⁶. A switch must have error at most 1/4. The power test uses up to three sign starts of 10L steps, normalizing each iterate by its maximum absolute coordinate. The relative residual tolerance is 10⁻⁶.
* Diagnostic score, order, interval and inverse-error failures stop the test path. These extra checks can require dense eigensolves. They do not substitute for probability estimates in the paper. There is no retry after a rejected run. The small-h column rejection was chosen after exploring seeds 113 through 120 and several h values to exercise that path.

## Recorded outcomes

| Quantity | All 14 paths | Nine accepted paths |
|---|---:|---:|
| Row or column sketches | 1,258 | 1,194 |
| Completed levels including terminal descent | 626 | 597 |
| Completed interior edges | 239 | 238 |
| Polynomial calls | 2,773 | 2,638 |
| Sum of polynomial degrees | 288,334 | 275,414 |
| Woodbury switches | 2,359 | 2,267 |
| Probe vectors | 966,144 | 916,992 |
| Power iterations | 54,920 | 54,920 |
| Positive Rayleigh certificates | 102 | 102 |

Among accepted runs, the largest relative residual checked against the original coordinates was about 5.20 × 10⁻⁹. The maximum primal and dual distortion factors were about 1.222 and 1.119. Compressed and raw inverse errors at completed levels stayed below 4.30 × 10⁻¹⁰. Intermediate polynomial errors reached 1.51 × 10⁻⁸ in the scaled case, above the design target.

The two low-sampling tests violated the upper order bound 1.5, with a row value of 1.919 and a stacked-column value of 1.677. The one-row cap rejected a draw. At perturbation scale 2²⁰ a polynomial error reached 3.38 × 10⁻⁶. At 2³² a floating-point generalized eigensolve failed while checking the mask. The exact checker still certified the input promise and mask for both scaled cases. None of these failures disproves the proposed exact-arithmetic algorithm.

## Files and count convention

* `runs.csv` gives shifts, mask statistics, final status, residual, error extrema and per-run counts. `mask_error` divides the squared discarded operator norm by `2R σ²`. `mask_mass` divides the masked tail Frobenius norm squared by `3kR σ²`, with `σ = σ_{k+1}`.
* `samples.csv` records the ratio of estimated to direct positive scores, generalized eigenvalue extremes, dimensions and weighted draws. Empty-dimensional comparisons use the neutral value one. `suffixes.csv` records compressed sizes, nonzero counts, edge distortions and errors at each completed level.
* `dots` counts instrumented dense products. `dot_ops` assigns `r c max(2d - 1, 0)` operations to an r by d times d by c product. `other_ops` counts the indicated array arithmetic in the recurrence, shifts, switches, symmetrization, sampling, Gauss-Jordan inversion and residual tests. The recurrence charges seven array operations and five scalar operations per update. Gauss-Jordan charges `2m + 4m(m-1)` per pivot on an augmented m by 2m array. The combined counts across paths were 58,975,059,587 product operations and 2,346,973,845 other charged operations.
* `sign_bits` and `bernoulli_bits` count requested binary variates. This partial ledger excludes setup, mask construction, diagnostic factorization and eigensolves, scalar scheduling, probability rounding, comparisons and random-generator internals. Dense materialization and reuse change the work substantially. These counts describe this test harness only.

The per-level count columns in `suffixes.csv` include sketching, construction and conversion back to the raw inverse at the current shift. They omit work outside completed levels, including power tests. For the size statistic W each stacked row and each common sampled column counts once. Add one, both compressed nonzero counts, and the square of the terminal column count at a terminal step. This statistic is recorded independently of dense test costs.

### Replaying the targeted seed search

The following optional search reproduces the small-h exploration behind the column rejection. It stops at the first such rejection per fixture and multiplier. Its counts are excluded from the table.

```sh
python -B - <<'PY'
from check import fixtures, Run
for index in (4, 5, 3):
    for h in (.25, .5, 1.):
        A = list(fixtures())[index][1]
        for seed in range(113, 121):
            draws = []
            row = Run('search', A, 1, h, seed, False, None, draws, []).run()
            if row['status'] == 'col-sandwich':
                print(index, h, seed, draws[-1])
                break
PY
```
