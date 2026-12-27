# Review of the volume sampling bounds

On 2026-12-26 a separate GPT-6 agent working through OpenAI Codex reviewed
these arguments. The reviewer also contributed the strict transfer in
`AllRanks.lean`, `DualEquality.lean` and `experiments/volume_audit.py`.
No independent human review is implied.

**Finding.** The arguments establish the stated partial results for real
matrices. With $k=\min(r,n-r)$, the squared inverse bound is
$8k(n-k+3)/21$ for $k\ge3$ and improves to $4k(n-k+3)/11$ for $k\ge4$.
Neither result proves the conjectured bound $n$ in those dimensions.

## Correspondence and checks

- **Selection.** In `lewis.tex` and `sampling.tex`, the fourth moment
  normalization and covariance normalization are separate. Each invertible
  column change multiplies the product of two Gram determinants by its
  determinant to the fourth power. The deletion argument requires positivity
  on an interval. The stable generating polynomial for a restriction is
  used only when a positive mass remains. I checked these conditions against
  `Lewis`, `Merge`, `Pencil`, `Interlace`, `Delete`, `VolumeThree`, `Average`
  and `SampleSelection` in [lean/RA18](lean/RA18).
- **Cubic.** In `fourth.tex` and `relaxed.tex`, the cases $u=0$ and $x=1$
  avoid division by zero. The second estimate applies to the cubic with
  $3s^3(\det R)^2/4$ added. Only the original estimate is used for the
  mass $7/8$ conclusion. `RA18.seven_eighths` covers nonnegative weights
  in rank or corank three, including dependent data. Lean uses support
  compression and dimension reduction where the paper uses density.
- **Descent.** In `descent.tex`, `derivative4.tex` and `refinement.tex`,
  marking one index counts each $j$-set exactly $j$ times. Contracting
  a nonzero row leaves that row zero and allows its mass to be removed.
  The marked multipliers sum to $M_1$. The quartic estimate at $4d/3$
  has final upper bound $-37B/2700$. I checked `Cauchy`, `QR`, `Descent`,
  `SpectrumSum`, `FourthSupport`, `Derivative`, `Induct`, `Relaxed`,
  `DerivativeFour`, `Pressure` and `Refinement`.
- **Thresholds.** The original weak transfer did not record strict
  positivity. The new `weighted_budget_strict` and `refined_budget_strict`
  prove it for exactly $r$ rows, full column rank and strictly positive
  weights under the respective mass bounds after any $r-3$ deletions.
  The complementary argument uses weights below one, automatic here
  for the uniform weights. `t_sq_le_iff` identifies the optimal squared
  threshold with the universal inverse inequality, and `t_sq_le_n_iff`
  identifies the GTZ predicate. `t_complement`, `t_rank_three`,
  `t_all_ranks` and `t_refined` prove the scalar equality and bounds.
  The manuscript's compactness argument for a maximizing isometry is
  unnecessary for this infimum formulation.

## Exact reproduction

The [independent checker](experiments/volume_audit.py) uses the six
symmetric coordinates with Frobenius weights $(1,1,1,2,2,2)$. The operator
$K$ kills skew matrices. Polarizing the symmetric determinant and solving
the six contraction constraints verifies the operator square and shifted
trace symbolically. Exact grid interpolation checks each of the ten
Bernstein arrays against the scalar expressions. Midpoint subdivision
verifies 10,290 and 5,831 positive coefficients respectively. The cyclic
example gives $824101/1600000$ at $7/8$ and $-1352/3125$ at one.

I ran the following from the repository root with Lean 4.37.0-rc1 and
Python 3.15.2. The main theorem dependencies reported by Lean were
`propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build RA18.DualEquality
lake env lean gtz-selection/lean/RA18/DualEquality.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose RA18.DualEquality RA18.Refinement RA18.AllRanks RA18.SevenEighths
python3 -IB gtz-selection/experiments/volume_audit.py
python3 -IB gtz-selection/experiments/fourth.py
python3 -IB gtz-selection/experiments/fourth.py --relaxed
python3 -IB gtz-selection/experiments/interval_check.py
```

## Addendum on the shifted rank-three estimate

The later [shifted proof](shift.tex) uses the same residual operator as the relaxed estimate, with the full negative cubic coefficient. Restoring the cubic subtracts $\tfrac34s^3(\det C)^2$ on the objective side and $\tfrac34s^3(x-y)^3$ on the lower-bound side. Their difference adds $\tfrac34s^3((x-y)^3-(\det C)^2)$ to the residual. This preserves its sign. For $s=43/49$, the five arrays have 5, 1, 12, 10 and 2 boxes with 343 signs per box. The [Lean proof](lean/RA18/ShiftBernstein.lean) checks these directly. The second parametrization, with $m$ chosen before $L$, checks 40 and 55 boxes respectively. The certified lower bounds on the height and squared height minus radicand are $15560669/48189030400$ and $607435113797/1857746120713699328$. These are bounds on scalar polynomials. They cannot be read as a numerical improvement of the spectral coefficient without a separate transfer.

The [strict endpoint argument](lean/RA18/Shift.lean) needs positive weights and full rank at the compact minimizer below mass one. For the weak weighted theorem these restrictions are discharged by `Fourth.from_moments`. See [the combined arithmetic run](logs/exact.txt). The later high-rank argument has a [separate audit](AUDIT-LONG.md).

