# Audit of the fixed-rank decision and dimension transfer

This separate AI review found no discrepancy affecting the conclusions in
`aspect.tex`, `seven_height.tex` or `cutoff.tex`. The reviewer had also
implemented `Penalty.lean` and `GridTest.lean`. The Python checks below were
written afresh. No human verification is claimed.

## Scope of the Lean results

* In `aspect.tex`, duplication preserves the spectral comparison because
  two copies of one original label make a square selection singular.
  Doubling adds the old total to one coordinate of the rank–corank pair.
  The reachable pairs cover both ends of the interval by complementation.
  `Aspect.universal` uses the stated loss with $D_r+1$.
  `Aspect.eventually_uniform` and `Aspect.any_sequence` express the limit
  through real comparisons, including the case of no finite upper bound.
* The positive-part argument of `seven_height.tex` is conventional.
  The box inequalities bound the maximizers, and fixing the active signs
  along a subsequence permits polynomial stationarity. A term still needing
  reduction after $T$ replacements would have total degree at most
  $l(d-1)+1-2T=d-2$, a contradiction.
  `Height.height` defines its $H$. The transfer in `Height.lean` requires
  `HasPolynomial r H`. The proof with this particular $H$ and the
  $217^M H$ denominator remains on paper.
* The unit-probe construction in `cutoff.tex` supplies the hypothesis
  unconditionally for $H_*$ via `Height.bounded_polynomial`. At rank
  three the two variable bounds are 24 and 105 respectively. The latter
  uses bounds of 50 equations, growth factor 8,496,603 and 1,262 reduction
  steps. The constant monomial prevents a zero eigenvector. Removing the
  lowest power of the parameter before taking the limit preserves a
  nonzero polynomial. `Height.wave_margin` uses $200^{M_*+1}H_*$.
* `Grid.sparseTest` accepts a failing certificate. `Height.decision`
  negates this Boolean. All injections are included, and reordering
  selected rows preserves their energy. The bound on distinct rows
  survives normalization and consistent rounding. In `Dichotomy.lean`,
  `Aspect.propagate` assumes a failure, and the ordinary grid test drops
  the bound on distinct rows. At the threshold the
  strict inequality follows from $q+1>2H$, even at equality in separation.

The existing Lake traces for the audited principal declarations report
only `propext`, `Classical.choice` and `Quot.sound`. This audit did not run the
full decision procedure. The universal conjecture remains unresolved here.

## Exact replay

From this directory run `python3 -IB experiments/aspect_audit.py`.
The standard-library script reconstructed both parameter lists, covered
128,954 nonvacuous dyadic dimension tuples, checked 1,152 conditional
threshold cases and compared direct energies with integer Gram tests
on 3,360 injections. Its two grid examples deliberately have successful
selections. These checks exercise the formulas without assuming any
actual failure or materializing either enormous cutoff.

## Equal row lengths

The proof in [Flat](lean/RA18/Flat.lean) uses exact row replication and orthogonal complementation. Normalizing full-rank rational data gives rational projection entries. There is no requirement that the normalized frame have rational entries. For the second replication, the selected sum uses one copy of each source label, since any repeated-label selection is singular. The comparison multiplies by the *minimum* copy count. The final limit uses closedness for the original fixed frame, with no need to choose a common basis in advance.

The [independent rational program](experiments/flat_transfer.py) uses only Gram projections. For five transfer examples it checks the principal inequalities at four exact thresholds, with multiplicities accounting for every distinct-label set. In three small examples it also enumerates all subsets of the expanded frame. In three paired examples it checks every set at three thresholds. When labels repeat, subtracting the threshold acts on the diagonal of the selected matrix, indexed by **positions**. The independent check caught and corrected an earlier implementation that shifted every entry between two copies of the same label. The corrected [output](logs/flat-transfer.txt) includes singular subsets and exact ties.

The [isotropic corollary](lean/RA18/Isotropic.lean) quantifies over every positive dimension. Trace gives the sum of the weights. Compression preserves the identity matrix and all retained unit vectors, and positive definiteness of the target enforces a full set of distinct labels.

