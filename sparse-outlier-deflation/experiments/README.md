# KE-01 computational experiments

All files needed for offline replay after installing NumPy and SciPy are here.
The tests exercise mechanisms in the paper. A numerical pass is a measured
residual on one right-hand side. It provides no asymptotic or probability
guarantee. A failed binary64 run does not refute an exact-arithmetic theorem.

## Reproduction

Run from this directory. The recorded environment used CPython 3.15.2 on Apple
silicon. The exact checker uses the Python standard library alone. Leave Python
assertions enabled. The following commands keep the recorded results intact.

```sh
python3 -m venv /tmp/ke01-experiments
. /tmp/ke01-experiments/bin/activate
python -m pip install -r requirements.txt
shasum -a 256 -c data/SHA256SUMS
python verify.py
python exact.py --out /tmp/ke01-replay
python run.py --inputs data/inputs.npz --out /tmp/ke01-replay
python stack_test.py --out /tmp/ke01-replay
python verify.py --out /tmp/ke01-replay
```

On GNU systems, `sha256sum -c data/SHA256SUMS` also works. To regenerate the
matrices and right-hand sides, omit `--inputs` in the run command. This is how
the reported results were made. To regenerate the cache itself, use
`python freeze.py /tmp/inputs.npz`. Each scenario in the compressed NumPy file
has a metadata vector with k, right-hand-side convention, flat-tail label and
tolerance. The keys with suffixes `_p`, `_i`, `_a` and `_b` hold CSR row pointers,
column indices, values and the right-hand side, respectively. All matrix values
and right-hand sides use binary64. No Python objects are deserialized. Use
`python run.py --only localized_4 localized_32 --repeats 1 --out /tmp/ke01-small`
for two quick examples. The verifier expects the full suite.

The random generator is NumPy's default generator with base seed 20261229.
Case generators and method seeds are explicit in `cases.py` and `run.py`.
The method seeds are saved in each row of `results/runs.csv`. For matched
comparisons the same dimension and method use the same seed. The three timing
repetitions restart the same seed. They do not constitute three independent
experiments. Run time is the median wall time of the three runs, including
setup, instrumentation and the final explicit residual. Thread limits were set
to one in the process environment. Input construction, RNG initialization and
diagnostic decompositions are outside solver timing and costs. Wall times
vary. QR and SVD conventions, reduction order and BLAS implementation can also
change residuals and stopping iterations. In a separate one-repeat frozen-input
replay on this host, all 427 success flags, operation totals and iteration counts
matched. Seven residuals differed in floating point.

## Cases and sources

There are 84 distinct parameterized scenarios. Unless a name indicates a
different axis, the default block case has dimension 192, width four, eight
outliers from 128 down to 8, tail from 2 down to 1, and tolerance 1e-7. The
suite contains the following groups.

* Orthogonally transformed diagonal blocks prescribe the spectrum up to
  roundoff. A cyclic row permutation makes the general version nonsymmetric.
  The `size`, `width`, `outliers`, `tail`, `scale`, `gap`, `cluster` and `eps`
  groups vary dimension, number of nonzeros, outlier budget, tail width,
  overall condition, boundary separation, internal clustering and tolerance.
  A boundary tie is included. The shared default is `width_4`.
* The `general` and `spd` groups redistribute spikes across blocks. The
  `coherence` group independently varies the left and right bases on the same
  support and spectrum using normalized Hadamard blocks or an orthogonalization
  of a small perturbation of the identity. Coherences vary from 3 to almost 48.
  For a repeated boundary singular value the reported basis-dependent
  coherence uses the specific diagnostic SVD. The `rhs` group aligns the data
  with the largest, outlier, tail or smallest left singular subspaces.
* The `row`, `column`, `mixed` and `shear` groups use triangular spikes coupling
  to disjoint or overlapping supports and their transposes, including direct
  sums with large degrees on both sides. The `localized` series has dimension
  384, 768 nonzeros, 2-by-2 blocks, tail ratio 1.5 and overall ratio 2048.
* The `flat` groups have nominally unit tail. The `tail_1` case is also flat.
  Rounding the orthogonal factors can perturb equalities, so separate
  rational fixtures test actual exact shifts.
* Two raw [NIST Matrix Market](https://math.nist.gov/MatrixMarket/collections/hb.html)
  Harwell–Boeing matrices are included in their original gzip files.
  [BCSSTK01](https://math.nist.gov/MatrixMarket/data/Harwell-Boeing/bcsstruc1/bcsstk01.html),
  contributed by John Lewis at Boeing Computer Services, is a structural
  stiffness matrix. Its [coordinate file](https://math.nist.gov/pub/MatrixMarket2/Harwell-Boeing/bcsstruc1/bcsstk01.mtx.gz)
  expands to 400 nonzeros. [WEST0479](https://math.nist.gov/MatrixMarket/data/Harwell-Boeing/chemwest/west0479.html),
  contributed by Art Westerberg at the University of Pittsburgh, models a
  chemical engineering system. The [coordinate file](https://math.nist.gov/pub/MatrixMarket2/Harwell-Boeing/chemwest/west0479.mtx.gz)
  contains 1910 entries, of which 1888 are numerically nonzero. The distinct
  `_shift` cases add 0.2 times the largest absolute entry to every diagonal
  entry. Their results are separate from the raw benchmarks.

The file `results/cases.csv` reports measured spectral statistics, the gap
ratio, largest degrees, sums of squared degrees, and coherences of the top
k vectors on each side. Alignment is the norm of the projection of the unit
right-hand side on the top k left vectors. Symmetry and normality defects are
the Frobenius norms of A−Aᵀ and AᵀA−AAᵀ divided by the first and second
powers of the Frobenius norm of A, respectively. Empty ratios at k=0 or zero
shift are left blank. The SVD used here supplies no spectral information to
the tested solvers.

## Methods and stopping rules

All binary64 solvers re-evaluate the physical squared residual on every
iteration, or once per sweep for Kaczmarz, and make one final explicit check.
The Krylov cap is n steps, except for the small flat core, which is capped at
its rank. Iteration counts for Kaczmarz are row updates. A nonpositive
denominator or a detected nonfinite denominator in a CG step records a
breakdown. The paper's exact-arithmetic bounds do not prescribe these
finite-precision caps as a stability rule.

* `cgls` is the sparse recurrence of [Sidney Holden, Theorem 2.1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ke01-2026-09-12/report.tex).
* `peel` tests powers of two for d, starting at one. Each pass takes all
  remaining columns of degree at most d, then all remaining rows of degree
  at most d, transposing this second layer. Empty layers are omitted. The
  trial length limit is twice the binary length of 2n. The selection keeps
  a positive row if at most 2dk rows in that layer have at least its squared
  norm. Omitting selected all-zero rows leaves the approximation unchanged.
  The shift is d times the layer count times the sum of the largest discarded
  row energies, with zero used for an empty remainder. If the retained
  approximation is L = FG and T = FᵀF, the implementation factors
  βI + TGGᵀ once. It applies the Woodbury formula using ordinary LU solves.
  Dual CG tracks the primal iterate incrementally. A zero shift triggers a
  dense direct solve and an empty core gives a scalar preconditioner.
* `range` uses a dense sign test matrix with min(n,k+3) columns, projects it by
  Aᵀ and applies one extra power iteration, orthonormalizing at every stage by
  two-pass modified Gram–Schmidt. This is a randomized range-finding comparator
  in the style of [Halko, Martinsson and Tropp](https://arxiv.org/abs/0909.4061).
  On the resulting basis Y it inverts (AY)ᵀAY and scales the orthogonal
  complement by the inverse upper median m of the squared row norms.
* `ridge` uses a two-level recursive ridge preconditioner inspired by the
  row sampling and terminal Woodbury solve of
  [Liu, Nguyen, Peng and Yang](https://yangpliu.github.io/pdf/faster-solvers-sparse-spectral-outliers.pdf).
  At shifts 4m and 16m it uses independent row inclusion probabilities equal
  to twice squared row norm divided by shift, clipped at one, with inverse
  square-root weights. These are crude ridge-score upper bounds. The upper
  system is solved by Woodbury and the lower one by four fixed preconditioned
  Richardson steps with damping 1/4. This is a small heuristic comparator.
  It does not implement the cited paper's accuracy, probability or bit bounds.
* `kaczmarz` samples with replacement proportionally to squared row norms,
  as in [Strohmer and Vershynin](https://arxiv.org/abs/math/0702226), for
  at most 40 sweeps of n updates. This budget can be very short for large
  Frobenius condition numbers.
* `holden_spd` and `holden_gram` implement the sparse Nyström, Schur pivot
  selection and preconditioned core solve of Holden's Theorem 4.1 and
  Corollary 5.1 on the nominally flat fixtures. They use the known shift 1
  and four sign bands of width 2k with one entry per coordinate per band.
  The second Gram is divided by four. The floating pivot rule stops below
  1e-12 times the initial largest diagonal or at rank k. These are small
  experimental sketches. The exact checker separately recovers unknown shifts.

## Cost accounting

The ledger in `methods.py` counts explicitly specified classical field
operations. It is independent of how LAPACK blocks its LU or whether hardware
fuses multiply-adds. It counts reductions from a zero accumulator. Each
dense dot of length m costs 2m, a sparse matvec costs twice the number of
stored entries, and a sparse product XY costs twice the sum over j of
(column j count in X) times (row j count in Y). Dense products use twice
the product of the three dimensions. An axpy costs two operations per
coordinate, scaling one. Pivoted LU at order r is charged the sum of
j+2j² for j from 0 to r−1 and each solve costs 2r²−r. The ledger includes
Gram assembly, diagonal additions, sample scaling, sketch products, core
factorizations, residual checks and termination threshold formation.
Roots and random variates are tallied separately. The random count is
variates, not bits. No charge is made for sign changes, comparisons, moving
data, indexing, sorting or integer bookkeeping in this field-operation
ledger. The measured wall time includes those implementation costs. The
modeled counts should not be read as machine instructions or as measurements
of fast matrix multiplication.

The verifier independently reconstructs all 168 deterministic CGLS and peel
costs from support sizes and exit routes. It also checks the spectral error
and shift bounds on all instances, applies the inverse equation to an
independent probe on 60 positive-shift examples with estimated condition
below 10000, and reproduces the rational output. Its report is in
`results/verification.txt`.

## Additional tests and observations

The independent `exact.py` uses Python fractions, explicit field-operation
counters, and zero-skipping dot products. It checks 22 dual solves, 22
normal-equation CG solves and 12 flat-tail solves, all with exact residual
zero. The latter recover the common shift by Faddeev–LeVerrier and repeated
polynomial gcd with the derivative, following Holden's high-multiplicity
argument. They use exact Schur pivots and a fixed seeded sparse sign fixture.
No retry is used. The counters include the final residual test and omit a
separate dense inverse cross-check. The deliberately small rational kernels
use ordinary Gauss–Jordan elimination and dense lists. They validate algebra
and do not implement the claimed asymptotic cost.

The separate `stack_test.py` checks two adjacent levels with v = R times
the squared first tail singular value and u = v/4. It masks the terminal
matrix by the rule in the paper, uses direct dense ridge scores at each
shift and samples columns of the stacked row samples at u. It records the
smallest and largest generalized eigenvalues for both shifted row sketches,
the common column sketch, and the transferred primal pair. The premise flag
requires all three sample comparisons to fall within [1/2,3/2] up to 1e-10.
The reported distortion is the larger of the top primal ratio and the
reciprocal of the bottom one. There are seven inputs, eight seeds per rate,
and three rates h. The probabilities clip h times the score to [1e-20,1].
The three premise pass counts were 0, 48 and 56 out of 56 at h = 1, 4 and
16. The worst observed distortion among passing trials was below 1.497.
The sampling ledger charges dense direct score formation and sampling.
The choice of shifts from diagnostic singular values and the eigenvalue
checks are outside that ledger. This component test omits the recursive score
estimator, probability rounding, outer scale search and full solve.

In `results/summary.csv` the pass counts on the 84 general scenarios were
78 for CGLS, 80 for peeling, 81 for range deflation, 80 for recursive ridge
and 3 for Kaczmarz. Medians include failures and methods have different caps.
The flat variants passed all five Gram and two SPD tests. The 80 successful
peeling cases include 17 direct solves. The unshifted public benchmarks
reached the step cap, and the two largest scale cases caused breakdowns.
On the localized series, raising k from 4 to 32 lowered the peel iterations
from 13 to 11 but raised setup from 13,277 to 5,587,909 modeled operations.
This is why timing, iteration count, preprocessing and total work are
reported separately in `results/runs.csv`.
