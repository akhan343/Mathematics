# KE-01 verification and correspondence

30 December 2026. This is a proposed affirmative solution. The review was by AI agents. No repository maintainer or external human referee has endorsed it.

## What was proved

[KE01.quadratic_solver](lean/KE01/Main.lean) constructs the algorithm `sparseSolve` and establishes the following for **one and the same** adaptive fair-coin tree.

* Every output marked successful satisfies the relative physical residual.
* The probability of obtaining such a successful output is at least $99/100$.
* Every path, including one with a failed sketch, stays within
  $T=10^{84}13^{26}(1+\log(n\kappa_2(A)/\varepsilon))^{26}(N\kappa+k^2)$ charged operations. Every fair bit is included in the charges. The separate bound of $T$ bits is redundant and useful for inspection.

[KE01.KE_01](lean/KE01/Main.lean) converts a failure to a zero vector, and replaces the last term by $k^\omega$ for **every** real $\omega>2$. Even the constant and the logarithmic exponent are independent of $\omega$. There is no fast-multiplication hypothesis in either theorem. [Audit.target](VerifyTarget.lean) applies this theorem to the coordinates of an arbitrary nonsingular real matrix and reads back the norms and singular values using Mathlib. [The actual printed statements](logs/target.txt) are included.

The principal formalization concerns the algorithm of [Sections 2.2 and 2.3](doubling.tex). The [first proof](packed.tex) and [quadratic corollary](quadratic.tex) in the paper use different parameters and recurrences. The theorem with the exact same **problem hypotheses and conclusion** is checked using the variant. The first recurrence and the additional alternatives in later sections have differing degrees of formal coverage.

## Meaning of the objects

| Catalog data or condition | Lean object and check |
|---|---|
| Input matrix and indices | [Coordinates](lean/KE01/Kernel.lean) stores one finite set of column indices for each row and one real value for each member. Outside the set the entry is zero. The condition `hc` excludes stored zeros. [Coordinates.count](lean/KE01/CoordinateRate.lean) gives $N$. The catalog supplies actual nonzeros, so duplicate indices are unnecessary. |
| Any real nonsingular square matrix | `IsUnit c.mat.det` over the reals. The client's `sparse_support` and `encode_mat` cover every matrix. Encoding denotes its supplied data. No dense conversion is required to run the algorithm. |
| Ordered singular values | [sv](lean/KE01/Base.lean) uses `toEuclideanLin` and Mathlib singular values. The ranks $1,k+1,n$ have zero-based indices $0,k,n-1$. The last singular value is positive by `Power.sv_pos`. |
| Tail promise | The theorem uses the ratio itself. The bounds `hkn` and `hκ` are $k<n$ and $1\le\kappa$. Here $k$ is natural. Repeated or clustered values and a loose upper bound are allowed. |
| Right hand side and tolerance | Every real $b$, including zero. The hypotheses are exactly $0<\varepsilon<1/2$. The [residual equivalence](lean/KE01/CoordinateRate.lean) uses the square root of the sum of squares. The algorithm tests squares. |
| Random choices | [CoinTree](lean/KE01/PackedBits.lean) has only stops and blocks of independent unbiased bits. `decode_law` verifies the signed transform, zero-word masks and posterior probes. `coordinate_implements` transfers the full adaptive law. |
| Success | [Run.mass](lean/KE01/Randomized.lean) averages the indicator at leaves against the finite probability laws. `Safe` separately rules out erroneous marked answers, including on paths of probability zero. |
| Time | [Metered.Within](lean/KE01/Metered.lean) subtracts each node's charge from the available budget and quantifies over every child. No expectation, clipping of the tree to a success event or asymptotic oracle occurs. |
| Uniformity | `uniformConstant` is a fixed positive real. The logarithmic factor is a natural power 26. Only the proof uses $\kappa_2(A)$ and the outlier exponent. |

## Proof path

1. [Baseline](lean/KE01/Baseline.lean) and [its convergence proof](lean/KE01/BaselineProof.lean) implement the Holden branch $k\le\kappa$, including $k=0$ and dimension one. The residual-tested CG recurrence uses separate factors. The proof steps count is never evaluated by the algorithm.
2. [Clocks](lean/KE01/Clocks.lean) verifies maximum-magnitude normalization on stored entries and the multiplication-and-comparison loops for accuracy and degree. [Power](lean/KE01/Power.lean) bounds every reached scale using the certificate. The well-founded recursion measure `Input.limit` depends on spectral data only in the termination proof.
3. [FastEmbed](lean/KE01/FastEmbed.lean), [PowerCore](lean/KE01/PowerCore.lean) and [PackedTrial](lean/KE01/PackedTrial.lean) bound the filtered preconditioner. The good embedding subspace is fixed by the rounded input before each new draw. Overflow gives a zero map. The spectral frame is a proof object.
4. [Radix](lean/KE01/Radix.lean) verifies integer recovery by comparisons, the packing and unpacking identities, the packed matrix action and the two Walsh moments. [CoreSize](lean/KE01/CoreSize.lean) controls the small system on every draw.
5. [IdealInverse](lean/KE01/IdealInverse.lean) proves convergence of exact Newton–Schulz. [RoundedInverse](lean/KE01/RoundedInverse.lean) bounds both rounded products per step, every iterate, the inverse error and arithmetic cost. [QuadraticAction](lean/KE01/QuadraticAction.lean) controls the resulting nonlinear preconditioner on every operand.
6. [Doubling](lean/KE01/Doubling.lean) and [PackedSolve](lean/KE01/PackedSolve.lean) bound the recursive error map in the energy norm. [RobustPower](lean/KE01/RobustPower.lean) transfers the shifted test to a computable certificate. [PackedOuter](lean/KE01/PackedOuter.lean) handles advancement, the residual check, the summable risk and total work.
7. [QuadraticCost](lean/KE01/QuadraticCost.lean) and [QuadraticSolver](lean/KE01/QuadraticSolver.lean) discharge the entire preconditioner contract. The principal theorem has no assumption about correctness of a sketch, successful trial, convergence rate, small inverse, spectrum approximation, primitive price bound or external solver.

There is a secondary theorem [sparse_outlier_deflation](lean/KE01/Resolution.lean) using [arithmetic decision programs](lean/KE01/Arithmetic.lean) for the multiplication premise. The [schoolbook witness](lean/KE01/ArithmeticExample.lean) pays two field operations per triple. That interface counts only field gates in a supplied program. Its comparison convention and generation of programs are immaterial to the principal result.

## Arithmetic model and audit boundary

Each addition, subtraction, multiplication or guarded division on exact real scalars has unit cost. Comparisons and input indexing are allowed. Word length is unrestricted. The power-of-two registers are constructed using products or halvings. Integer recovery uses comparison, addition and subtraction. There is no integer-part, bit-mask, root, log or remainder oracle. A single packed operand can have length proportional to its width times the per-coordinate precision. Input entries themselves need no representability assumption.

`Work α` is a value paired with a natural charge. Kernel equations give their counts or conservative reserves, and Lean proves the resulting inequalities and the uniform budget. `CoinTree` separately enforces payment for every bit. The claim of machine checking concerns this formal specification. **Auditing whether these counts describe elementary operations is a semantic step.** A `Work` type alone cannot exclude arbitrary assignments of low prices. The final algorithm supplies concrete kernels, without an abstract priced solver. The project has no general lowering proof from Lean's denotational definitions to register instructions.

The implementation interpretation is as follows.

* Retain two orientations of the sparse input. Grouping coordinates uses linear index work. Zero tests after rounding discard vanished entries. A sparse multiply starts each sum at zero and uses two field operations per retained entry. The formal `encode` specification denotes the current support, which is already stored.
* Evaluate each local binding once and share it. In particular the setup charge in `assemble` includes forming the moments that feed `inverse`. There is one pair of moment extractions. The preconditioner closure stores the packed columns. Matrix fields of operator pairs are mathematical denotations. They need no storage or eager evaluation. Use the fast forward and adjoint routines.
* Reuse integer clocks, layout and selected index lists. Materialize the resulting trial decision and candidate once. Probability sums, verification of the cost field, and the recursion measure play no role in executing the solver. The arithmetic ledger covers guarded divisions and explicit reserves. An indexed implementation can include comparisons and ordinary indexing within a constant multiple of the arithmetic and bit bound. The exact displayed constant describes the formal ledger.
* No complexity claim is made for unfolding noncomputable definitions with an interpreter, enumerating the random tree, machine-word arithmetic, or finite-precision realizations.

The [separate review of the principal solver](docs/independent-audit.md) traces these conventions and recounts the operations. [A second analysis](docs/final-review.md) treats the alternative using multiplication programs and includes an independent Lean client. Earlier [packing](docs/packing-review.md), [filter](docs/filter-review.md), [cubic](docs/cubic-review.md), [metered](docs/metered-audit.md), [randomized](docs/randomized-audit.md), [chain](docs/chain-review.md), [extension](docs/extensions-review.md) and [initial](docs/semantics.md) reviews are snapshots of smaller claims. The scope statements and hashes in those snapshots describe the files at review time.

## Verification record

On 30 December 2026 a fresh **project** build in a separate temporary directory compiled the local modules from source with previously built pinned third-party dependencies. The run used Lean 4.37.0-rc1 on arm64 macOS. The separately run `lake env leanchecker --fresh --verbose KE01` replayed the imported declarations in an empty kernel environment. That is a check with Lean's kernel, not an unrelated proof assistant. No network-only bootstrap on a second operating system was tested.

| Evidence | What was checked |
|---|---|
| [Build](logs/clean-build.log) and [incremental build](logs/build.log) | `lake build` succeeded, 7,213 Lake jobs including dependencies |
| [Dependencies](logs/dependencies.txt) | Lean, Lake, ten pinned repositories with revisions and clean tracked files, hashes for every reachable local library module |
| [Audit](logs/axioms.txt) | `Lean.collectAxioms` for 4,976 project declarations across 128 modules, including generated and private declarations. Only `propext`, `Classical.choice`, `Quot.sound` allowed. The two principal theorems list exactly those three. |
| [Kernel replay](logs/kernel.txt) | Full `KE01` environment replay |
| [Target](logs/target.txt) and [earlier clients](logs/clients.txt) | Elaboration of the client equations and public signatures |
| [Numerical and exact checks](logs/replay.txt) | Independent diagnostics and saved-data checks. No experimental output enters a Lean proof. |

[Audit.lean](Audit.lean) rejects extra transitive axioms. [scripts/dependencies.py](scripts/dependencies.py) checks reachability, forbidden source tokens, toolchain and checkouts. The dependency inventory covers the imported proof graph. It does not purport to audit unrelated theorems elsewhere in the Mathlib or Tau Ceti repositories. The adapted ATLAS source is included in the project audit.

See [README](README.md) for commands and [the literature review](docs/literature.md) for prior work. All priority and submission claims remain subject to external review.
