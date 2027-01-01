# Positive stability of P²-matrices through order six

**Partial resolution of [MF-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-31/README.md).** Every real P²-matrix of order at most six is positively stable. In particular this settles the requested fifth order. The unrestricted case is open in this work. Every example of instability in this repository concerns a different hypothesis or an operation on the input.

[Paper](stability.pdf) · [LaTeX](stability.tex) · [Lean](lean/MF31.lean) · [Through-six review](reviews/through-six.md) · [Semantic review](reviews/semantic.md) · [Axiom log](logs/axioms.txt) · [Research log](RESEARCH.md) · [Literature](LITERATURE.md) · [Lean library search](LIBRARIES.md)

The question of [Hershkowitz and Keller, Question 6.2, p. 122](https://u.math.biu.ac.il/~nkeller/P-matrices.pdf#page=18) uses strict positivity of every nonempty principal minor of A and of the full ordinary product A times A. Positive stability requires every complex eigenvalue to be in the open right half-plane.

## Argument and formal results

Let N count eigenvalues of A with nonpositive real part, with algebraic multiplicity. The two coefficient tests alone give 3N < 2n for n > 0, using a log-modulus integral on three rays. The individual minors enter a different argument. They give coordinate sign agreement for each pair among x, Ax, A²x. Their median and a parity computation on a subdivided box imply that N is divisible by four. Thus a counterexample would require N = 4k and n > 6k for some positive integer k. Every single principal deletion would retain this count.

The declarations below use namespace `MF31`. The [definitions](lean/MF31/Defs.lean) include the universal target `Conjecture`. It has no proof or refutation in this project.

| Claim | Main declarations |
|---|---|
| All orders through six, with no extra matrix assumptions | [stability_through_six, stability_five, stability_six](lean/MF31/ThroughSix.lean) |
| Independent low-order arguments | [stability_four](lean/MF31/Four.lean), [five_by_cubic](lean/MF31.lean), [Five.dichotomyQ](lean/MF31/FiveGap.lean), [Circ.stable_circulant_five](lean/MF31/CircCert.lean) |
| Sharp angular count for Q² | [Angular.matrix_Q_count](lean/MF31/RootCount.lean), [Angular.Sharp.family](lean/MF31/AngularSharp.lean) |
| Parity and restrictions at order seven | [Cube.four_dvd_badCount](lean/MF31/PairPeel.lean), [obstruction, seven_constraints](lean/MF31/Seven.lean) |
| Counts for deletions, mixtures and the derivative | [count_delete, count_mix](lean/MF31/CountDelete.lean), [count_derivative](lean/MF31/Derivative.lean) |
| Local deletion and all upper or lower Hessenberg orders | [stable_iff_delete_local, stable_stair_aux, stable_hessenberg](lean/MF31/Hessenberg.lean) |
| Positive scaling of one row and certain diagonal additions | [count_row](lean/MF31/CountRow.lean), [stable_iff_row](lean/MF31/Row.lean) |
| Sharp sectors for rank-two changes to a real scalar matrix, stability through rank three | [sector_single, sector_double](lean/MF31/Obstruction.lean), [Sharp](lean/MF31/Sharp.lean), [stability_rank_three](lean/MF31/RankThree.lean) |
| Disjoint supports, involutions, commuting families with at most six joint orbits | [IsP2.of_intertwining, stability_involution](lean/MF31/Symmetry.lean), [stability_commuting_involutions](lean/MF31/SymmetryFamily.lean) |
| Rigidity of P cube roots of I, sector for A³−I+c(A²−A)=0 under P² | [opposed_cube, cube_rigidity](lean/MF31/CubeRoot.lean), [cubic_sector](lean/MF31/CubicSector.lean) |
| Limits of diagonal scaling and iterated deletion | [d_small](lean/MF31/Dsmall.lean), [failure_D](lean/MF31/Scaling.lean), [two_delete](lean/MF31/TwoDelete.lean), [two increasing or decreasing multipliers](lean/MF31/TwoIncreasing.lean) |
| Failed tests for shifts, row changes, mixed resolvents and the Cayley transform | [Shift](lean/MF31/Shift.lean), [RowExample](lean/MF31/RowExample.lean), [TwoRows](lean/MF31/TwoRows.lean), [Mixed](lean/MF31/Mixed.lean), [Transform](lean/MF31/Transform.lean) |

[Direct.lean](Direct.lean) translates the conditions into determinants indexed by arbitrary nonempty finite subsets and a nonzero right eigenvector. Each product entry sums over **all** ambient indices. It proves equivalence to the universal question and derives `direct_through_six` with the dimension bound. Background discussion, literature assessments, numerical optimization and priority are outside the formalization. The least order of the two-deletion example follows in the text from inheritance of P and the order-two case.

## Order seven and further results

For order seven, [SevenTrace](lean/MF31/SevenTrace.lean) proves stability equivalent to e₃ ≤ e₁e₂ and also to cos²(π/7) tr(A) tr(A⁻¹) ≥ 1. In the stable case tr(A) tr(A⁻¹) > 7. [SevenCubic](lean/MF31/SevenCubic.lean) proves stability for every order-seven input annihilated by a real monic cubic. The general case at seven remains open here.

[Correction](lean/MF31/Correction.lean) extends divisibility by four to a rank-one correction of the square. [Support](lean/MF31/Support.lean) proves an inequality for principal inverses. [ComplexQ](lean/MF31/ComplexQ.lean) concerns a separate similarity question. EightAlgebra is an auxiliary scalar lemma only. The independent semantic review covers the original 101-module snapshot including all through-six claims. Later files are listed separately in its addendum.

## Reproduction

Start at the root of this standalone project, including after unpacking the archive. Install Git and Lean's elan toolchain manager. The toolchain file selects Lean 4.37.0-rc1. Lake uses the checked-in manifest for all ten Git packages. Allow network access for the first installation and dependency fetch. The commands require no parent repository. Avoid updating the lock file.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Direct.lean
python3 checks/deps.py
```

The mathlib cache shortens a build. A source build can start directly with `lake build`. The [fresh kernel replay](logs/kernel.txt) passed for an earlier 28-module snapshot. The final 122-module version passed Lake, the direct check, verify.sh and the all-declarations axiom audit. To repeat it including the imports, run `lake env leanchecker --fresh --verbose MF31`. This can be substantially slower than building with a cache.

For the standard verification scripts and the full build in one run, use a virtual environment. The recorded run used Python 3.15.2, macOS arm64 and the versions in [requirements.txt](requirements.txt).

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
sh verify.sh
```

Keep Python assertions enabled. The exact permutation program, arc comparisons and literature calculations need only the standard library. The independent replay reads the matrices from Lean and uses SymPy. The 90-digit diagnostics use mpmath. None is a trusted proof input.

```sh
python3 checks/exact.py
python3 checks/replay.py
python3 checks/arcs.py
python3 checks/precision.py
python3 checks/integrity.py
python3 check_literature.py
```

The generated [Examples.lean](lean/MF31/Examples.lean) is included as source in the package. To regenerate it, run `python3 checks/generate.py` from this directory, then rebuild and audit. The emitter writes explicit ordinary products, all subset cases, proofs of coverage and determinant reductions. Lean checks the generated propositions independently of the emitter.

To rerun the full numerical exploration use `sh discovery/run.sh` with a C++17 compiler and the Python environment active. This writes a local shared library and puts fresh results in `rerun/`. See [RESEARCH.md](RESEARCH.md) for parameters, negative results and limitations. For the manuscript use pdfLaTeX with amsart, Latin Modern, mathtools, booktabs, geometry, hyperref, xcolor and microtype. The recorded build used TeX Live 2026.

```sh
pdflatex -halt-on-error stability.tex
pdflatex -halt-on-error stability.tex
pdflatex -halt-on-error stability.tex
python3 checks/package.py
python3 checks/distcheck.py
```

Run the archive checks from the full distribution. The packager creates the full source ZIP and both submission ZIPs. It excludes build trees, binaries and previous archives. It can be run after verification. A public release still needs human authorship and license decisions.

## Verification record and attribution

* [Final project build](logs/build.txt), [earlier 28-module standalone replay](logs/standalone.txt), [dependency inventory](logs/dependencies.txt), [axiom audit](logs/axioms.txt) and [direct statement check](logs/direct.txt). The extracted project was tested with cached packages at the pinned commits. A download into an empty toolchain and package cache was not tested.
* [Audit.lean](Audit.lean) traverses the dependencies of every declaration in all imported MF31 modules, including private and generated declarations. It fails on any axiom other than `propext`, `Classical.choice` or `Quot.sound`. Standard Lean kernel and library correctness assumptions apply. [Direct.lean](Direct.lean) separately prints its theorem dependencies. No external numeric result, compiler evaluation axiom or new problem axiom is assumed.
* [Order-four review and correction](reviews/fourcheck.md) and [semantic review with source hashes](reviews/semantic.md). The reviewers were separate AI agents. External human review is pending.
* [Homotopy.lean](lean/MF31/Homotopy.lean) incorporates a reduced, attributed MIT-licensed excerpt of [Anders Houlberg's FOWTCert](https://github.com/joangorting/ainders-fowt-rosco-stability-cert/blob/dcc20315ecce6d564c86b578cd337bc444e93bef/lean/FOWTCert/HurwitzRouth.lean). Its copyright and permission notice are retained. Tau Ceti supplies principal minors and mathlib supplies the underlying matrix, polynomial and analysis APIs. See [LIBRARIES.md](LIBRARIES.md) for the dependency search.
* GPT-6 through OpenAI Codex generated this work with the research question supplied by the requester. The [issue draft](submission/issue.md) and [Hexagon metadata](submission/hexagon.md) are included for reference.
