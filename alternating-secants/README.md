# Secant dimensions of Grassmannians

**Research preprint and Lean 4 project · December 29, 2026**

[Paper](secants.pdf) · [TeX](secants.tex) · [Geometric definitions](lean/TR31/Geometry.lean) · [Main theorem](lean/TR31/Resolution.lean) · [Semantic audit](REPORT.md) · [Research log](RESEARCH.md)

We give an affirmative answer to [TR-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-31/README.md), [Conjecture 4.1 of Baur, Draisma and de Graaf](https://doi.org/10.1080/10586458.2007.10128997). This is a proposed solution awaiting independent review.

Let $Y_s$ be the Zariski closure of sums of $s$ decomposable complex $p$-vectors in vector dimension $N$. For **all** integers $p\ge3$, $N\ge2p$, $s\ge1$, its affine dimension is

$$\min\left\{\binom Np,\ s\big(p(N-p)+1\big)\right\}$$

with exactly the following exceptions.

| Exterior degree $p$ | Vector dimension $N$ | Summands $s$ | Expected | Actual |
|---:|---:|---:|---:|---:|
| 3 | 7 | 3 | 35 | 34 |
| 4 | 8 | 3 | 51 | 50 |
| 4 | 8 | 4 | 68 | 64 |
| 3 | 9 | 4 | 76 | 74 |

## Verification result

The [standalone Lake build](logs/clean-build.log) and [working build](logs/build.log) both passed. [The printed theorem and definitions](logs/statements.log) and [semantic audit](REPORT.md) identify the target. The proof has no hypothesis supplying an unverified rank, certificate, genericity condition or geometric result.

| Audit | Result |
|---|---|
| [Project declarations](logs/axioms.log) | 78,548 declarations in 997 modules |
| [Transitive dependencies of the main theorem](logs/dependencies.log) | 118,964 declarations, 2,275,950 edges |
| Allowed and observed axioms | `propext`, `Classical.choice`, `Quot.sound` |
| [Second run of the checks](logs/reproduction.log) | Successful, with identical declaration, reachability and adjacency tables |

The build used fresh project outputs and a local cache of the [pinned external packages](logs/packages.log). The standalone build was staged by module to manage memory. The working copy reused some of those verified outputs. [Nanoda](notes/checking.md) independently checked selected proof groups. The full classification was verified by Lean. There has been no independent human peer review.

## Where to start

* [Geometry](lean/TR31/Geometry.lean) uses Mathlib exterior products and the Krull dimension of the coordinate ring. [Propagation](lean/TR31/Propagation.lean) identifies this dimension with the generic Jacobian rank and reduces each ordinary format to two critical counts. [Exceptions](lean/TR31/Exceptions.lean) gives both bounds at the exceptional formats. The rank upper bounds matter here because even an exhaustive collection of unsuccessful trials at prescribed points could miss a higher rank elsewhere.
* [DegreeThree](lean/TR31/DegreeThree.lean) joins nine progressions. The [cubic construction](graphs.tex) reduces the residual interpolation problems to smaller ones with changing cut widths. The code checks 2,857 finite tests and nine initial minors.
* The [large-format argument](large.tex) uses a known defect constructively. Three four-planes in dimension eight give one linear relation. Perturbing the planes transfers one direction across a hyperplane split. This corrects the integer remainder left by the usual split. Another cut supplies simple vectors that can fill the remaining dimensions. [Large](lean/TR31/Large.lean) covers every degree at least 17 and explicit tails in lower degrees.
* [Repeated cuts](chain.tex) and [finite trees](trees.tex) treat the intervening ranges. [Assembly](lean/TR31/Assembly.lean) states the exact obligations. [Resolution](lean/TR31/Resolution.lean) supplies them and states both `TR31.four_exception` and `TR31.defective_iff`. [Minors](lean/TR31/Minors.lean) gives an integer specialization with a uniquely specified nonzero minor at every admissible triple. The [construction](integral.tex) can be very large.
* The paper includes additional computer-assisted arguments, including the shorter cubic proof and mixed interpolation for degrees four and five. The [semantic audit](REPORT.md) distinguishes those arguments from the proof used by the main formal theorem. The Python and C++ programs do not run inside that theorem.

## Build and audit

Run all commands from this directory. The archive contains the project sources, generated Lean data, small and large mathematical certificates, logs and paper. It omits compiled Lean objects and dependency checkouts. The [manifest](lake-manifest.json) pins the external packages. An installation of Elan with the [pinned Lean toolchain](lean-toolchain) and Git suffices for the formal proof. A first build with no local caches needs network access for those dependencies.

```sh
python3 code/package.py --verify
lake exe cache get
export LEAN_NUM_THREADS=1
lake build
lake env lean Audit.lean
lake env lean Walk.lean
lake env lean Statements.lean
python3 code/audit_dependencies.py
python3 code/project_audit.py --audit
```

The first command checks the distributed SHA-256 records. Run it on an unchanged copy before replacing any logs. The cache step is optional and reduces the cost of building Mathlib. This is a large proof. Allow many CPU hours and tens of gigabytes of disk space. Use one thread on memory-constrained machines. Interrupted builds can resume. Running `lake build TR31.DegreeThree` or `lake build TR31.Large` first gives an independently inspectable intermediate theorem.

* [Audit.lean](Audit.lean) checks the transitive axiom dependencies of every project declaration, including private helpers, and writes [the declaration inventory](logs/declarations.tsv).
* [Walk.lean](Walk.lean) traverses the proof and type expressions reachable from `TR31.four_exception` and records [their dependency counts](logs/reachable.tsv) and [the complete edge list](logs/adjacency.tsv). A [separate graph traversal](code/audit_dependencies.py) checks the records against one another. Both checks reject axioms outside `propext`, `Classical.choice` and `Quot.sound`.
* [Statements.lean](Statements.lean) prints the central definitions and checks the conclusion with the four exception branches and dimension formula expanded. See also the [source comparison](notes/fidelity.md) and the [package revisions](logs/packages.log).

[Additional kernel checks](notes/checking.md) use Lean’s import replay and the Rust checker Nanoda on selected theorem groups. See the [technical review](notes/kernel-review.md) for the separate certificate audit.

## Separate arithmetic checks

The commands below use Python 3.10 or newer with assertions enabled, a C++17 compiler and, for the paper, pdfLaTeX. The recorded environment used Python 3.15.2, Apple Clang 21.0.0 and TeX Live 2026. No proprietary software, algebra system, numerical tolerances or random trials are required for the replay. Arithmetic results are written under `build/`, with replay transcripts in `build/recheck/`. The proof audits write tables in `logs/`.

| Command | Checks |
|---|---|
| `./check.sh fast` | Symbolic generator, small determinants, exceptional lower bounds, malformed data, graph and tree coverage |
| `./check.sh trees` | Integer cut inequalities, binary pivots and finite trees, separate orbit minors |
| `./check.sh integer` | Dense modular minors and the full additional cubic, quartic, quintic and finite inventories. Allow many hours. |
| `./check.sh lean` | Lake build, both dependency checks and printed statements |
| `./check.sh paper` | Three passes of pdfLaTeX with checks for unresolved references and overflow |
| `./check.sh all` | All five groups |

The completed [integer replay](logs/replay-comparison.log) covers 13,493 dense determinants. The [tree replay](logs/recheck-trees.log) checks a separate set of auxiliary spaces.

See [dense minors](notes/verification.md), [binary witnesses](notes/binary.md), [finite trees](notes/forest-audit.md), [orbit calculations](notes/orbit-verification.md), [chain inequalities](notes/chain-audit.md), [mixed interpolation](notes/general-investigation.md) and [fifth powers](notes/quintic.md) for algorithms, complexity and replay commands. For example, `python3 code/symbolic.py --help` describes the sparse integer polynomial generator. On Arm machines with integer dot-product instructions, the optional command `TR31_ARM_DOT=1 ./check.sh integer` accelerates the dense replay. The verifier reads the saved frames, recomputes all specified entries and checks the resulting determinants. A nonzero residue of an integer determinant proves its nonvanishing over the complex numbers.

[discover.sh](discover.sh) regenerates inputs and may replace source files. Use it only in a disposable copy. Its groups are `standard`, `graphs`, `cells`, `mixed`, `orbits` and `trees`, in that order. Discovery is unnecessary for either the Lean build or the external arithmetic replay. [code/package.py](code/package.py) builds a standalone project ZIP and a smaller TeX-only archive.

## Provenance and review

[Search record](notes/search.md) · [Classical ranges](notes/tr31-classical.md) · [Recent literature](notes/tr31-recent.md) · [Lean libraries](notes/tr31-lean.md) · [AI assistance and review](DISCLOSURE.md)

This work is AI-assisted. It has received internal mathematical and code review. No human peer review, public deposit or maintainer acceptance is claimed. The [catalog issue](OPENPROBLEMS.md) and [Hexagon materials](HEXAGON.md) are drafts. The contributor identity, public license and deposit are left to the authors.
