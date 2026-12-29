# TR-05 · Cancellation and tails of tensor decomposition

**Partial results.** The universal infinite-mean conjecture remains unresolved in this project. The target, fields, sampling law and norm are those of [OpenProblemsInNLA TR-05](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-05/README.md).

[Paper (PDF)](tails.pdf) · [AMS-LaTeX source](tails.tex) · [Lean statements](Audit.lean) · [Semantic audit](SEMANTICS.md) · [Reproduction guide for the census](computation/README.md)

The random object is the **sum tensor** on its smooth identifiable real rank stratum, with intrinsic Euclidean volume weighted by the Gaussian of its Frobenius norm. The condition number measures the derivative of the recovered rank-one tensors with their lengths included. All generic identifiability hypotheses concern the complex field.

## What the arguments give

| Scope | Conclusion in the manuscript | Kind of evidence |
| --- | --- | --- |
| Every admissible format | The tail has a leading term $C T^{-\beta}(\log T)^j$ with $C>0$, $\beta>0$ rational and $j$ a nonnegative integer. The [collision estimate](geometry/orders.tex) gives $\beta\le ((d-2)m-1)/3$ for $m=\sum_i(n_i-1)$. The conjecture asks if $\beta\le1$ always. | Constructible integration and Puiseux expansion |
| Rank two in all orders, and every identifiable rank of a real matrix pencil | $\Pr(\kappa>T)\sim C T^{-2/3}$. The positive moments are finite exactly below $2/3$. | Conventional two-sided proof. The general upper bound is outside Lean. |
| Any configuration passing the tangential-join test under ordinary tangent independence | The cubic direction adds a dimension at general data. With original identifiability, the weak test gives a tail lower bound of order $T^{-2/3}$. | Hyperplane incidence argument and local chart |
| New sufficient ranges in three, four and more modes | Infinite mean and the lower tail in the paper. Examples include $(3,4t,4t,8t+2)$ at $24t^2+3t-2$ for $t\ge7875$, and $(5,17,61)$ at rank 64. | Explicit tangent constructions, with prior identifiability results. The dimension lift uses four finite starting checks. |
| $r\le40$ or ambient dimension at most 1024 | Infinite mean and the lower tail assuming original identifiability | Computer-assisted proof. 1,755 distinct integer witnesses independently replayed modulo 251. |
| Lower bounds in the formal development | See [precise theorem scopes](SEMANTICS.md) | Lean proof with separately reported verification history |

The first moment at rank two is due to Beltrán, Breiding and Vannieuwenhoven. The first moment at rank three and for pencils also follows from prior work. The paper builds on earlier work on tangential joins, the full cubic test, and recent research on ordinary conormal spaces. See [prior coverage](literature/README.md), [refined priority comparisons](literature/THREE.md) and [search log](literature/SEARCH.md). Novelty is assessed against those records, subject to the limits of public search.

## Main Lean declarations

* `TR05.rankTwo_lowerBounds` proves the probability lower bound, infinite absolute mean and divergence of all moments of order at least two thirds under only the dimension restrictions. It proves generic complex uniqueness as a step.
* `TR05.allRankThree_lowerBounds` gives those conclusions under the dimension restrictions and original generic complex identifiability at rank three. `TR05.rankThree_infiniteMean` extracts the mean statement.
* `TR05.packing_lowerBounds` proves the same conclusions at rank k+2 using a Hamming code of k ordinary centres. `TR05.diagonal_lowerBounds` specializes to d ≥ 5 and every mode of size at least r−1, still assuming original identifiability.
* `TR05.PoleChart.lowerBounds` and `TR05.Cubic.Data.lowerBounds` are sufficient criteria. `TR05.condition_eq_branch_norm`, `TR05.condition_eq_reciprocal` and `TR05.jacobian_eq` capture the metric identities. The local formal proof works with image Hausdorff measure directly.
* `TR05.Target` is the full open statement. The geometric incidence proof, global sharp tail upper bounds, general matrix test and its other constructions, and the large finite census are outside this verification.

## Reproduce the formal checks

Run inside this directory with elan, git, Python 3 and the C compiler required by Lake. The project has its own Lake configuration. The toolchain is Lean 4.37.0-rc1. The [manifest](lake-manifest.json) pins the full dependency graph including TauCeti and Mathlib. The adapted TR-06 source is local, with [license and provenance](lean/NOTICE.md). This proof uses the original tensor and intrinsic measure definitions. The absolute norm and lower bounds are developed separately.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
python3 tools/dependencies.py --check
python3 tools/theorems.py
lake env lean -j1 Audit.lean
```

The cache step is for a fresh dependency checkout. It requires network access. A single thread reduces peak memory on this project. The audit enumerates the axioms of all project declarations, including private definitions and adapted upstream modules, rejects anything outside the three permitted standard axioms, and prints types and axiom lists for public theorems. The eponymous `TR05.Target` is a definition, with no proof claimed. The criterion `TR05.Cubic.Data.lowerBounds` requires an injective derivative at the specified point.

To build from an empty project build directory in a temporary tree, run `sh tools/rebuild.sh`. With an existing matching set of dependency checkouts use `sh tools/rebuild.sh .lake/packages`. This second command reuses the dependency directories and their build cache, never this project's build products. See [formal library search](library-search/README.md) for the infrastructure survey.

## Reproduce the other checks

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error tails.tex
bash tools/check_geometry.sh
sh computation/run.sh verify
```

The manuscript was compiled with pdfLaTeX, TeX Live 2026. The source contains its bibliography. The geometry checks use the Python standard library. The finite census also uses a C11 compiler. See [computation](computation/README.md) for the full discovery run, high-precision spectra, exact symbolic arithmetic, interval checks and classification. These tests are external to Lean. The [repeated-row](geometry/TRANSFER-CHECKS.md) and [cyclic](geometry/CYCLIC-CHECKS.md) notes state what the auxiliary programs test.

The [marked witness](geometry/marked.json) has 62 ordinary pairs of integer vectors and 63 annihilating forms. The distinguished data are the first two basis vectors in each matrix mode. Run `python3 geometry/verify_marked.py` for the direct modular check or `python3 geometry/find_marked.py` for discovery. The verifier uses no random choices.

## Project records

* [Research log](RESEARCH.md) and [remaining geometric obstruction](geometry/obstruction.md), with [two additional restrictions](geometry/refinements.md)
* [Proposed catalogue report](REPORT.md) and [Hexagon deposit notes](HEXAGON.md). No external submission has been made.
* `python3 tools/package.py` creates a source repository archive and a pdfLaTeX upload archive under `dist/` with SHA-256 checksums. It excludes dependency directories, build products and development drafts.

GPT-6 through OpenAI Codex generated the manuscript, new code, experiments and research notes. AI agents assisted with reviews. The sources acknowledge the original results and reused Lean development. No independent human review is claimed.

## Verification records

[Build](logs/build.log) · [Toolchain](logs/toolchain.log) · [Pinned dependencies](logs/dependencies.tsv) · [Statements and axioms](logs/axioms.log) · [Transitive dependency inventory](logs/closure.tsv) · [Geometry checks](logs/geometry.log) · [Census replay](logs/replay.log)

The proof-term inventory supplements `#print axioms`. It starts at every theorem named in the audit and follows the constants in declaration types, proof terms and definitions, including opaque bodies. Constructors are included with their inductives. Reproduce the full export after the build.

```sh
lake env lean -j1 Inventory.lean >logs/inventory.tsv
lake env lean -j1 Dependencies.lean
python3 tools/closure.py
```

[The compressed graph](logs/constants.jsonl.gz) has one JSON array per line with the constant name, module, axiom flag and direct dependency indices. Indices are zero-based line numbers after decompression. [The closure table](logs/closure.tsv) reports the number of constants, modules and transitive axioms for each theorem. This is a proof-dependency graph, distinct from the Lake package lockfile.

See the [verification record](VERIFICATION.md) for the separate build, proof audit and independent replay procedure. Run `python3 tools/check_records.py` to cross-check the recorded results.
