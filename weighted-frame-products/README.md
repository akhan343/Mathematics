# Weighted products for redundancy-two complex frames

**Partial progress on [FR-09](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/frames-and-matrix-designs/FR-09/README.md) · 29 December 2026.** The existence of a complex equiangular tight frame of $2d$ unit vectors in **every** dimension $d\ge 2$ remains unresolved in this project. No counterexample is claimed.

[Paper](weighted-products.pdf) · [AMS-LaTeX](weighted-products.tex) · [Formal audit](REPORT.md) · [Dimension lookup](catalogue/final.csv) · [Research log](RESEARCH.md) · [Sources](literature.md) · [Submission drafts](SUBMISSION.md)

## Findings

* For $m\ge2$ with $2m-1$ a prime power, the project gives a construction in dimension $mq$ for every prime power $q>2m$ congruent to $3\bmod4$. The weighted equation used in the construction has a sharp size restriction. An endpoint construction gives $m(2m+1)$ from a frame in dimension $m+1$.
* A single absolute threshold suffices for **all** prime powers $q\equiv5\bmod8$ above it and all the same seeds with $2m<q$. The proof does not supply the value of the threshold. A separate argument lifts fourth-root Fourier signals to all odd powers. These results and the preceding ones are formalized.
* A rectangular Jacobian criterion gives exact zeros, a neighborhood of parameters of radius $1/256$ in the kernel and a distortion factor at most $\sqrt{4/3}$. A second method reduces a product of two skew cores to eight real equations. It gives 71 kernel-checked cases in dimensions 4,169 through 8,173, selected from gaps in the comparison table. Using the three Paley classes in each of two odd finite fields extends this method to mixed symmetry and gives 556 further kernel-checked products.
* [A real matrix criterion](real/README.md) would suffice if it held in every odd order. The implication is formalized. Separate integer checks cover all 100 odd orders from 3 to 201.
* The seed symmetry and tensor method build on [Glazyrin](https://arxiv.org/abs/2608.16116). The cyclic equations and analytic approach build on [Fallon–Iverson](https://arxiv.org/abs/2312.09975), [Iverson–Jasper–Mixon](https://arxiv.org/abs/2410.17379) and [Colbrook's certificates](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11). The proposed extensions await independent review. No priority claim is made for an individual dimension.

## How far the checks go

| Evidence | Scope | Where to check |
|---|---|---|
| Lean, contiguous | Every $2\le d\le532$ | [Extended interval](FR09/Extended.lean) |
| Lean, combined list | 7,624 distinct integers in $[2,8192]$, including the interval above | [List and doubling closure](FR09/Extended.lean), [formal statements](logs/axioms.txt) |
| Lean reduction | The interval through 8,192 is equivalent to [437 odd cases](FR09/Residual.lean) | [Equivalence](FR09/Extended.lean) |
| Written proof and external integer arithmetic | Every $2\le d\le8192$ using those 437 cases | [Full grids](computation/README.md), [extension](reduced/README.md), [first replay](logs/full-replay.txt), [second replay](logs/extension.txt) |
| Bounded comparison with other sources | 7,372 construction cases, 819 additional computer-assisted cases through 8,192 | [Catalogue](catalogue/README.md) |

Use `python3 catalogue/lookup.py 413 483 533` to see the evidence and file paths for specific dimensions. The [lookup instructions](catalogue/README.md#check-a-particular-dimension) also show how to produce short Lean proofs for any selection from the finite list.

The rows overlap. Of the 437 odd cases, 156 use the original grid, one uses a new full grid and 280 use symmetry. Their integer computations remain outside the Lean kernel. A separate formal obstruction explains why the symmetry must be restricted at repeated prime divisors.

## Rebuild the standalone project

Run commands in the directory containing this README. The Lean sources include all data used by the proofs. The first build needs the pinned Lean toolchain, Git and network access to fetch dependencies, or a populated Lake cache. Keep the [manifest](lake-manifest.json). If using Elan, the [toolchain file](lean-toolchain) selects Lean 4.37.0-rc1. The [library survey](lean-library.md) records exact commits and APIs.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
sh rebuild.sh
```

The first command retrieves Mathlib's compiled cache and can be omitted if dependencies are already built. With Git checkouts of the dependencies, `python3 dependencies.py` checks the [ten revisions and tracked working trees](logs/dependencies.txt). The last command builds in a new directory using the resolved dependency cache, runs the audit and replays the project with both bundled checkers. For just the clean build and axiom audit use `sh rebuild.sh --build-only`. Allow time for the large integer reductions. To limit peak memory the script runs the two replays in sequence. The default script overwrites the three principal logs and prints the path of the temporary build. Both bundled checkers reuse the same dependency imports. No solver, Python script or numerical library is called by the Lean proofs.

[Build log](logs/build.txt) · [Axioms and types](logs/axioms.txt) · [Kernel replay](logs/kernel.txt) · [Earlier audit of nine modules](independent.md)

## Reproduce the calculations

Run `python3 regression.py` for the [standard-library tests](logs/regression.txt). This verifies the [source hashes](logs/sources.sha256), regenerates the formal data in a temporary directory, checks the finite catalogue and sign designs, and compares the small certificate families with the saved integer results. It includes a sample of the full grid. The two complete grid replays use the C++ programs below.

Python 3.10+ suffices for the standard-library checkers. The C++17 program needs signed 128-bit integer support as supplied by GCC or Clang. Its complete replay includes 2,612 verified records and a disjoint case split for the first 4,095 dimensions starting at two. The Python implementation below independently checks a sample of the grid.

```sh
python3 exact/check.py exact/d*.json
python3 orbits/check.py
python3 pairs/check.py pairs/*.json
python3 cross/check.py cross/records/*.json
python3 real/check.py > /tmp/real-bounds.csv
cmp /tmp/real-bounds.csv real/bounds.csv
python3 catalogue/generate.py --check
python3 catalogue/audit.py
python3 catalogue/coverage.py --check
python3 catalogue/final.py --check
python3 computation/algebra.py
python3 computation/reference.py
c++ -std=c++17 -O3 -Wall -Wextra computation/verify.cpp -o /tmp/fr09-check
python3 computation/replay.py /tmp/fr09-check
c++ -std=c++17 -O3 -Wall -Wextra reduced/verify.cpp -o /tmp/fr09-reduced
python3 reduced/replay.py /tmp/fr09-check /tmp/fr09-reduced
python3 reduced/reference.py --max-k 256
```

[Explicit entries](exact/README.md) · [Sign designs](designs/README.md) · [Multiplier witnesses](orbits/README.md) · [Two skew cores](pairs/README.md) · [Odd fields](cross/README.md) · [Reduced grid](reduced/README.md) · [Grid and prior certificates](computation/README.md)

For optional search, diagnostics and the replay of previous inputs, install [the pinned Python packages](computation/requirements.txt) in a scientific environment. See the individual directories for commands, numerical limitations and file formats. The small Jacobian tests bound exact solutions near rational anchors. They do not claim that a rounded anchor is itself a solution.

Compile the manuscript with pdfLaTeX via `latexmk -pdf -halt-on-error weighted-products.tex`. Run `python3 package.py` to create archives and checksums in `release/`. No public submission has been made. GPT-6, used through OpenAI Codex, generated the manuscript, formalization, computations and audit materials. The named external authors retain credit for their work.
