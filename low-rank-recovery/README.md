# Uniform real low-rank recovery · RA-17

[Paper](recovery.pdf) · [LaTeX](recovery.tex) · [Lean](lean/RA17.lean) · [Verification report](REPORT.md) · [Bounds](research/bounds.md) · [CSV](research/bounds.csv) · [Literature](research/literature.md) · [Research log](research/log.md)

This is a proposed effective solution of [RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-17/README.md), dated 2026-12-29. External review is pending. All matrices under recovery are unrestricted real square matrices, and the measurements must distinguish **every pair** of rank at most $r$.

## Answer

For each $(d,r)$, the recurrence and finite sums in [§1](recovery.tex) give a positive integer $Z$ and width $w$ using only integer arithmetic. The answer is

$$
\mu_{\mathbb R}(d,r)=\left\lfloor\nu_2(Z)/w\right\rfloor .
$$

The formula counts covers of one explicit finite graph. Its vertices are individual integer matrices, its edges use inner products, and an inclusion-exclusion sum encodes the numbers of covers of different sizes. A quantitative separation theorem makes the finite graph exact. No feasibility oracle or information about the answer is used to size the graph. A minimum cover gives integer measurements. Lean proves that every smaller **real** system fails.

**Size limitation.** The formula is finite but astronomically expensive. At $(4,1)$ the height already has 320,808 bits after just two of the 272 updates for the largest parameter. The published numerical examples below use separate arguments. There is no claim of a fast algorithm or a simple residue formula for every optimum.

## Smaller constructions

| Result | Lean entry point | What it proves |
| --- | --- | --- |
| Universal optimality | [Trace](lean/RA17/Trace.lean), [Graph](lean/RA17/Graph.lean), [Classification](lean/RA17/Classification.lean) | Existence at the answer, impossibility below it and an exact divisibility test for strict gain |
| Boundary cases | [Recovery](lean/RA17/Recovery.lean), [Bounds](lean/RA17/Bounds.lean) | $d^2$ at $d=2r$ and $d^2-1$ at $d=2r+1$ |
| Rank one | [Bands](lean/RA17/Bands.lean) | At most $4d-5$ when $d-1$ is not a power of two |
| Corank three | [C3](lean/RA17/C3.lean) | At most $d^2-10$ when $d\ge7$ and $d\equiv\pm1\pmod8$ |
| Size seven | [Seven](lean/RA17/Seven.lean), [Spaces](lean/RA17/Spaces.lean) | 26 and 10 kernel dimensions for minimum ranks three and five |
| Size six | [Six](lean/RA17/Six.lean), [data](code/examples/six.json) | 19 explicit measurements and a 17-dimensional kernel avoiding rank two |
| Other constructions | [Four](lean/RA17/Four.lean), [Clifford](lean/RA17/Clifford.lean), [reflection](lean/RA17/Six/Reflection.lean), [pencils](lean/RA17/Pencils.lean) | Small integer systems, propagation, rational realization and minor margins |

In the rank-one and corank-three rows, the converse for **strict gain** follows from the earlier odd-degree obstruction. The converse uses conventional mathematics. These rows by themselves do not quantify the entire saving. The [table](research/bounds.md) compares accessible bounds for all 256 pairs through size 32. It distinguishes 79 matching counts from 177 intervals. The intervals measure the reach of the shorter arguments.

The highlighted September gaps give $19,35,139,247$ for $(6,1),(10,1),(12,5),(16,7)$, respectively, by combining earlier sources. The [source audit](research/literature.md) separates the September submissions, an unsigned earlier archive, the December Yang–Wang manuscript and Abdul-Hadi's earlier explicit size-six system. These numerical optima are credited to earlier work. Lean proves the upper bounds here. The individual topological lower bounds are outside Lean.

## Reproduction

Start in this directory with Git, Elan, Python 3.10 or newer and, for the article, a LaTeX installation with AMS-LaTeX, Latin Modern, microtype, enumitem, mathtools, booktabs, geometry, hyperref and latexmk. The toolchain and every Lake dependency are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). A first checkout requires downloading the dependencies or supplying a matching package cache. For a local checkout without dependencies, Lake can fetch them on the first build. The optional Mathlib cache can speed this up.

```sh
lake build
./code/audit.sh
./code/clean.sh
./code/test.sh
mkdir -p build/paper
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build/paper recovery.tex
```

The clean run creates a fresh Lake project with no project build products, checks each external dependency checkout against its Git pin and uses the existing external packages. [Logs](logs/) include the tested versions and the complete axiom and dependency reports. [REPORT.md](REPORT.md) explains the independent Nanoda runs and the failed extra Lean4Lean experiment.

For individual computational checks, use the following commands.

```sh
python3 -B code/arithmetic.py 4 1
python3 -B code/bounds.py --pair 7 2
python3 -B code/bounds.py --max-d 32 --gaps
python3 -B code/words.py --limit 513
python3 -B code/projection.py
python3 -B code/examples/verify.py code/examples/*.json
```

The arithmetic CLI defaults to a size illustration. Running the full graph calculation at an interior pair will exceed available resources. [Example generators](code/examples/README.md), [size ten](research/ten.md), [discovery and exact verification](research/discovery.md), [interpolation](research/recovery.md), [size seven](research/seven.md) and the [Lean library survey](research/lean-library.md) give additional commands and scope. No floating-point package is needed by the exact replays.

## Distribution

[Proposed catalog report](RESOLUTION.md) · [Hexagon preparation](HEXAGON.md) · [Local AI review](research/referee.md)

Run `python3 -B code/package.py` to make the self-contained project source archive and the article-only ZIP. Dependencies are retrieved at their pinned revisions. No external submission or status change has been made. GPT-6 through OpenAI Codex generated the text, formalization and experiments, with specialized Codex agents assisting on literature, library searches, mathematical development and review. See the paper's declaration.
