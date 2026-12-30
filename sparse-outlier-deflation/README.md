# Sparse outlier deflation in exact arithmetic

**Proposed affirmative resolution of [KE-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md), 30 December 2026.** Internal AI audits and Lean checks are complete for the principal result in the operation model below. External review is pending.

[Paper](deflation.pdf) · [LaTeX](deflation.tex) · [Main Lean statement](lean/KE01/Main.lean) · [Verification report](REPORT.md) · [Independent audit](docs/independent-audit.md) · [Literature](docs/literature.md) · [Research log](docs/research-log.md)

## Result

For a nonsingular real square matrix given by its $N$ nonzeros, suppose $\sigma_{k+1}\le\kappa\sigma_n$. One randomized algorithm obtains $\|A\hat x-b\|_2\le\varepsilon\|b\|_2$ with probability at least $0.99$. Its worst-case charge is

$$
10^{84} 13^{26}(N\kappa+k^2)
\bigl[1+\log(n\kappa_2(A)/\varepsilon)\bigr]^{26}.
$$

The algorithm needs no value of $\kappa_2(A)$ and no matrix multiplication routine. For $0\le k<n$, the integer inequality $k^2\le k^{\omega_0}$ gives the requested bound for every $\omega_0>2$.

The model uses comparisons and unit-cost exact operations on unrestricted real registers. One such register can carry an integer or dyadic whose length grows with the sketch width. This is decisive. The claim concerns arithmetic complexity. It gives no fixed-word, bit complexity or numerical stability guarantee.

A signed radix evaluation lets sparse operators act on an entire block. We decode only two small matrices of moments. We then use packed products in a rounded Newton–Schulz iteration and pack the resulting approximate inverse once for use on adaptive inputs. Chebyshev doubling controls the nonlinear action. Exact Rayleigh certificates limit the number of trials even on a bad path.

## Reading and verification

1. Read Sections 1–2 of the [paper](deflation.pdf). Theorem 2.1 uses fast multiplication. Corollary 2.2 gives the quadratic bound. Sections 2.2–2.3 specify the version checked in Lean. The later alternatives are independent of this proof.
2. Inspect `KE01.quadratic_solver` and `KE01.KE_01` in [Main.lean](lean/KE01/Main.lean). [VerifyTarget.lean](VerifyTarget.lean) is a separate client that unfolds the residual and the spectral hypothesis. The proof allows zero right hand sides too.
3. Read [REPORT.md](REPORT.md) for the meaning of the operation ledger. Lean checks kernel specifications, convergence, randomness and composition of charges for every history. The correspondence of primitive charges and storage conventions with a sparse implementation has a separate written audit. There is no verified compiler or low-level real RAM interpreter for the entire solver.

## Reproduction

Use this directory as the Lake project root. Install elan and Git. The pinned toolchain is Lean 4.37.0-rc1. Keep `lake-manifest.json`. A first build needs access to the pinned dependencies or a matching local cache. In a fresh checkout the optional Mathlib binary cache can shorten compilation.

```sh
lean --version
lake exe cache get
sh scripts/verify.sh
```

The cache step is optional. The script builds, checks revisions, audits all project declarations and runs both external clients. To replay the imported environment through Lean's kernel as well, set `KERNEL_REPLAY=1`. This step is resource intensive. The local clean build used prebuilt dependencies but no project build products. See [logs](logs/).

The paper needs pdfLaTeX with AMS and Latin Modern fonts, mathtools, booktabs, geometry, microtype, xcolor and hyperref. A standard TeX Live installation with latexmk suffices.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode deflation.tex
```

For numerical replay use CPython 3.15.2 and the pinned packages. The independent rational checks also run without NumPy or SciPy. Leave assertions enabled.

```sh
python3 -m venv /tmp/ke01-env
/tmp/ke01-env/bin/python -m pip install -r experiments/requirements.txt
PYTHON=/tmp/ke01-env/bin/python sh scripts/replay.sh
```

The script writes fresh results to a temporary directory and checks deterministic data. Hardware timings will vary. The [benchmark study](experiments/README.md) includes both Matrix Market inputs. The [packed checks](packed_checks/README.md), [filter checks](filtered_checks/README.md), [chain checks](chain_checks/) and [cubic checks](cubic_checks/) record their own limitations.

## Distribution and credit

Run `python3 scripts/package.py` to build the release and submission archives. Check a distributed source tree with `shasum -a 256 -c SHA256SUMS` from its root. [Issue draft](submission/issue.md) and [Hexagon notes](submission/hexagon.md) are proposals. Neither has been submitted.

Sidney Holden's [partial results](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ke01-2026-09-12) supply the baseline branch and the flat-tail comparison. The paper credits the prior numerical linear algebra literature. The adapted ATLAS conjugate-gradient source retains its [license](third_party/atlas/LICENSE) and [notice](third_party/atlas/NOTICE). See the experiment documentation for benchmark attribution. No license for the original work is selected here.

GPT-6 through OpenAI Codex generated the arguments, manuscript, new formalization and experiments, and performed the internal reviews. The manuscript includes a declaration before its references.
