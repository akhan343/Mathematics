# Proposed update to MF-25

**Status proposed for review** — Conjecture 1 disproved. Conjecture 2 was resolved by Danilo Hernandez. Determining the exact function $d(m)$ and deciding the six-product case remain open.

## Proposed catalogue text

In the [stated real same-degree model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md),
$$
d(m)<m(m-1)\qquad(m\ge19).
$$
In particular $d(19)\le341$, contradicting the proposed value 342. For each $r\ge m(m-1)$ the exact-degree outputs satisfy a common nonzero rational equation. With $\alpha=2^{1/(r+1)}$, the coefficient vector $(e^{\alpha^i})_{i=0}^r$ is separated from those outputs by a positive Euclidean distance.

The proof records monic basis representatives by their distinct degrees. Steps using nearly all possible scalar parameters force rapid growth of a pair of pivot degrees. High pivots are counted separately. If the final factors have low degree they cannot use these high pivots. If a final factor exceeds the target degree, a remainder modulo its monic normalization eliminates the other factor from the count. The proof applies to arbitrary circuits with arbitrary cancellations and redundant gates.

There is separate progress at $m=6$. For every fixed $q\in\mathbb R[x]$ of degree at most 32, $x^{32}+tq$ has an exact six-product evaluation for all sufficiently small real $t$. A weighted scaling argument uses 41 certified local neighborhoods. The radius may depend on $q$. The remaining alternatives are still $d(6)=30$ and $d(6)=32$, as in [Xu's version 2](https://doi.org/10.5281/zenodo.24690891).

## Review materials

* [Theorem 1.1 and its proof](degree-obstruction.pdf) give the disproof and the explicit witness. The [source](degree-obstruction.tex) is self-contained.
* [Formal statements](logs/statements.txt) include `MF25.conjecture_false`, `MF25.equation`, `MF25.upper` and `MF25.separation`. The primary proof uses Lean 4.37.0-rc1 with Mathlib and Tau Ceti. It has no external solver premise. [Build and audit instructions](README.md) and [axiom log](logs/axioms.txt) are supplied.
* Theorem 1.2 is a separate computer-assisted claim. [Its exact verifier](code/verify.py) uses integer arithmetic. The analytic proof and these computations are outside Lean. A kernel proof covers an enlarged 70-entry list of pivot histories and the [optional port](REPLAY.md) checks Xu's three-chart reduction.
* The [audit](REPORT.md) discusses the closure distinction, all-gate induction, prior work and the limits of the evidence.

GPT-6 through OpenAI Codex developed the arguments, formalization, experiments and draft. Independent human verification and catalogue review have not occurred. This file is a proposed report. No issue, pull request or external submission has been made.
