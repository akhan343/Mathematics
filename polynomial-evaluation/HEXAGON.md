# Hexagon manuscript notes

**Title** — A degree obstruction for polynomial evaluation with a fixed product budget

**Manuscript** — [degree-obstruction.tex](degree-obstruction.tex) is a single AMS-LaTeX source with an embedded bibliography, no external figures, and an unnumbered disclosure immediately before the references. [degree-obstruction.pdf](degree-obstruction.pdf) is its compiled version.

**Abstract**

Let $d(m)$ be the greatest degree at which real polynomials evaluable with at most $m$ nonscalar products are dense among polynomials of that same degree. We prove $d(m)<m(m-1)$ for $m\ge19$. This disproves Conjecture 1 of MF-25. The proof counts field generators for an echelon basis, relates high parameter counts to growth of degrees, and handles cancellation above the target by taking a polynomial remainder. Lean verifies the bound, a rational coefficient obstruction and an explicit excluded real vector. A separate computer-assisted result establishes exact six-product evaluation along a segment of every line through $x^{32}$. The degree-32 density question remains open.

**Subject areas** — Algebraic complexity, numerical linear algebra and formal verification. MSC 2020 codes 68W30, 65F60, 68Q17 and 12F20.

**Contribution and verification disclosure**

The user selected the challenge and specified the mathematical model and research standards. GPT-6, used through OpenAI Codex, developed the new arguments, generated the manuscript, formal proof and programs, ran the checks and audited the output. The primary Lean proof is independent of the companion calculations. The paper's second theorem uses an external integer check with a written contraction and scaling argument. Prior formal proofs used for the six-product context are credited to Minrui Xu and were rebuilt with explicit compatibility edits. There has been no independent human review of the new work, no guarantee of priority, and no submission.

**Contributor information**

No name, ORCID, license choice or endorsement has been inferred. The source is intentionally unsigned. [Hexagon's contributor information](https://hexagonmath.org/about) describes the identity, license and responsibility decisions for an actual submission. Those decisions remain with the submitting contributor. The source archive contains verification materials as supplementary files.
