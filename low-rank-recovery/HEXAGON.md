# Hexagon deposit preparation

Draft for a contributor to review under [Hexagon's submission and preservation terms](https://hexagonmath.org/about), checked 2026-12-29. No deposit has been made.

## Record

**Title**  
A finite arithmetic formula for uniform real low-rank matrix recovery

**Abstract**  
For each matrix size and target rank we give an explicit finite graph whose covering number equals the least number of real linear measurements separating all matrices of rank at most the target rank. We compute this number from the two-adic valuation of a single incidence sum. A quantitative separation theorem gives the graph size and implies a height bound for optimal integer measurements. The resulting arithmetic formula is exact and prohibitively large. Separate constructions save one measurement from the complex threshold at rank one whenever the size minus one is not a power of two, and at corank three for sizes at least seven congruent to plus or minus one modulo eight. Together with the prior odd-degree obstruction these characterize strict gain in both families. The formula, its universal lower bound and the two constructions are verified in Lean 4. We also give explicit small integer pencils, including a seventeen-dimensional kernel in size six.

**Suggested subjects**  
Linear algebra and matrix theory, real algebraic geometry, numerical analysis. MSC 2020 primary 15A03, 15A60. Secondary 14P10, 05C69, 68V15.

**Keywords**  
Matrix sensing, minimum rank, real determinantal variety, finite covers, cylindrical algebraic decomposition, Lean.

**AI disclosure**  
GPT-6 through OpenAI Codex generated the manuscript, Lean development, code and research notes. Additional Codex agents assisted with literature searches, mathematical work and local proof review. Earlier work is identified in the article and detailed priority log. The conventional comparisons are outside the formal statement of the general theorem. No external peer review or Hexagon verification is asserted.

## Files and checks

* The article source ZIP `hexagon-source.zip` has `recovery.tex` at its root and preserves the relative names of the input files. References are embedded. Use pdfLaTeX with repeated passes, or `latexmk -pdf recovery.tex`.
* [Local PDF](recovery.pdf), [main source](recovery.tex) and [proof map](REPORT.md). The standalone `low-rank-recovery-source.zip` is the companion archive for distribution as ancillary material. It includes all editable sources and checks without build caches.
* After edits, rebuild the PDF and run `python3 -B code/package.py`. The source archive includes a manifest of SHA-256 checksums. The [catalog report](RESOLUTION.md) is a separate proposal.

## Contributor decisions before any public deposit

The source is currently unbylined. No human author identity, ORCID, affiliation, third-party submission authority or distribution license has been inferred. The responsible contributor must determine attribution, approve the text and AI disclosure, choose a license, supply the required account and contributor information, and confirm consent and distribution rights before public posting. Add any byline to the article before rebuilding. Hexagon screening does not certify the mathematics.
