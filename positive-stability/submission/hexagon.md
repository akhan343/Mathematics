# Hexagon deposit draft

Prepared 31 December 2026 against the [submission guidelines](https://hexagonmath.org/guidelines) and [deposit information](https://hexagonmath.org/about). This package is for a partial result. There has been no upload, acceptance of terms or grant of a license.

## Title

Positive stability of P²-matrices through order six

## Abstract

Hershkowitz and Keller asked whether a real square matrix A is positively stable if every nonempty principal minor of both A and A² is positive. We prove this through order six. In every order the two coefficient tests bound the number of eigenvalues in the closed left half-plane strictly below two thirds of the order. The individual principal-minor conditions force this number to be divisible by four. The latter proof combines the coordinatewise median of three vectors with a parity calculation on a subdivided box. We also show that deleting any one principal index preserves the count, prove stability for Hessenberg matrices and obtain sharp sector bounds for rank-two changes to a scalar matrix. Lean 4 verifies the main theorems. The unrestricted question remains open in this work for orders seven and higher.

## Classification and keywords

Matrix theory and numerical linear algebra. MSC 2020 15A18, 15A15 and 15B48. Keywords include positive stability, principal minor, P-matrix, spectral sector, diagonal scaling and Lean 4. Reference problem MF-31, Hershkowitz and Keller, Question 6.2, DOI 10.1016/S0024-3795(02)00547-5.

## AI disclosure and verification

The requester supplied the problem and goals. GPT-6 through OpenAI Codex generated the mathematical arguments, manuscript, Lean proofs and experiments. Separate agents searched the literature and Lean libraries, reviewed the mathematics, identified a needed correction and checked the formal meaning. This represents extensive AI generation. External human peer review and an assessment of the responsible contributor's understanding are pending. The manuscript contains a declaration immediately before the references. Third-party software and mathematical sources are credited in the manuscript and package. The catalog has made no verification decision on these materials.

## Files and remaining decisions

* Use `hexagon-source.zip` for the LaTeX source, with `stability.tex` at the root, and compare against `../stability.pdf`. Use `supplement.zip` for the locked Lean project, documentation, code and verification records. Rebuild via `python3 checks/package.py` at the project root if needed. The full archive contains the editable inputs for both.
* The human depositor needs to review the mathematics and attributions, supply approved contributor names, contact information and identifiers, choose a distribution license and make any declarations about human understanding personally. Add approved attribution to the indicated location in the TeX file and recompile before deposit. No contributor identity, consent or ORCID is inferred.
* To report progress to OpenProblemsInNLA, attach the paper and source or supply immutable public links with the [issue draft](issue.md). Retain the partial status. No public URL has been invented.
