# Mathematics

Some mathematical results I found with AI. Project pages explain which results are checked in Lean 4.

## Papers

| Paper | Research and verification status | Materials |
| --- | --- | --- |
| Positive stability of P²-matrices through order six | Partial resolution of MF-31. Lean verifies positive stability through order six, exclusion of a single unstable pair, a single-deletion equivalence in every order, sharp sectors for scalar matrices perturbed by rank at most two, and exact examples limiting diagonal scaling and further deletion. The general problem remains open here from order seven. | [Project](positive-stability/README.md) · [PDF](positive-stability/stability.pdf) · [LaTeX](positive-stability/stability.tex) · [Lean](positive-stability/lean/MF31.lean) · [Audit](positive-stability/reviews/semantic.md) · [Axioms](positive-stability/logs/axioms.txt) |
| Sparse outlier deflation in exact arithmetic | Proposed affirmative resolution of KE-01 with worst-case Õ(Nκ + k²) work. Lean checks the residual, fair-bit success probability and all-path cost in a metered model. Assumes unbounded exact registers and comparisons. Awaiting external review. | [Project](sparse-outlier-deflation/) · [Paper](sparse-outlier-deflation/deflation.pdf) · [Source](sparse-outlier-deflation/deflation.tex) · [Lean](sparse-outlier-deflation/lean/KE01/Main.lean) · [Verification](sparse-outlier-deflation/REPORT.md) |
| Weighted products and local certificates for redundancy-two complex equiangular tight frames | Partial progress on FR-09. Lean proves product families and existence in 7,624 dimensions, including every dimension from 2 through 532. External integer certificates extend the interval through 8,192. The all-dimension conjecture remains open here. | [Project](weighted-frame-products/) · [PDF](weighted-frame-products/weighted-products.pdf) · [LaTeX](weighted-frame-products/weighted-products.tex) · [Lean](weighted-frame-products/FR09.lean) · [Audit](weighted-frame-products/REPORT.md) |
| A finite arithmetic formula for uniform real low-rank matrix recovery | RA-17. Lean proves a finite graph formula for every minimum, including integral attainability and impossibility below it. The graph is impractically large. Lean also proves rank-one savings when d−1 is not a power of two, 19 explicit measurements at (6,1), and corank-three savings at every d ≥ 7 congruent to ±1 mod 8. Awaiting external review. | [Project](low-rank-recovery/) · [PDF](low-rank-recovery/recovery.pdf) · [LaTeX](low-rank-recovery/recovery.tex) · [Lean](low-rank-recovery/lean/RA17.lean) · [Audit](low-rank-recovery/REPORT.md) |
| Cancellation, matrix pencils and the tails of the tensor decomposition condition number | Partial progress on TR-05. Includes sharp rank-two and matrix pencil tails, additional infinite families and an exact finite census. The universal claim remains open here. | [Project](tensor-condition-tails/) · [PDF](tensor-condition-tails/tails.pdf) · [LaTeX](tensor-condition-tails/tails.tex) · [Lean](tensor-condition-tails/lean/TR05.lean) |
| Secant dimensions of Grassmannians and the four exceptional alternating tensor formats | Lean 4 proof of the four-exception classification in TR-31 over the complex numbers. Includes the geometric reduction, integer certificates and independent replay programs. Awaiting external review. | [Project](alternating-secants/) · [Paper](alternating-secants/secants.pdf) · [Source](alternating-secants/secants.tex) |
| Quadratic phase retrieval in low dimensions and embeddings of projective space | Partial progress on FR-11. Lean proves $m_{\mathbb C}(4)=10$ and $m_{\mathbb R}(4n-1)\le m_{\mathbb R}(4n)\le 8n-4$ for $n\ge2$, with explicit integer constructions in dimensions seven and eight. The unrestricted minimum in real dimension seven remains between ten and twelve. | [Project](quadratic-phase-retrieval/) · [PDF](quadratic-phase-retrieval/phase-retrieval.pdf) · [LaTeX](quadratic-phase-retrieval/phase-retrieval.tex) · [Lean](quadratic-phase-retrieval/lean/FR11.lean) |
| Volume sampling and real row selection in the GTZ conjecture | Partial progress on RA-18. Lean reduces every fixed rank to one explicit finite test and the universal conjecture to equal-length frames. For $k=\min(r,n-r)$, Lean checks $t(r,n)^2<200n/183$ for $k=3$, $t(r,n)^2\le 4k(n-k+3)/11$ for $4\le k\le7$ and $t(r,n)^2\le 19k(n-k+3)/54$ for $k\ge8$. The sharper large-rank coefficient tends to $33/106$ relative to $r(n-r)$. A separate computer-assisted proof gives the exact threshold for near-equal squared row lengths at rank three. The upper bound $n$ remains unresolved here. | [Project](gtz-selection/README.md) · [Short paper](gtz-selection/decision.pdf) · [Full PDF](gtz-selection/gtz.pdf) · [LaTeX](gtz-selection/gtz.tex) · [Lean](gtz-selection/lean/RA18.lean) · [Audit](gtz-selection/REPORT.md) · [Axioms](gtz-selection/logs/axioms.txt) |
| Polynomial evaluation with a fixed product budget | Lean verifies the Xu–Wang equivalent $m^2-d(m)\sim m^2/\log_2m$ in the span model, an exact finite arithmetic formula, superadditivity for positive budgets, and $d(m)\le m(m-1)$ for $m\ge8$. The numerical choice at six remains open. | [Project](polynomial-evaluation/sharp/README.md) · [Paper](polynomial-evaluation/sharp/sharp.pdf) · [Lean](polynomial-evaluation/sharp/Transfer.lean) · [Audit](polynomial-evaluation/sharp/logs/axioms.txt) · [Archive](polynomial-evaluation/polynomial-evaluation-source.zip) |
| Paired rows and small positive permanents of sign matrices | Partial progress on AC-11. Lean verifies divisibility, a sharp criterion for row pairing at the minimum valuation, two border identities and an even-order transfer theorem. Complete integer computations give maximally paired extremizers through order 40. The order-31 seed for the bound $p_n\le 2^{n-4}$ at even orders $n\ge36$ is evaluated externally. | [Project](sign-permanent/README.md) · [PDF](sign-permanent/permanent.pdf) · [LaTeX](sign-permanent/permanent.tex) · [Lean](sign-permanent/lean/AC11.lean) · [Audit](sign-permanent/REPORT.md) · [Axioms](sign-permanent/logs/axioms.txt) |
| Beyond the Baaijens–Draisma conjecture for symplectic matrix approximation | Lean disproves the SP-03 conjecture in rank four by proving that the Euclidean distance degree is $D_4=31{,}392$, compared with the predicted $65{,}664$. A simple formula for all ranks remains open. | [Project](symplectic-ed/README.md) · [PDF](symplectic-ed/symplectic.pdf) · [LaTeX](symplectic-ed/symplectic.tex) · [Exact count](symplectic-ed/lean/SP03/SymExact.lean) · [Axioms](symplectic-ed/logs/axioms.txt) · [Report](symplectic-ed/REPORT.md) |
| Recursive refreshing and two-sided estimation for HODLR approximation | Partial progress on RE-03. The manuscript gives a nonadaptive upper bound with a logarithmic gap in the depth at fixed accuracy. Lean verifies the oracle model, baseline bounds, separability and parts of the new analysis. The full randomized bounds have written proofs. | [Project](hodlr-query/README.md) · [PDF](hodlr-query/hodlr.pdf) · [LaTeX](hodlr-query/hodlr.tex) · [Axioms](hodlr-query/logs/axioms.txt) · [Report](hodlr-query/REPORT.md) |
| Positive semidefinite rank near the symmetric dimension bound for subset-intersection matrices | Partial progress on PF-01. Lean excludes all size-four factorizations at order nine and proves $5\le r(9)\le6$. It also restricts the factor spans at eight and verifies a general graph upper bound. The paper gives further results at seven and near triangular numbers. | [Project](subset-intersection/README.md) · [PDF](subset-intersection/subset-intersection-psd-rank.pdf) · [LaTeX](subset-intersection/subset-intersection-psd-rank.tex) · [Axioms](subset-intersection/logs/axioms.txt) · [Report](subset-intersection/REPORT.md) |
| Positive transport in the Radau IIA stage factorization and certificates for the spectral disk | Partial progress on IE-27. A written power bound forces the proposed radius to approach one along unbounded admissible sequences. Lean verifies the elimination signs, transport estimates, shift bounds and certificate implications. Independent interval checks cover 2–160, 192, 224 and 256 stages. The universal disk remains open. | [Project](radau-disk/README.md) · [PDF](radau-disk/radau.pdf) · [LaTeX](radau-disk/radau.tex) · [Axioms](radau-disk/logs/axioms.txt) · [Report](radau-disk/REPORT.md) |
| A complementary dimension bound and a sharp four-dimensional constant for Nyström selection | Partial progress on TR-03. Lean verifies the two-level four-dimensional optimum and maximizers, the unrestricted $R_{4,2}$, both endpoints, a transfer theorem and an exchange inequality. The general two-level equality criterion, quantitative gaps and square-root upper bound have written proofs. The sharp joint order remains open. | [Project](spectral-minimax/README.md) · [PDF](spectral-minimax/minimax.pdf) · [LaTeX](spectral-minimax/minimax.tex) · [TR-03 axioms](spectral-minimax/logs/axioms.txt) · [Two-level axioms](spectral-minimax/logs/nystrom-axioms.txt) · [Report](spectral-minimax/REPORT.md) |
| An effective equation for the Bohr radius of the tridisc | Lean proves the unique limiting equation for the full scalar class, matching bounds, polynomial sharpness and an explicit rate. Separate exact-arithmetic calculations give a practical numerical interval. | [Project](tridisc-bohr-radius/README.md) · [PDF](tridisc-bohr-radius/tridisc.pdf) · [LaTeX](tridisc-bohr-radius/tridisc.tex) · [Axioms](tridisc-bohr-radius/logs/axioms.txt) · [Verification report](tridisc-bohr-radius/verification/report.pdf) |

## Building and checking the Lean proofs

The build and audit commands run from the repository root.

```sh
lake build
lake env lean Audit.lean
```

The default build checks the libraries listed in the Lake configuration. The audit rejects project declarations that depend on axioms other than `propext`, `Classical.choice`, and `Quot.sound`. See [Audit.lean](Audit.lean).

The [KE-01 project](sparse-outlier-deflation/) has a separate pinned Lake environment. Run its build and audit inside `sparse-outlier-deflation/`.

The [MF-31 project](positive-stability/) has a separate pinned Lake environment. Run its build and audit inside `positive-stability/`.

The [RA-17 project](low-rank-recovery/) has a separate pinned Lake environment. Run its build and audit inside `low-rank-recovery/`.

The [TR-05 project](tensor-condition-tails/) uses a separate Lake environment. Run its build and audit inside `tensor-condition-tails/`.

The [TR-31 project](alternating-secants/) has its own pinned Lake environment. Run its build and audit inside `alternating-secants/`.

| Library | Lean entry point | Build command |
| --- | --- | --- |
| `FR11` | [FR11.lean](quadratic-phase-retrieval/lean/FR11.lean) | `lake build FR11` |
| `RA18` | [RA18.lean](gtz-selection/lean/RA18.lean) | `lake build RA18` |
| `MF25` | [MF25.lean](polynomial-evaluation/lean/MF25.lean) | `lake build MF25` |
| `AC11` | [AC11.lean](sign-permanent/lean/AC11.lean) | `lake build AC11` |
| `SP03` | [SP03.lean](symplectic-ed/lean/SP03.lean) | `lake build SP03` |
| `RE03` | [RE03.lean](hodlr-query/lean/RE03.lean) | `lake build RE03` |
| `PF01` | [PF01.lean](subset-intersection/lean/PF01.lean) | `lake build PF01` |
| `IE27` | [IE27.lean](radau-disk/lean/IE27.lean) | `lake build IE27` |
| `TR03` | [TR03.lean](spectral-minimax/lean/TR03.lean) | `lake build TR03` |
| `Nystrom` | [Nystrom.lean](spectral-minimax/lean/Nystrom.lean) | `lake build Nystrom` |
| `TridiscBohr` | [TridiscBohr.lean](tridisc-bohr-radius/lean/TridiscBohr.lean) | `lake build TridiscBohr` |
