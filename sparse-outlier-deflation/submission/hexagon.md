# Hexagon deposit materials

Prepared locally on 30 December 2026 using [Hexagon's deposit information](https://hexagonmath.org/about) and [submission guidelines](https://hexagonmath.org/guidelines). No upload, account action, ORCID association, license grant or acceptance of terms has been performed.

## Metadata

**Title**  
Sparse outlier deflation in exact arithmetic

**Subjects**  
Numerical linear algebra, randomized algorithms. MSC 2020 65F08, 65F10, 68W20.

**Keywords**  
Sparse linear systems, spectral outliers, preconditioning, ridge leverage scores, Lean 4, KE-01.

**Abstract**  
Suppose all but the largest $k$ singular values of a nonsingular sparse matrix lie within a factor $\kappa$ of the smallest. We give a randomized algorithm for a relative residual of at most $\varepsilon$ with probability at least $0.99$. Its worst-case cost is $\widetilde O(N\kappa+k^2)$ exact arithmetic operations, where $N$ counts input nonzeros. This implies the proposed bound in KE-01. The algorithm encodes many right hand sides in one exact register. It decodes a small matrix of moments after sparse products and fast transforms. A second encoding permits repeated applications of a rounded small inverse in nearly linear work. The resulting preconditioner is nonlinear. We bound the propagated errors and use exact certificates to control the cost on failed random paths. The argument requires unrestricted precision and gives no bit complexity or floating-point stability guarantee. We also give alternatives that avoid packing. Lean 4 checks the quadratic outlier bound for a variant with explicit work charges and finite fair-coin trees.

## AI disclosure

GPT-6 through OpenAI Codex developed the candidate arguments, wrote the manuscript, generated the new Lean proofs and numerical experiments, and performed internal reviews using separate agents. The problem specification and research objectives were supplied by the requester. Prior work, including Sidney Holden's partial results and the adapted ATLAS formalization of conjugate gradients, is credited in the paper and source distribution. Human peer review and independent external verification are pending. The paper includes an unnumbered disclosure immediately before the references.

## Files and human decisions

* `hexagon-source.zip` contains the pdfLaTeX sources with `deflation.tex` at the archive root. `deflation.pdf` in the project root is the reference rendering. The paper uses a self-contained bibliography.
* `lean-supplement.zip` contains the formal project, dependency manifest, upstream attribution, verification logs and reports. The repository can host Lean files as ancillary material. It does not certify them. The full source archive additionally contains the computational study and input files.
* The responsible human depositor must review the accuracy and attribution, supply authorized contributor names, contact details and ORCID information, and choose the distribution license. Add the approved contact details at the marked line in `deflation.tex` and regenerate the paper and package. AI systems are disclosed in the text and omitted from the contributor list.
* Keep the precision qualification in the abstract. The main issues for referees are unrestricted real-register precision, elimination of dense intermediate blocks, accumulation of nonlinear errors, worst-case work after failed sketches and the elementary cost interpretation of the Lean kernels. See `docs/independent-audit.md`.
* Before posting `issue.md`, attach the paper and source or replace references to attachments with permanent links to the reviewed version. Include the immutable revision or archive digest. Do not imply a catalog rerun before it occurs.
