# Hexagon deposit materials

**Draft for a human contributor. No upload has been made.** The separate `hexagon-source.zip` is a pdfLaTeX source bundle. Its root document is [phase-retrieval.tex](phase-retrieval.tex). The full standalone project contains code and logs and should be kept separate from the TeX upload.

## Proposed metadata

**Title**  
Quadratic phase retrieval in low dimensions and embeddings of projective space

**Mathematical subjects**  
Primary 42C15. Secondary 15A63, 57R40, 15A60, 68V15.

**Keywords**  
Generalized phase retrieval, self-adjoint quadratic measurements, symmetric bilinear maps, real projective space, quaternionic constructions, Clifford systems, formal verification.

**Abstract**

We study recovery of an arbitrary real or complex vector from self-adjoint quadratic measurements, with unknown norm and global phase ambiguity. For every integer $n\ge2$ we prove $m_{\mathbb R}(4n-1)\le m_{\mathbb R}(4n)\le8n-4$, permitting positive definite integer matrices. In dimension eight we give an integral signed sum-of-squares certificate with a spectral decoder and construct a rational embedding of $\mathbb{RP}^7$ into $\mathbb R^{11}$. In dimension seven twelve ternary matrices suffice, and twelve measurements are necessary under a nonzero infinitesimal rotational symmetry. We prove universal obstructions for polynomial quotient constructions, give a direct integral proof that $m_{\mathbb C}(4)=10$, and determine sharp measurement counts under a prescribed stability constraint over both fields. The principal mathematical statements have been verified in Lean 4. The unrestricted minimum in real dimension seven remains open.

**Claim type**  
Partial progress on FR-11. No claim of resolving the all-dimensional problem. The numerical experiments are exploratory.

**AI disclosure**

GPT-6 was used through OpenAI Codex with parallel agents for mathematical research, manuscript generation, Lean formalization, computational discovery, and verification. The initiating request specified the generalized model, called for an eleven-measurement search in dimension seven and required a machine-checked proof. The proofs have been checked locally with Lean and Mathlib. No independent human assessment of correctness or priority is represented.

## Deposit checklist

The [Hexagon information page](https://hexagonmath.org/about) was consulted on December 27, 2026. It describes a pdfLaTeX submission process linked to contributor ORCID records. AI systems cannot be listed as contributors. Code is excluded from the TeX upload.

1. Review the mathematical claims, references and AI disclosure. Confirm the human contributors and their permission. Replace the descriptive project byline with the authorized byline and update the PDF metadata before a named deposit.
2. Choose the distribution license and provide ORCID details in the submission interface. No personal information, contributor authorization or license selection is presumed here.
3. Recompile with `latexmk -pdf -halt-on-error phase-retrieval.tex`. Rebuild the TeX archive after any changes with `python3 code/package.py`. Submit the TeX-only archive. It contains the input files for the tables and references.
4. Keep the formalization available as a separate research artifact. If a public location for it is approved, provide a link in a form supported by Hexagon. The full repository archive contains the audit and reproduction instructions.

This document is a proposed deposit record. No contributor account, upload, license acceptance, external link or permanent record has been created.
