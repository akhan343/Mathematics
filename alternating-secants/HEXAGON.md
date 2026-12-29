# Hexagon deposit draft

**Title**  
Secant dimensions of Grassmannians and the four exceptional alternating tensor formats

**Suggested subject**  
Algebraic geometry. Secondary subjects include multilinear algebra, computational mathematics and formal verification. MSC 2020 codes 14N07, 14M15, 15A75, 68V15.

**Abstract**  
We give a computer-assisted proof of the Baur–Draisma–de Graaf conjecture on secant dimensions of Plücker-embedded Grassmannians. Over the complex numbers, in exterior degree at least three and vector dimension at least twice the degree, the only defective affine secant cones have parameters (3,7,3), (4,8,3), (4,8,4) and (3,9,4), of dimensions 34, 50, 64 and 74. A one-column transfer uses the defect of the third secant of the Grassmannian of four-planes in dimension eight. A second hyperplane cut supplies independent simple vectors. An estimate for general translates then gives the dimension formula uniformly in all degrees at least seventeen. For lower degrees we use mixed interpolation, a finite graph of cubic residual problems and a finite recursion of subspace configurations. The accompanying Lean 4 development proves the full classification, with a separate theorem characterizing strict defect by the four triples. The files also contain exact specializations and independent certificate checkers.

**Prior work and scope**  
The problem, the four exceptional dimensions, the tangent method, previous codimension-six induction and the stationarity argument have antecedents listed in the paper. The full classification, the particular transfers and allocations, the finite recursions and their formal verification are the subject of this submission. See [disclosure](DISCLOSURE.md) and [search log](notes/search.md). This is an AI-assisted preprint awaiting independent review.

**Submission source**  
Use `hexagon-tex.zip`. The main file is `secants.tex`. It is a pdfLaTeX project with local inputs and an inline bibliography. The separate [PDF](secants.pdf) is for preview. The full verification package belongs in a public repository with a fixed revision linked in the deposit metadata. The Lean sources exceed the platform's ordinary expanded-file budget. The TeX package is self-contained for typesetting.

**Contributor actions that remain personal**  
The [Hexagon instructions](https://hexagonmath.org/about), consulted December 29, 2026, describe ORCID, consent, license selection and the permanent nature of a deposit. Only the actual human contributors can decide on attribution, authorize deposit and select the public license. No personal identity or affiliation was inferred. The source has no author line. The declaration identifies the AI system and its work, and the AI system is not listed as a contributor. No public submission, licensing choice or certification on behalf of a contributor has been made.
