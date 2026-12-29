### Affected entry

[TR-05 — Infinite mean condition number in every identifiable tensor format](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-05/README.md), status check of 10 September 2026. This is a draft for an issue. It has not been submitted.

### Correction or result

Retain **Partially resolved**. The statement quantifies over all orders at least three, mode sizes at least two, and ranks at least two subject to generic complex identifiability. The input is real, weighted by the Gaussian of the tensor under intrinsic Euclidean volume. The output is the ordered tuple of actual summand tensors with its product Frobenius norm, up to isometric permutations.

The accompanying manuscript gives additional partial results. One example is the generically identifiable family $(3,4t,4t,8t+2)$ at rank $24t^2+3t-2$ for integers $t\ge7875$. It gives infinite mean and a lower bound of order $T^{-2/3}$ for the strict tail. The reduced-format dimension test fails. A separate computer-assisted result gives the same conclusions in every admissible format if $r\le40$ or the ambient dimension is at most 1024. The tail is asymptotic to a positive constant times $T^{-2/3}$ at rank two and for all identifiable matrix pencils. The first-moment conclusion in those last cases is prior work.

The unresolved part includes ranks outside the known coverage for which the projected tangent or cubic rank test has not been established. We do not infer that every point outside one sufficient criterion is open.

### Evidence

* The original benchmark is [Beltrán, Breiding and Vannieuwenhoven, Theorems 1–2 and Conjecture 1](https://doi.org/10.1007/s10208-022-09551-1).
* Please consider recording two recent reports as claims. [Pullagurla, Theorems 1, 2 and following results](https://doi.org/10.5281/zenodo.25593538) gives the tangential-join test and several families including rank three. [Zer0codestuff, Sections 3–5](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/3a4b8daaaa5247f9b2cfbd6fd492720f7422ce7a/results/tensor-mean-condition-number-perfect-and-bounded-rank/PROOF.md) treats perfect formats, a stronger test with the cubic direction, and rank up to 25 or ambient dimension up to 512. Their broader coverage and assumptions are discussed in the [search notes](literature/README.md).
* See [Cancellation, matrix pencils and the tails of the tensor decomposition condition number](tails.pdf). The new large four-mode example is the corollary in [the transfer argument for additional modes](geometry/more_modes.tex), followed by comparisons with the earlier tests. It uses a confluence of two labels and a construction one rank higher to obtain generic uniqueness. The [finite enlargement](computation/census.tex) uses exact nonzero minors and an inheritance argument. The [tail exponent](geometry/tails.tex) follows from truncation and a real triangular pencil Jacobian together with [constructible integration](geometry/asymptotic.tex).
* [Semantic audit](SEMANTICS.md) and [formal statements](Audit.lean). The Lean results include lower bounds under explicitly stated hypotheses. Theorems on subfamilies and the imported background on the angular problem do not give a Lean proof of TR-05.

The accompanying work was generated and checked with AI assistance. No independent human review or peer-reviewed publication of these new results is represented. The local evidence links refer to this package. For an external issue they should point to a public pinned copy supplied by the contributor.

### Rating implications, if any

No change proposed.
