# Proposed MF-25 catalogue update

[Paper](sharp.pdf) · [Proof sources](Transfer/) · [Statements and axiom audit](logs/axioms.txt) · [Reproduction](README.md)

## Status

The [MF-25 catalogue](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md) credits the sharp equivalent $m^2-d(m)\sim m^2/\log_2m$ and the strict upper bound from ten products to [Minrui Xu and Zemao Wang](https://doi.org/10.5281/zenodo.25578336). Both have been replayed in the forward-span model. The original study of Jarlebring and Lorentzon, Danilo Hernandez's asymptotic construction, Minrui Xu's six-product results, and Ashhad Khan's earlier obstruction are cited in the manuscript.

## Proposed addition for review

A Lean development proves superadditivity $d(m+n)\ge d(m)+d(n)$ for $m,n\ge1$. The proof shares one quadratic gate, subtracts the constant term before real factorization, and passes to the closure of the exact-degree outputs. A finite obstruction extends the non-strict bound $d(m)\le m(m-1)$ to all $m\ge8$, giving $d(8)\le56$ and $d(9)\le72$. The strict inequality for $m\ge10$ is due to Xu and Wang. An adjustment of their construction gives the eventual upper bound $m^2/(\log_2m+\log_2\log_2m-10)$ on the deficit.

The same project gives an exact arithmetic algorithm for the function. A universal circuit is expressed with integer polynomial coefficients in the scalar parameters. Elimination by real sign determination gives an exact membership tree. A second projection detects an open set of rejected targets. The resulting finite sum and product is proved equal to $d(m)$ for every $m$. The procedure is expensive. Determining the sixth value numerically and finding a simple closed formula remain open in this work.

## Checks and limitations

* The compact expression uses $m^2+4m-6$ real slots for $m\ge2$. The first two gates span $1,X,X^2,aX^3+bX^4$. Neither $a$ nor $b$ is required to be nonzero.
* Only strict branches and identically zero tests survive the open-rejection test. The coefficient restriction includes every row above the target. Singular and unbounded parameters need no separate limiting assumption.
* The finite sieve at eight and nine was checked by Lean with kernel reduction. A different integer enumeration is included with its proof and output.
* The general formula includes no assumption of real density of a particular chart, no rank-based sufficiency hypothesis, and no monotonicity in the target degree. It verifies $d(6)=30+2\beta$ for a specified computable bit. Neither the three-chart union nor any single chart was proved dense at degree 32.
* GPT-6 through OpenAI Codex and two subagents produced the new work. The sources identify the prior proofs reused. No independent human review or submission has been undertaken. This text is a draft for review.
