# MF-25 follow-up for review

[Manuscript](frontier.pdf) · [Source](frontier.tex) · [Reproduction](README.md) · [Formal statements](logs/statements.txt) · [Previous catalogue proposal](../OPENPROBLEMS.md)

## Proposed catalogue update

In the [real, same-degree formulation](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md) of Jarlebring's problem, the accompanying draft proposes the quantitative estimate

$$m^2-d(m)=\Theta(m^2/\log m).$$

The upper bound on the deficit comes from choosing parameters in [Hernandez's construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md). The matching order in the other direction uses a count of parameters, the high-degree part of the circuit Jacobian and a projective specialization argument. This result concerns the error term in the already established limit. The proposed proof needs independent mathematical review.

The seven-product maximum is reduced to $42$ or $44$. A program whose two consecutive products both have degree $24$ gives a degree-$42$ neighborhood and hence exact evaluation at that degree. A separate exclusion rules out $43$ and all degrees above $44$. At $44$, after removing proper algebraic exceptional sets, the question reduces to the density of one real polynomial map on a half-space in $39$ variables. For every $q$ of degree at most $44$, $X^{44}+u q$ is evaluable with seven products for sufficiently small real $|u|$, with the allowed size depending on $q$. Further bounds are $52\le d(8)\le57$, $66\le d(9)\le73$ and $d(10)\le92$.

For each fixed budget the draft gives a finite formula in rational arithmetic for the maximum. The direct computation is too large to decide the remaining cases at six and seven. [Xu's six-product alternatives](https://doi.org/10.5281/zenodo.24690891) are unchanged. The earlier [general disproof](../degree-obstruction.pdf) of $d(m)=m(m-1)$ for $m\ge19$ is independent of the new asymptotic argument.

## Audit of the arguments

### Model and quantifiers

* The [formal model](../lean/MF25/Model.lean) allows arbitrary real linear combinations and at most $m$ nonscalar products. The [universal family](../lean/MF25/GenericExact.lean) represents every such program. The degree slice is imposed on parameter space before taking its polynomial image. The full coefficient topology includes all coefficients through the target degree.
* The implication from dense approximation to generic exact evaluation uses real semialgebraicity of **the image**. The absence of an equation on outputs alone would be inadequate. The half-line of real squares is an elementary counterexample to that weaker inference.
* There are two different directions of algebraic containment. In the upper bounds a proper hypersurface contains all attainable vectors. In the coverage criterion a proper hypersurface contains all missed vectors. There are semialgebraic sets for which neither containment holds.
* The first critical-point test fixes a target before taking the small parameters. It bounds the scalar parameters for that one target. Sequences of different targets can have unbounded witnesses. The [compactness proof](../lean/MF25/Attainment.lean) and [escape test](logs/escape.txt) address this distinction.
* The second calculation samples strict sign regions. The critical equations are used over the reals via signatures of symmetric trace forms. Multiplicities and conjugate complex points are handled in the trace identity. A generic sign test can ignore a proper algebraic exceptional set only because any missed open region remains nonempty after removing it. Lean proves this last implication as **MF25.sign_test**.
* The maximum is taken over every degree in a finite interval. The argument never assumes that all degrees below a covered degree are covered. The bound on the interval is independent of the sign algorithm.

### Upper bounds

* [The finite counts](bounds.tex) allow repeated leading sums, canceled products, redundant gates and out-of-order pivots. The [Lean proof of necessity](../lean/MF25/Validity.lean) and [gap proof](../lean/MF25/Gap.lean) cover arbitrary programs. A surviving history makes no assertion of real solvability.
* The independent [enumeration](logs/screen43.txt) starts with 13 histories at 43, 10 at 44 and one at 45. The gap condition leaves three at 44. Two have an additional loss because the pair of degree-16 products is represented by an affine line. This last dimension argument is in the paper. The resulting degree-44 family has positive $T$. Taking $T<0$ would lose the two-product real factorization.
* The stricter counts giving 57, 73 and 92 are [Python calculations](logs/bounds.txt) with a written proof of the tests. The unconditional upper bounds formally reduced by Lean at budgets 4 through 8 are 12, 20, 32, 44 and 58. No claim of a completed kernel enumeration at budgets 9 or 10 is made.

### Constructions and verification

* The [two-product identity](constructions.tex) recovers both registers by adding and subtracting the two computed products and dividing by free real scalars. The separate summands in the formulas for those registers cost no additional product slots. The integer verifiers require positive $T$ throughout the parameter box.
* The proof checks a uniform bound on a whole target neighborhood. Full rank at an isolated output would only yield a neighborhood there. The four boxes centered at monomial targets support a global dilation argument. The 59 other boxes support line-dependent segments at degree 44. The weighted dilations of a general target can approach the monomial along curves outside those segments.
* The [integer checks](logs/boxes.txt) recompute polynomial values, derivatives, residual inequalities and Taylor majorants. An additional [independent modular calculation](logs/crosscheck.txt) uses reverse differentiation to compare the original circuit formulas with the charts. Modular agreement is a diagnostic for transcription and implementation mistakes.
* The floating-point searches informed the choice of centers and columns. The [seed replay](logs/discovery.txt) reproduced the five integer inputs exactly. Floating-point rank tests and unsuccessful searches are absent from the exclusion proofs.

### Review priorities for the asymptotic estimate

1. In the [Jacobian argument](dyadic.tex), the formal parameter columns are unrestricted. Extension of derivations in characteristic zero gives every low monomial, including zero components above the target degree. Four kernel directions per active gate follow from constants and rescaling. The argument that counts a lost block of columns avoids adding overlapping kernel losses.
2. The [specialization](logdeficit.tex) records spaces and input lines, then projects between projective varieties. Dimensions are computed on the original loci over the algebraic closure of the rationals. An exceptional fiber can be larger than the generic fiber. The argument needs only lower bounds on its dimension. After specialization a product may be redundant. Closed incidence keeps it inside the next space, which suffices to retain its degree as a pivot.
3. The late auxiliary space is recorded on a Grassmannian with its dimension fixed. The rank bound on projected products is closed by minors. The specialized flag need not be produced by an actual circuit. No implication from complex dominance to real density is used.
4. A designated gate can depend on earlier random choices through its available pairs. The collision argument uses an upper bound on the conditional mass of each pair. The induction separates coincidences of sample indices from additive collisions among distinct positions. The final set with distinct nonzero differences is obtained by deleting one point per remaining nontrivial additive coincidence.
5. The asymptotic lower estimate uses the degree achieved by the source construction at the selected parameters. Discarding its nonnegative summand is a numerical lower bound on the maximum. It is unnecessary to claim attainability at the smaller integer. The leading constant of the deficit remains undetermined.

## Verification and disclosure

The [standalone build](logs/standalone.txt), [axiom log](logs/axioms.txt) and [audit](logs/audit.txt) document the Lean checks. The project audit covers 579 declarations in 17 modules. Its allowed axioms are propext, Classical.choice and Quot.sound. The theorem **MF25.seven_alternatives** depends on the degree-42 monic box as an explicit hypothesis, proved by the external integer calculation and the written contraction argument. The logical existence of finite sign tests is formalized. Their construction by Hermite matrices, the asymptotic argument and the full external computations are outside Lean.

GPT-6 through OpenAI Codex produced the new mathematics, proofs, manuscript and code. Two Codex subagents investigated the upper bounds and constructions. The resulting checks and audit are AI-assisted. No independent human review, priority determination or endorsement has been recorded. The manuscript is unsigned and includes a declaration immediately before its references. No report has been sent and no paper has been submitted.
