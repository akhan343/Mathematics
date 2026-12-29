# Proposed update to FR-11

**Suggested status — Partial progress. Keep the problem open.** Draft for review, 27 December 2026. [Problem entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/frames-and-matrix-designs/FR-11/README.md) · [Manuscript](phase-retrieval.pdf) · [Formal results](lean/FR11/Results.lean) · [Axiom audit](logs/axioms.txt)

## Suggested text for the repository

The accompanying development gives $m_{\mathbb R}(4n-1)\le m_{\mathbb R}(4n)\le8n-4$ for all $n\ge2$. Positive definite integral matrices exist at these budgets. The general construction uses quaternionic linear functionals and counts parameters separately for quaternionically dependent and independent pairs. An explicit series supplies algebraically independent coefficients. The rounding argument gives integral existence. At eight real coordinates the paper gives two small integer constructions and a positive definite variant. One construction has a signed sum-of-squares certificate, an exact measurement-radius identity and a spectral least-squares decoder.

At seven real coordinates there is a new twelve-row example with entries in $\{-1,0,1\}$. Twelve is optimal if the measurement span admits a nontrivial infinitesimal rotational symmetry. Any counterexample with at most eleven outputs has only finitely many orthogonal symmetries of its measurement span. Several other structured classes admit matching lower bounds. The unrestricted interval remains $10\le m_{\mathbb R}(7)\le12$.

For complex dimension four, ten explicit Hermitian matrices suffice and nine are impossible. The latter statement is proved by an integral obstruction without importing a nonembedding theorem. The manuscript also determines the exact cost of a specified lower stability bound for both fields. The stability constraint changes the optimization problem.

## Scope and prior work

The measurements allow arbitrary self-adjoint matrices. All signals, including zero, are covered. One complex-valued expression in the real designs counts as two outputs. The norm is unknown. A nonzero positive semidefinite matrix of rank two may lie in a successful kernel. The proof tracks the signs of the nonzero eigenvalues.

* [Wang and Xu](https://arxiv.org/abs/1605.08034) provide the real benchmark $2d-1$ for odd $d$ and $2d-2$ for even $d$, with exact families at a power of two plus one or two. The new family saves one and two outputs, respectively, in the indicated residue classes. [Frick](https://arxiv.org/abs/2609.26723) gives the previous $2d-2$ benchmark for definite families in even dimensions at least four.
* [Matthew J. Colbrook](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11) already attained twelve on seven real coordinates in September 2026. That achievement is reproduced here with credit. Adding a scalar to his cubic quotient gives thirteen on eight. The new unrestricted twelve on eight improves that consequence.
* [Xu's later survey](https://arxiv.org/abs/2506.17572) states its principal complex range for $d>4$. There is relevant earlier work on [quantum tomography](https://arxiv.org/abs/1109.5478) and [Pauli measurements](https://arxiv.org/abs/1601.05379). No historical priority is claimed for the number ten at complex dimension four. The value eleven for [rank-one complex phase retrieval](https://arxiv.org/abs/2607.27719) concerns a restriction on the measurements.

## Verification map

Append the names below to `FR11.`. The [audit](Audit.lean) includes the main reports. The additional reports from [GeneralAudit](lean/FR11/GeneralAudit.lean) are in the [build log](logs/build.txt).

| Claim | Lean declarations and scope |
| --- | --- |
| Definitions and attainment | `quad`, `Phase`, `Retrieves`, `Feasible`, `minimum`, `minimum_feasible`, `feasible_iff` |
| Equivalent tests | `retrieves_iff_nonsingular` for real symmetric matrices, `retrieves_iff_kernel`, `differenceCone_iff_inertia`, `retrieves_iff_inertia` over either field |
| Unrestricted thresholds | `real_initial`, `complex_initial`, `Fan.exact_power`, `Fan.exact_power_extra`, `no_nine_complex_four`, `complex_four` |
| Unrestricted new upper bounds | `real_improved`, `real_seven_eight`, `real_eleven_twelve`, `Hopf.Generic.explicit_specialization`, `Integral.integers` |
| Small matrices | `Eight.retrieves`, `Eight.definite_retrieves`, `Seven.retrieves`, `Hopf.Four.eight_retrieves`, `Rotation.Example.retrieves`, `Rotation.Example.coefficients`, `Pauli.complex_four_le` |
| Restrictions in dimension seven | `Fan.seven_sharp` for two independent combinations killing a common five-space, `Fan.triple_seven` for three killing a common four-space, `Rotation.Example.sharp` for a nonzero skew generator, `Rotation.finite` for finiteness, `Rotation.nilpotent_lower` for a nonzero nilpotent generator, `SignCube.lower` for the binary grading |
| Other exact costs | `Fan.oneRank_exact`, `Fan.triple_hyperplane`, `Fan.triple_full`, `Fan.eleven_sharp`, `Fan.reflection_exact`, `Fan.PairSign.sharp`, each with the restrictions in the statement |
| Products | `Colbrook.retrieves`, `Colbrook.margin`, `Colbrook.hyperplane_exact`, `Colbrook.extra_exact`, `Products.real_hyperplane_obstruction`, `Products.extra_obstruction`, `Quintic.eleven`, `Quintic.twelve` |
| Normalized optimization | `RealStability.minimax`, `Stability.minimax`, `RealStability.stable_retrieval_iff`, `Stability.stable_retrieval_iff`, profile theorems in the respective namespaces |
| Recovery and stability | `Eight.nearest`, `Eight.noisy`, `Eight.exact_recovery`, and the corresponding `Stability` results for complex four |
| Integral certificates | `Integral.feasible_iff_integer` for both fields, `Grid.criterion` and `Grid.Passes.gain` for real families |

## Suggested independent checks

1. From the standalone directory, run `lake build` followed by `lake env lean Audit.lean`. Review the quantifiers in [Basic.lean](lean/FR11/Basic.lean) and [Results.lean](lean/FR11/Results.lean).
2. Run `./check.sh data` after installing [the Python dependencies](requirements.txt). Confirm the two independent expansions of the ternary example, the signed tensor identities and the Colbrook digest. The twelve auxiliary rows in the signed certificate are excluded from the measurements.
3. Review the argument on the four-dimensional box in the paper and compare with [Four.lean](lean/FR11/Four.lean). Compare the lower and upper model conventions.
4. Check the comparison with the latest literature before assigning priority. No human peer review or independent repository endorsement has been obtained.

The projective closed embeddings and radial derivative statements are formal. The smooth manifold interpretation and the mass equipartition application use additional written arguments. Numerical discovery, historical claims and the external bounds quoted for larger complex dimensions are outside the Lean audit.

GPT-6 through OpenAI Codex with parallel agents produced this draft, the paper, the code and the formal proofs. No external submission has been made.
