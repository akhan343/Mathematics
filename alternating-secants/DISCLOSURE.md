# Attribution, AI assistance and review

Prepared December 29, 2026.

The user specified the research question, the mathematical target and the verification standards. GPT-6 through OpenAI Codex generated the proposed proof, mathematical text, Lean development, computation programs, witnesses and draft reporting materials. Several Codex agents contributed to the searches, formal proofs, replay programs and reviews. The declaration in [the paper](secants.tex) records this assistance. No natural person is named as an author on the basis of the account name, and no endorsement by an institution or a repository is implied.

## Prior mathematical contributions

* [Baur, Draisma and de Graaf](https://doi.org/10.1080/10586458.2007.10128997) formulated the four-exception classification and used computations and constant-weight codes. The target dimensions and the four exceptions were known.
* [Catalisano, Geramita and Gimigliano](https://arxiv.org/abs/math/0208166), [Abo, Ottaviani and Peterson](https://arxiv.org/abs/0901.2601), [Boralevi](https://rendiconti.dmi.units.it/volumi/45/011.pdf) and the other sources in [the bibliography](references.tex) developed the geometry, small cases and propagation techniques. The Jacobian criterion, Terracini's lemma, the exterior-power basis and finite-field lifting are standard.
* The interpolation strategies build on the codimension-six method and on the lattice methods described by [Torrance and Vannieuwenhoven](https://arxiv.org/abs/2005.12436). Their step and count for cubic Chow varieties are explicitly acknowledged. The two tangent problems require distinct verifications.
* The exchange argument builds on [Blomenhofer and Casarotti](https://arxiv.org/abs/2312.12335) and [their work on heterogeneous joins](https://arxiv.org/abs/2509.10443). A claim of priority for generic stationarity itself would be unjustified.

The proposed contributions include the specific residual recurrences for exterior cubes, mixed interpolation schemes, the use of exceptional and intersecting configurations to distribute the columns of a hyperplane cut, the allocations and numerical bounds, the resulting classification and the formal verification. The [search history](notes/search.md), [classical ranges](notes/tr31-classical.md), [recent search](notes/tr31-recent.md) and [library audit](notes/tr31-lean.md) record limits on the originality check. Failure to find a prior resolution cannot prove priority.

## Software and formalization credit

Mathlib and Tau Ceti are imported as pinned dependencies. Their original project licenses and authorship apply. The formal smoothness proof in [JacobianDerivation.lean](lean/TR31/JacobianDerivation.lean) adapts the method of [OpenAI math, FieldDerivation, revision 0364b3e06d1c](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Shared/FieldDerivation.lean). This project fixes the base field, uses a lift from a polynomial evaluation over a subalgebra and the second projection, and derives the converse for the generated field. A copy of the upstream [Apache 2.0 license](third_party/OpenAI-math-LICENSE) accompanies this attribution. No new distribution license for the entire research project was selected on behalf of the user.

## What has and has not been reviewed

* [The first mathematical review](notes/referee.md) assessed the external proof, examined code, and sampled determinants. [The repeated-cut review](notes/chain-audit.md) checked the new inequalities, the degree-four variation and the tree inventory. These are additional AI reviews within the same collaboration. They have access to the same files and share a model family.
* The [target review](notes/fidelity.md) traced the statement to the exterior definitions and recomputed the small minors. The [kernel review](notes/kernel-review.md) inspected the certificate arithmetic, elaborators and indexing. A further reading of the manuscript led to clarifications of the direct sums in limiting spans and the reserve in repeated cuts. These checks were AI-assisted.
* [The semantic comparison](REPORT.md) and [geometry audit](notes/geometry.md) describe exactly what is stated in Lean. The [verification notes](notes/verification.md), [binary audit](notes/binary.md), [orbit audit](notes/orbit-audit.md) and [forest audit](notes/forest-audit.md) describe separate programs for checking the data. The programs use different implementations and read common input certificates.
* No external human referee has reviewed the proof in this work session. An [independent kernel](notes/checking.md) checked selected exported proofs. No full second-kernel replay, acceptance by a journal, endorsement by the OpenProblemsInNLA maintainers, or public deposit is claimed. The scripts for the Lean build, axiom audits and separate kernel replay permit a reviewer to repeat the checks.
