# [TR-31] Proposed affirmative resolution of the four-exception conjecture

Draft for the [correction or resolution issue template](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/.github/ISSUE_TEMPLATE/correction_or_resolution.md), prepared on December 29, 2026. No issue or pull request has been submitted. Before posting, replace the local links with the corresponding paths at a public, immutable revision.

### Affected entry

[TR-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-31/README.md), the full statement under “Problem statement”. The primary source is Baur, Draisma and de Graaf, [Conjecture 4.1](https://doi.org/10.1080/10586458.2007.10128997).

### Correction or result

The proposed status is **Solution claimed**, pending review of the submission. The claimed answer is affirmative for every admissible triple over the complex numbers. The problem ID, definition of the cone, Zariski closure, affine dimension and all parameter restrictions stay unchanged.

For each integer triple with exterior degree at least three, vector dimension at least twice that degree, and a positive number of summands, the claimed dimension is

```math
\dim Y_s=\min\left\{\binom{N}{p},s\bigl(p(N-p)+1\bigr)\right\}
```

except at the following four triples.

| Exterior degree | Vector dimension | Summands | Expected | Actual |
|---:|---:|---:|---:|---:|
| 3 | 7 | 3 | 35 | 34 |
| 4 | 8 | 3 | 51 | 50 |
| 4 | 8 | 4 | 68 | 64 |
| 3 | 9 | 4 | 76 | 74 |

No extra hypothesis or finite cutoff occurs in the claimed theorem. There is no claim here about other base fields, real typical ranks, or numerical conditioning.

### Evidence

See [Secant dimensions of Grassmannians and the four exceptional alternating tensor formats](secants.pdf), Theorem 1.1 on page 1, the [source](secants.tex), the [semantic audit](REPORT.md) and the [disclosure](DISCLOSURE.md).

The method compares Krull dimension with generic Jacobian rank. Critical ranks suffice by independence and filling. In degree three, a finite graph of interpolation problems yields progressions covering all nine residue classes. The higher-degree construction uses hyperplane limits with carefully chosen one- and four-column transfers. The first transfer exploits the defect at three four-planes in dimension eight. Pairing two spaces with a common exterior factor then supplies free decomposable vectors. A prefix bound for general translates handles the large formats. The remaining finite tests use exact determinants and inequalities. The universal upper bounds at the exceptional triples are separate from these lower-bound tests.

#### Lean proof and verification evidence

The formal target is [`TR31.FourExceptionConjecture`](lean/TR31/Geometry.lean). The declarations to check are [`TR31.four_exception` and `TR31.defective_iff`](lean/TR31/Resolution.lean). The latter lists the exceptional set without referring to the prediction function. [`TR31.integral_certificate`](lean/TR31/Minors.lean) specifies a witness for the attained rank. The toolchain is Lean 4.37.0-rc1. The [manifest](lake-manifest.json) pins Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Tau Ceti at `e0e414ce57522ba17560057ad0d7f2edab91bf0c`.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Audit.lean
lake env lean Walk.lean
lake env lean Statements.lean
python3 code/audit_dependencies.py
```

On December 29, 2026 we checked the project with Lean 4.37.0-rc1. The [standalone build](logs/clean-build.log), [axiom audit](logs/axioms.log), [transitive graph audit](logs/dependencies.log) and [printed definitions and statements](logs/statements.log) all passed locally. The project uses exactly the three stipulated standard axioms. A separate Rust checker [replayed selected proof groups](notes/checking.md), including all four exceptional dimensions.

The [project instructions](README.md) describe the logs and separate replay programs. See the [source-level audit](notes/fidelity.md), [certificate review](notes/kernel-review.md) and [AI disclosure](DISCLOSURE.md). No check by the catalog maintainers or human peer review is claimed. Please review the exact source revision, statements and transitive axioms before considering a stronger status under the [contribution rules](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).

The attached sources and logs are local evidence. Once a public revision exists, the canonical problem entry, resolution notice and archive can point to the same revision, theorem and audit. The proposed change leaves the original problem and parameters intact.

### Rating implications, if any

No rating change is proposed. If the resolution is accepted, retain the original ID and question and preserve the ratings as historical assessments under the [resolution procedure](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/RESOLVED.md#recording-a-new-resolution).
