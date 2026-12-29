# A degree obstruction for polynomial evaluation with a fixed product budget

**December 26 update.** The [verified formula and sharp deficit](sharp/README.md) project proves the Xu–Wang equivalent $m^2-d(m)\sim(\ln 2)m^2/\ln m$ in this model. It adds an executable sum and product for every budget, superadditivity for positive budgets, a refined eventual construction and upper bounds $d(8)\le56$ and $d(9)\le72$. The numerical decision at six remains open. [Paper](sharp/sharp.pdf) · [Lean](sharp/Transfer.lean) · [Axiom audit](sharp/logs/axioms.txt) · [Source archive](polynomial-evaluation-source.zip). The new development has its own Lake project inside `sharp`. Use its [build instructions](sharp/README.md#reproduction) for these theorems.

**December 21 follow-up.** [The second-order deficit in polynomial evaluation](frontier/frontier.pdf) gives a conventional proof draft for $m^2-d(m)=\Theta(m^2/\log m)$, a finite arithmetic formula and bounds at budgets 7 through 10. [Verification scope and reproduction](frontier/README.md) explain which results are checked by Lean and which use external proofs. The exact choices at six and seven remain open. The logs in this directory concern the earlier paper. [Current audit](frontier/logs/audit.txt) · [Latest axiom log](frontier/logs/axioms.txt) · [Combined source archive](polynomial-evaluation-source.zip).

**MF-25 Conjecture 1 is false.** For every $m\ge19$, the Lean development proves
$$
d(m)\le m(m-1)-1.
$$
In particular $d(19)\le341$. For every $r\ge m(m-1)$ a nonzero rational polynomial in the coefficients vanishes on all degree-$r$ outputs with at most $m$ products. Put $\alpha=2^{1/(r+1)}$. The target $\sum_{i=0}^r \exp(\alpha^i)x^i$ lies at positive Euclidean distance from those outputs.

**The exact value of $d(6)$ is still open.** A separate computer-assisted proof gives an exact six-product segment through $x^{32}$ along every real line in coefficient space. The segment length can depend on the line. The proof uses an external integer certificate. Lean verifies the general disproof, the explicit obstruction and a complete conservative enumeration at six products. The optional replay of Minrui Xu's work proves the dichotomy $d(6)\in\{30,32\}$ in this model.

[Paper](degree-obstruction.pdf) · [AMS-LaTeX source](degree-obstruction.tex) · [Lean entry point](lean/MF25.lean) · [Formal statements](logs/statements.txt) · [Axiom log](logs/axioms.txt) · [Audit and literature](REPORT.md) · [Proposed catalogue report](OPENPROBLEMS.md) · [Hexagon notes](HEXAGON.md)

The problem is the [real, fixed-degree Euclidean formulation of MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md). The proof excludes **all** degrees at or above the proposed value in the stated range. It does not compute $d(19)$ exactly. Hernandez's asymptotic limit is compatible with this result.

## Run the checks

Use the supplied Lean toolchain via elan and the pinned Lake manifest. The standalone archive has its own Lake project. In the Mathematics checkout, the Lake root is the parent of this directory. The commands below use the directory containing this README unless otherwise indicated.

```sh
./check.sh
```

This builds `MF25`, audits the local Lean declarations, prints the principal axiom dependencies, and checks the integer and rational computations. It needs Python 3 with only the standard library. The first build needs the pinned Lean dependencies. With a fresh checkout, `lake exe cache get` at the Lake root can populate the Mathlib cache.

The separate Lean commands at the Lake root are

```sh
# In the standalone distribution
lake build
lake env lean lean/AuditMF25.lean
lake env lean lean/MF25.lean

# Or at the Mathematics repository root
lake build MF25
lake env lean polynomial-evaluation/lean/AuditMF25.lean
lake env lean polynomial-evaluation/lean/MF25.lean
```

[Versions](logs/versions.txt) include Lean 4.37.0-rc1, Tau Ceti `e0e414c` and Mathlib `31ce06e`. The corresponding records are the [fresh project build](logs/standalone.txt), [standalone checks](logs/standalone-checks.txt), [local axiom audit](logs/audit.txt), [workspace target](logs/lean.txt) and [workspace build and audit summaries](logs/workspace.txt). The independent project build reused the pinned dependency cache and started with no MF25 object files.

## Proof map

| File | What it checks |
| --- | --- |
| [Model](lean/MF25/Model.lean) | Real polynomial programs, free span operations, padding, exact degree, closure and an ultrapower construction of a generic output when there is no rational equation |
| [Parameters](lean/MF25/Parameters.lean) | Algebraic independence bound on field generators, recording a monic basis, encoding a vector modulo a specified member |
| [Gates](lean/MF25/Gates.lean) | Rescaling, removing scalar terms, arbitrary pivot drops and the high final factor remainder |
| [Growth](lean/MF25/Growth.lean) | Induction on every circuit, tracking the number of high pivots and a pair of growing degrees |
| [Main](lean/MF25/Main.lean) | `equation`, `noncoverage`, `maximum`, `upper`, `counterexample` and `conjecture_false` |
| [Witness](lean/MF25/Witness.lean) | Eisenstein irreducibility, algebraic independence via Tau Ceti, `explicit_counterexample` and `separation` in Euclidean distance |
| [Histories](lean/MF25/Histories.lean) | Coverage by the explicit 70-entry chronological pivot table, including possible losses and idle steps. The computation uses kernel reduction. |
| [Bridge](lean/Bridge.lean) | Optional third-party replay, circuit equivalence, the two possible six-product values and the remaining three-chart criterion |

## Arithmetic certificates

```sh
python3 -I code/five.py
python3 -I code/pivots.py
python3 -I code/verify.py
python3 -B code/crosscheck.py
```

* [five.py](code/five.py) recomputes the repository's degree-20 base-point arithmetic using fractions and its list of candidate degrees above 20.
* [pivots.py](code/pivots.py) enumerates ordered pairs by degree up to operand exchange, prints the 20 strict paths and five duplicate schedules, and checks the 70 chronological records against the table in the Lean source. The code also tests the general invariant on finite enlarged state spaces.
* [verify.py](code/verify.py) reads [axes.json](certificates/axes.json) and verifies every contraction inequality with integers. Each record is `[exponent, sign, chart_index, numerators]` in the parameter order of the paper, with denominator $2^{160}$. Exponent 31 uses the translated target. The reported pivot is the degree of the fifth product.
* [crosscheck.py](code/crosscheck.py) evaluates the actual six products, differentiates in reverse, interpolates at 33 points modulo $1\,000\,000\,007$ and compares with the integer arrays used by the verifier. It tests three malformed or corrupted certificates. This is an extra diagnostic.

The proof of the universal disproof requires none of these programs. [Integer log](logs/axes.txt) · [Independent arithmetic comparison](logs/crosscheck.txt) · [Enumeration](logs/pivots.txt) · [Five-product log](logs/five.txt)

## Reproduce the search

To reproduce the exact dyadic centers from [saved numerical starting points](certificates/seeds.json), run `python3 -B code/refine.py`. This rewrites `certificates/axes.json` using integer Newton steps. Then run the verifier. A byte comparison after this regeneration succeeded.

The floating-point search was run on Apple arm64 with Python 3.15.2, NumPy 2.5.5, SciPy 1.18.1 and Apple Clang 21. It uses the product rule for all 27 parameters and Levenberg–Marquardt iteration. The search is optional. With these Python packages available, run

```sh
work=$(mktemp -d)
mkdir "$work/seeds"
clang++ -O3 -std=c++17 -shared -fPIC code/jets.cpp -o "$work/jets.so"
python3 code/search.py "$work/jets.so" "$work/seeds" 20261220 320
python3 code/search.py "$work/jets.so" "$work/seeds" 731 3000 translated
python3 -B code/refine.py "$work/seeds"
python3 -I code/verify.py
```

The numerical solver can follow different paths on different platforms. [Axis search](logs/search.txt) and [translated search](logs/translated.txt) record the two runs. Their columns are round, exponent, sign, chart index and estimated base-10 logarithm of the condition number. A failure to converge carries no exclusion information. [The replay instructions](REPLAY.md) cover the earlier work of Xu and Hernandez.

## Rebuild the paper and source archive

```sh
out=$(mktemp -d)
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" degree-obstruction.tex || exit 1
done
cp "$out/degree-obstruction.pdf" degree-obstruction.pdf
python3 -I code/package.py "$out/polynomial-evaluation-source.zip"
```

The archive contains an independent Lake configuration, the toolchain and manifest, the TeX and PDF, source and certificates, logs and a file hash list. Run `shasum -a 256 -c SHA256SUMS` in the extracted `mf25` directory. No third-party Lean source tree or compiled project objects are bundled.

## Research status

This is an AI-generated research draft with machine verification of the principal theorem. No human audit, acceptance, public posting or priority determination is claimed. See the declaration in the paper and the scope of each check in [REPORT.md](REPORT.md).
