# The second-order deficit in polynomial evaluation

**Historical draft from December 21.** The [December 26 follow-up](../sharp/README.md) supersedes the asymptotic status and the bounds at eight and nine stated below. It includes the sharp leading constant of Xu and Wang and a different, executable arithmetic formula verified in Lean. The original draft and experiments are preserved here.

[Paper](frontier.pdf) · [LaTeX source](frontier.tex) · [Mathematical audit and proposed catalogue text](REPORT.md) · [Lean declarations](logs/statements.txt) · [Axiom report](logs/axioms.txt) · [Previous paper](../README.md)

We study the [real, fixed-degree Euclidean problem MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md). The budget counts products of two previously available real linear combinations. Coverage at degree $r$ requires approximating every degree-$r$ polynomial with outputs of degree **exactly** $r$. This is an AI-generated research draft. No independent human review has been recorded.

## Main findings

The paper gives a proposed proof of the order of the deficit. With $L=\log_2 m$, for sufficiently large $m$ it obtains

$$m^2-(3+o(1))m^2/L\le d(m)\le m^2+1-2^{-50}m^2/L.$$

The lower estimate uses [Danilo Hernandez's construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md). The upper estimate combines parameter counts for pivots of comparable degree, a bound on the high-degree part of the Jacobian and specialization of flags of spaces. The proof is in [dyadic.tex](dyadic.tex), [height.tex](height.tex) and [logdeficit.tex](logdeficit.tex). It awaits mathematical review.

The [finite arithmetic formula](arithmetic.tex) gives an algorithm for every $m$. Two calculations with trace forms test real attainability and exclude open regions where it fails. The matrix dimensions make direct evaluation infeasible for the unknown budgets. A practical formula and the leading constant of the deficit remain open.

**Lean proves an exact characterization for all budgets.** Coverage is equivalent to exact evaluation off one proper algebraic hypersurface in the full coefficient space. Lean also proves the finite sign criterion. The constructive arithmetic implementation of the criterion is justified in the paper.

| Budget | Conclusion | Evidence |
| --- | --- | --- |
| 6 | $d(6)\in\{30,32\}$ | [Xu](https://doi.org/10.5281/zenodo.24690891) and the earlier project. Lean also excludes 31 here. |
| 7 | $d(7)\in\{42,44\}$ | Lean excludes 43 and every degree at least 45. An integer certificate provides the degree-42 box. |
| 8 | $52\le d(8)\le57$ | Integer box and Python enumeration. Lean proves the weaker upper bound 58. |
| 9 | $66\le d(9)\le73$ | Integer box and Python enumeration. |
| 10 | $d(10)\le92$ | Python enumeration. |

Only one seven-product family can contribute a dense degree-44 image after discarding finitely many proper algebraic sets. Its centered monic parameter map has 39 variables, one strictly positive. The 59 certified boxes give a segment through $x^{44}$ along every line, with a line-dependent radius. They leave density unresolved. See [bounds.tex](bounds.tex) and [constructions.tex](constructions.tex).

## Verification

Run the following from the directory containing this file, either in the Mathematics checkout or in the unzipped distribution.

~~~sh
./check.sh
~~~

This uses Lean with the pinned Lake manifest, plus Python 3 with the standard library. In a new standalone checkout, run the following from the directory containing the extracted lakefile. Dependencies may need network access on first use.

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build
./frontier/check.sh
~~~

The standalone test used cached dependencies and rebuilt the project modules from source. See the [standalone build](logs/standalone.txt) and [verification output](logs/replay.txt). The two paper directories share the [Lean entry point](../lean/MF25.lean). The audit checks every local declaration for unexpected axioms. See the [audit count](logs/audit.txt) and [statement dump](logs/statements.txt).

* [Sharper](../lean/MF25/Sharper.lean) proves the all-budget logarithmic correction to $(m-1)^2+1$.
* [Early](../lean/MF25/Early.lean), [Screen](../lean/MF25/Screen.lean), [Validity](../lean/MF25/Validity.lean), [Budgets](../lean/MF25/Budgets.lean) and [Gap](../lean/MF25/Gap.lean) give necessary tests for every program and kernel-checked exclusions.
* [Frontier](../lean/MF25/Frontier.lean) verifies explicit forbidden vectors and proves global exact coverage from a monic box. The theorem **MF25.seven_alternatives** assumes **MF25.MonicBox 7 42**. The proof of this premise is external.
* [GenericExact](../lean/MF25/GenericExact.lean) constructs a universal polynomial family by adjoining two independent lists of scalar weights at each gate. It proves semialgebraicity of the fixed-degree outputs, the equivalence with generic exact evaluation and the correctness of testing strict signs on a finite set of representatives. The final existence result is noncomputable. It uses the [Tau Ceti real projection theorem](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/Geometry/RealAlgebraic/CAD/Existence.lean).
* [Attainment](../lean/MF25/Attainment.lean) verifies the compactness equivalence used for the first critical-point calculation. The full trace-form algorithm, the stronger enumeration, the rank argument for the last degree-44 family and the asymptotic bounds remain outside Lean.

### Integer calculations

Each of the following can be run separately. The first two check upper bounds, the next three recompute the contraction inequalities, and the last compares circuit values and derivatives modulo $1\,000\,000\,007$ using a separate implementation. This final comparison is diagnostic.

~~~sh
python3 -B code/screen43.py
python3 -B code/bounds.py
python3 -B code/verify42.py certificates/exact42.json
python3 -B code/regverify.py certificates/reg-*.json
python3 -B code/polyverify.py certificates/axes44.json
python3 -B code/crosscheck.py
~~~

The [exact checks](logs/boxes.txt) use integers representing points with denominator $2^{224}$. They bound the center displacement, inverse matrix approximation, linear defect and a Taylor majorant. The argument in the paper gives a parameter radius $2^{-120}$ and a target radius $2^{-168}$. The files beginning with solution or correct42solution contain floating-point discovery data. None is needed for verification.

### Optional computation and discovery

The [reference implementation](code/finite.py) needs SymPy. Without arguments it tests the real feasibility and strict sign procedures, the degree-tail constraint and elementary shortcuts for budgets zero through three. See the [test output](logs/finite.txt). The command with argument 3 uses the paper's octic construction. Running the literal formula at larger budgets can exhaust available memory.

~~~sh
python3 -B code/finite.py
python3 -B code/finite.py 3
python3 -B code/finite.py --escape
~~~

The [optional stress test](logs/escape.txt) correctly rejects $(xv-1)^2+x^2=0$, whose infimum is zero but which has no real solution. The first test accepts $xy=1$ as dense in the target $y$, even though $y=0$ has no exact solution.

The [search script](discovery.sh) builds three C++17 libraries in a fresh temporary directory. It generates multiplication schedules, ranks candidates, runs seeded floating-point searches and refines them in integer arithmetic. It compares all five proof inputs with the distributed JSON files byte for byte. Floating-point searches may vary with libraries and hardware. The integer checks above are independent of the search.

~~~sh
./discovery.sh
~~~

The [seeded discovery replay](logs/discovery.txt) reproduced all five exact certificate files byte for byte. Its initial temporary directory path has been omitted.

Tested with Lean 4.37.0-rc1, Python 3.15.2, SymPy 1.14.0, NumPy 2.5.5, SciPy 1.18.1 and Apple Clang 21.0.0. NumPy, SciPy and Clang are needed only for discovery. The toolchain and exact dependency revisions are pinned in the Lake project.

### Paper and distribution

TeX Live 2026 was used. Run the LaTeX command twice for references. The package script includes both papers and their sources, the Lean project, programs, certificates and logs. It writes an archive under the parent project unless given an explicit output path.

~~~sh
pdflatex -halt-on-error frontier.tex
pdflatex -halt-on-error frontier.tex
python3 -I ../code/package.py
~~~
