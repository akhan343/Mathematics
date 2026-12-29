# A verified formula and the asymptotic deficit for MF-25

[Paper](sharp.pdf) · [LaTeX](sharp.tex) · [Theorem statements and axioms](logs/axioms.txt) · [Clean build](logs/from-source.txt) · [Local replay](logs/replay.txt) · [Proposed catalogue note](REPORT.md) · [Full project archive](../polynomial-evaluation-source.zip)

This project uses the original real, same-degree coefficient topology of [MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md). In the [span definition](../lean/MF25/Model.lean) a gate may multiply any two available real linear combinations. Intermediate degrees and parameters are unrestricted. The leading coefficient must be nonzero even at degree zero. The degree restriction is imposed before taking closure.

## Verified results

* [Theta](Transfer/Theta.lean) proves $m^2-d(m)\sim(\ln 2)m^2/\ln m$ and $m^2-d(m)=\Theta(m^2/\ln m)$ for both conventions for subtraction in the order estimate. This uses the sharp theorem of [Minrui Xu and Zemao Wang](https://doi.org/10.5281/zenodo.25578336), Theorem 5.2. [LowerBridge](Transfer/LowerBridge.lean) proves equality of their output sets and ours in every degree. [JacBridge](Transfer/JacBridge.lean) transfers the sharp estimates and the strict bound $d(m)<m(m-1)$ for $m\ge10$.
* [LowerRefined](Transfer/LowerRefined.lean) adjusts the rounding and reserve of their construction. For $T=\log_2m$ and $V=\log_2T$ all sufficiently large budgets have exact programs through a degree at least $m^2-m^2/(\lfloor T+V\rfloor-9)$. In particular the deficit is at most $m^2/(T+V)+10m^2/T^2$ eventually. The corresponding upper estimate in their construction uses 48.
* [Superadditive](Transfer/Superadditive.lean) proves $d(m+n)\ge d(m)+d(n)$ for positive budgets, using [a shared quadratic gate and real factorization](Transfer/Merge.lean). Hence $d(m+1)\ge d(m)+2$ for $m\ge1$.
* [Small](Transfer/Small.lean) extends the finite exclusions to prove $d(8)\le56$, $d(9)\le72$ and $d(m)\le m(m-1)$ for all $m\ge8$. These are upper bounds. The [independent integer sieve](sieve/README.md) gives a second proof at eight and nine. No external solver output enters Lean.
* [Sum](Transfer/Sum.lean) proves a finite sum and product for the exact function on every natural budget. [Recursion](Transfer/Recursion.lean) proves a version with a shorter search. Both are executable. Their computational cost is very high. We obtained no simple closed form and did not decide $d(6)$.

The leading constant is prior work. The development reuses Xu and Wang's Lean proofs with full source verification. The theorem on the order of the deficit supersedes the proposed estimate in the [December 21 draft](../frontier/README.md). The proofs of the finite formula and superadditivity can also be built independently of the monograph.

## Arithmetic formula

For $B=m^2+1$ the verified expression is

$$d(m)=\sum_{t=1}^{B}\left(1-\prod_{r=t}^{B} h_{m,r}\right).$$

The bits are computed by finite operations. No values of $d$ enter their construction.

1. [Program](Transfer/Program.lean) gives a universal polynomial expression with $m^2+4m+2$ variable slots. [Compact](Transfer/Compact.lean) saves eight when $m\ge2$. [Formula](Transfer/Formula.lean) matches each target row, tests the leading entry and sets every higher coefficient to zero.
2. [Eliminate](Transfer/Eliminate.lean) projects out the slots. Each accepting path is a conjunction of integer polynomial sign tests. [Line](Transfer/Line.lean) projects one variable using signs at infinity, real roots, and derivative roots. [Sturm](Transfer/Sturm.lean) implements the Tarski queries by positive pseudo-division. Sign counts use a rational inverse matrix.
3. [Interior](Transfer/Interior.lean) keeps open rejections of the projected tree. It distinguishes a zero polynomial from a nonzero polynomial vanishing at one input. Projecting the remaining coefficient variables gives the bit $h_{m,r}$. It equals one exactly when there is an open omission.
4. A product in the sum vanishes exactly when its range includes at least one covered degree. This counts all $t\le d(m)$ without assuming that the covered degrees are consecutive.

The direct decision function is `MF25.QE.Compact.check m r`. It returns true for coverage, so `MF25.QE.missed` takes its Boolean complement. The corresponding total functions are `MF25.QE.sumFormula`, `MF25.QE.formula` and `MF25.QE.Compact.compute`. The last two use a bounded maximum. Their correctness theorems use the same `MF25.d`.

[Three](Transfer/Three.lean) also gives $d(6)=30+2\beta$ in which $\beta$ is an explicit bit computed from Xu's three 35-parameter charts. The procedure projects the charts separately and applies the interior test to their union. Theorem `MF25.QE.Three.value` does not assign a numerical value to $\beta$. The optimized `MF25.QE.recurrence` uses this bit and the previously verified values at budgets zero through five.

## Reproduction

Use this directory in the checkout or the `sharp` directory inside the unpacked archive. The relative directory `../lean` is part of the source distribution. Install Lean using Elan and use the pinned toolchain. The first run needs access to the dependencies or a local cache.

~~~sh
python3 -I prepare.py
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
~~~

The full check also runs the regression suite, compares the second integer sieve with its expected output, and invokes `leanchecker`.

~~~sh
./check.sh
~~~

An offline replay with the Lake packages already cached can use the downloaded tarball directly.

~~~sh
./check.sh /absolute/path/to/xu-wang.tar.gz
~~~

To check the formula and budget-combination proof alone with cached mathlib and Tau Ceti, the following targets need no monograph sources.

~~~sh
lake build +Transfer.Sum +Transfer.Superadditive
lake env lean --trust=0 Examples.lean
~~~

[LineExamples](LineExamples.lean) contains 25 one-variable checks. [Examples](Examples.lean) contains 25 projection, density and circuit checks. It computes $1,2,4$ at budgets zero through two from the equations. [Sequence](Sequence.lean) has one additional check of the recurrence's proved initial cases. Running the raw recursion on higher budgets can exhaust time or memory. The theorem proofs do not rely on running it at any particular input.

The standalone audit prints the main statements and their axiom dependencies. It also calls `Lean.collectAxioms` on every declaration in the imported project and monograph modules, with an allowlist of `propext`, `Classical.choice` and `Quot.sound`. The clean run compiled the local and monograph sources using cached Lean library dependencies. The extra kernel replay targets the `Transfer` modules. See the logs linked above.

### Dependency pins

* Lean 4.37.0-rc1, Lake 5.0.0-src+0b77e12, mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Tau Ceti `e0e414ce57522ba17560057ad0d7f2edab91bf0c` are pinned by the toolchain and manifest.
* [Xu and Wang's monograph source](https://github.com/nuodeng33/open-math-lean-studies/tree/fe18309ba63388af480aa1ebd3190139ce9bdd05/Monograph) is an external dependency. [prepare.py](prepare.py) downloads the [pinned tarball](https://codeload.github.com/nuodeng33/open-math-lean-studies/tar.gz/fe18309ba63388af480aa1ebd3190139ce9bdd05), checks SHA-256 `a8667abe9eb72ddd961cc8b030a85c0dda670a48e007279d71ea777d4fe9638f` and writes 403 required Lean files under the ignored directory `upstream/`. The input archive can also be supplied as the first argument. Two tactic-level edits adapt the 4.37.1 source to this toolchain. One qualifies `Finsupp.zero_apply` in `BudgetAsymptotics.Differential`. The other reverses a disequality for `coeff_X` in `ReverseBounds.Packets`. Both changes are checked against the original text and the edited proofs are recompiled.
* Python 3 with the standard library suffices for the source preparation and second sieve. The logged run used Python 3.15.2. Build the paper with `latexmk -pdf sharp.tex`. The distributed PDF used TeX Live 2026.

## Evaluating the functions

After building, [Evaluate.lean](Evaluate.lean) accepts a natural budget and an optional method. The following small runs returned 20, 4, false, 2 and 4, respectively. The first uses a proved initial value. The other runs evaluate the sign tests. The exact-degree query returns a Boolean. [CLI output](logs/cli.txt) records these and a budget-one sum.

~~~sh
lake env lean --run Evaluate.lean 5
lake env lean --run Evaluate.lean 2 compact
lake env lean --run Evaluate.lean 2 check 5
lake env lean --run Evaluate.lean 1 direct
lake env lean --run Evaluate.lean 2 sum
~~~

The default method is `recurrence`. Its sixth stage and all later stages depend on evaluating the three-chart bit. Treat these methods as a computable specification for large inputs.

## Review status

This is AI-assisted work by GPT-6 in Codex with two subagents. The manuscript describes the source dependencies and scope of verification. No independent human review, public upload or submission is claimed.
