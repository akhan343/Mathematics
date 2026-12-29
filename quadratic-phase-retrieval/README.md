# Quadratic phase retrieval in low dimensions and embeddings of projective space

**Partial progress on [FR-11](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/frames-and-matrix-designs/FR-11/README.md)** · 27 December 2026

[Paper](phase-retrieval.pdf) · [LaTeX](phase-retrieval.tex) · [Lean entry point](lean/FR11.lean) · [Main counts](lean/FR11/Results.lean) · [Verification](Audit.lean) · [Research log](RESEARCH.md) · [Proposed repository report](REPORT.md) · [Hexagon notes](HEXAGON.md)

A measurement is one real number $x^* A_j x$, with $A_j$ symmetric or Hermitian. Signals of every norm are allowed, including zero. Recovery is up to a single scalar of norm one. The minimum is over all ranks and inertias.

## What has been proved

For every integer $n\ge2$ the main family gives

$$m_{\mathbb R}(4n-1)\le m_{\mathbb R}(4n)\le 8n-4.$$

Positive definite integer matrices suffice. The proof first gives an explicit real family using quaternionic rows with specified infinite binary expansions. The integral replacement uses openness and rounding. No useful entry-size bound is known from this argument. At $n=2$ there are two small explicit integer families and a positive definite one. The complex proof gives $m_{\mathbb C}(4)=10$ including a universal impossibility proof for nine arbitrary Hermitian matrices.

| Field | Dimensions | Lean-checked counts |
| --- | --- | --- |
| Real | 1 through 6 | 1, 2, 5, 6, 9, 10 |
| Real | 7 and 8 | $10\le m_{\mathbb R}(7)\le m_{\mathbb R}(8)\le12$ |
| Real | 9 and 10 | 17 and 18 |
| Real | 11 and 12 | $18\le m_{\mathbb R}(11)\le m_{\mathbb R}(12)\le20$ |
| Real | $r+1,r+2$, $r=2^s$, $s\ge1$ | $2r+1,2r+2$ |
| Complex | 1 through 4 | 1, 3, 8, 10 |

**Real dimension seven remains open.** The proofs exclude eleven measurements with particular structural constraints. No general exclusion of ten or eleven has been obtained. The numerical searches carry no impossibility claim. The counts with extra stability constraints and the embedding results have separate hypotheses.

The real upper bounds improve the standard $2d-1$ and $2d-2$ estimates for $d=4n-1$ and $4n$ respectively, with a previous improvement at seven due to [Matthew J. Colbrook](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11). Several exact thresholds here were already known. See [the research log](RESEARCH.md) for the distinctions and priority caveats.

## Three explicit families

Read each complex output below as its real part followed by its imaginary part. No input normalization is needed.

**Seven real coordinates.** Write the input as $(t,a,b,c)\in\mathbb R\oplus\mathbb C^3$, pairing consecutive coordinates after the first. The twelve outputs of [the ternary example](certificates/ternary.json) are

$$t^2,\quad |a|^2,\quad 2ta-2\bar b c,\quad 2tb+a^2+2i\bar a c,\quad 2tc+2ab,\quad 2ac+b^2,\quad c^2.$$

The rotations $(a,b,c)\mapsto(wa,w^2b,w^3c)$ for $|w|=1$ multiply the last five expressions by $w,w^2,w^3,w^4,w^6$. The [lower bound](lean/FR11/Rotation.lean) applies to every nontrivial infinitesimal orthogonal symmetry of the measurement span.

**Eight real coordinates.** Write the input as $(x,y)\in\mathbb H^2$ and set $p=(1+i+j+k)/2$. For each of

$$(z,u)=(x,i),\quad(y,j),\quad(x+y,k),\quad(x+py,-i),$$

take the three imaginary coordinates of $2\bar z u z$. This gives [twelve integer measurements](certificates/hopf.json). The [alternative weighted family](certificates/eight.json) supports a spectral least-squares decoder and restricts to [seven real coordinates](certificates/seven.json).

**Four complex coordinates.** Put $P(a,b)=(|a|^2-|b|^2,2\operatorname{Re}(a\bar b),2\operatorname{Im}(a\bar b))$. The [ten Hermitian measurements](certificates/four.json) on $(a,b,c,d)$ are

$$P(a,b),\quad P(c,d),\quad 2(a\bar c-\bar b d),\quad 2(a\bar d+\bar b c).$$

The [impossibility proof for nine](lean/FR11/Four.lean) allows arbitrary Hermitian measurements.

Run `python3 code/formulas.py` with SymPy to compare these three formulas to the JSON matrices. It subtracts the two expressions for each output and checks the resulting polynomial in real indeterminates over the rationals. The [verification log](logs/formulas.txt) covers all 1,128 quadratic coefficients. This check concerns the transcription. The proofs of retrieval are in Lean.

## Verification from this directory

The standalone Lake package pins Lean 4.37.0-rc1 and [Mathlib at 31ce06e](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With a fresh installation of Lean and Lake, obtain the dependencies and the Mathlib cache the first time.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) rejects any declaration in the FR11 modules that transitively depends on axioms outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the principal axiom reports. [GeneralAudit](lean/FR11/GeneralAudit.lean) prints further reports during the build. No solver results enter the proof. The independent Python checks use no Lean process.

For the checks and PDF in one command, install Python 3.15 with venv, pdfLaTeX and latexmk. The recorded runs used CPython 3.15.2 and TeX Live 2026. The scripts assume a POSIX shell.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
./check.sh
```

Use `./check.sh lean`, `./check.sh data` or `./check.sh paper` for one part. Fresh logs go to `build/check/`. The `lean` check also compares the number of audited project modules with the number of Lean source files. Recorded [build](logs/build.txt), [audit](logs/axioms.txt), [integer verification](logs/verify.txt), [decoder](logs/decode.txt) and [typesetting](logs/latex.log) logs are included. The TeX source can be compiled independently with `latexmk -pdf phase-retrieval.tex`.

For a separate rerun of the numerical discovery experiments, use `./discover.sh`. It writes to `build/discovery/` and includes the unsuccessful experiments. Floating-point trajectories can differ with hardware and numerical libraries. The mathematical certificates use exact coefficient tests.

## Matrices and certified algorithms

All indexing in the JSON data starts at zero. Read `A[j][r][s]` for entry $(r,s)$ of measurement $j$.

| Data | Use |
| --- | --- |
| [ternary.json](certificates/ternary.json) | Twelve real $7\times7$ symmetric matrices with entries in $\{-1,0,1\}$. Sharp under nonzero infinitesimal rotational symmetry. [rotation.json](certificates/rotation.json) also gives both generators. |
| [reflection.json](certificates/reflection.json) and [pair_sign.json](certificates/pair_sign.json) | Sharp examples for linear output actions induced by reversing one or two input signs. The files store the input and output signs alongside the 16 or 15 matrices. |
| [colbrook.json](certificates/colbrook.json) | Reconstruction of the September 2026 integral cubic example. The file uses the original repository key `matrices`. |
| [eight.json](certificates/eight.json) | Only the **first twelve** of the 24 matrices are measured. The remaining matrices and negative weights participate in the signed identity. Use the first twelve positive weights for reconstruction. |
| [seven.json](certificates/seven.json) | Upper-left restrictions of the previous twelve measured matrices for seven real coordinates. |
| [definite.json](certificates/definite.json) | Twelve positive definite matrices for eight real coordinates. Index 2 holds the distinguished denominator matrix. |
| [hopf.json](certificates/hopf.json) | Four quaternionic blocks, twelve real symmetric matrices of order eight with entries of absolute value at most two. |
| [four.json](certificates/four.json) | Ten complex Hermitian matrices of order four. Each entry is stored as a pair of integers giving real and imaginary parts. |

[decode.py](code/decode.py) implements direct spectral recovery, including an inverse for the positive definite measurements on exact data. Its floating-point performance is evidence only. The nearest-point and noise guarantees are in [Decoder.lean](lean/FR11/Decoder.lean) for the weighted eight-dimensional measurements and [ComplexDecoder.lean](lean/FR11/ComplexDecoder.lean) for the normalized four-dimensional complex measurements. The unmixing formula can amplify noise. There is no claim of a nearest-point algorithm in the positive definite output metric.

[grid.py](code/grid.py) illustrates the complete finite real test in [GridCheck.lean](lean/FR11/GridCheck.lean). It checks a sufficient inequality at a chosen grid size. Some size will work for every retrieving integer family. The amount of work grows rapidly, so use the direct identities for the supplied dimension-seven and dimension-eight examples.

## Formal scope

* [Basic](lean/FR11/Basic.lean), [General](lean/FR11/General.lean) and [GeneralInertia](lean/FR11/GeneralInertia.lean) give the definitions, existence of the minimum, real polarization and the exact difference-cone test. The code also handles rank-two positive semidefinite matrices correctly.
* [FanExact](lean/FR11/FanExact.lean) gives the two classical real families. [FanSharp](lean/FR11/FanSharp.lean), [FanTriple](lean/FR11/FanTriple.lean), [FanReflect](lean/FR11/FanReflect.lean) and [FanPairSign](lean/FR11/FanPairSign.lean) give sharp restricted counts. [RotationFinite](lean/FR11/RotationFinite.lean) and [NilSymmetry](lean/FR11/NilSymmetry.lean) limit symmetries of small families.
* [Colbrook](lean/FR11/Colbrook.lean), [ObstructionProducts](lean/FR11/ObstructionProducts.lean) and [Quintic](lean/FR11/Quintic.lean) cover the original cubic example, all-degree quotient obstructions and the modified quintic construction.
* [HopfExplicit](lean/FR11/HopfExplicit.lean), [HopfPositive](lean/FR11/HopfPositive.lean) and [IntegralPositive](lean/FR11/IntegralPositive.lean) cover the infinite real family. [ProjectiveFamily](lean/FR11/ProjectiveFamily.lean) checks the topological embeddings and radial derivative kernels. Smoothness in affine charts and the mass-partition corollary in the paper are separate written arguments.
* [Four](lean/FR11/Four.lean) proves the complex threshold by an integral obstruction. [GeneralSharp](lean/FR11/GeneralSharp.lean), [GeneralRealSharp](lean/FR11/GeneralRealSharp.lean) and the later stability modules give sharp thresholds **under ambient Frobenius contraction with specified gain**. The complex bounds from the literature beyond dimension four are not asserted as Lean equalities.
* The discovery algorithms, implementation of the floating-point decoders, numerical experiments, literature status, and historical priority are outside the formal audit. See the exact division of claims in [REPORT.md](REPORT.md).

GPT-6 through OpenAI Codex with parallel agents generated this project. It has not been submitted for publication or independently peer reviewed.
