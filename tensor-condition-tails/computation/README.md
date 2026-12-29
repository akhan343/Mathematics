# Full cubic rank certificates for TR-05

These files test a polynomial rank condition. The analytic implication and the extension to arbitrarily large formats at bounded rank are proved in the paper, including [the census section](census.tex). All calculations here are separate from Lean.

## Reproduction

From this directory with a C11 compiler, a POSIX shell and CPython, the exact replay needs only the Python standard library.

```sh
sh run.sh verify
```

Discovery and the additional symbolic and numerical checks use [the pinned packages](requirements.txt). The following commands create a local environment if needed. They assume CPython 3.15.2, the version used here. The compiler was Apple clang 21.0.0 on arm64 macOS. The C programs use only standard headers and fixed-width integers. The scripts were run on macOS. Linux with GCC or clang should also work but has not been tested here.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
PYTHON=.venv/bin/python sh run.sh discover
PYTHON=.venv/bin/python sh run.sh probes
```

The wrapper compiles C into a temporary directory and compares fresh outputs with the stored ones byte for byte. Set `CC` to a compiler executable if needed. A complete discovery or verification pass can take several minutes. Each pass uses a single C worker. To replay individual records more quickly, for example lines 1 through 20 of the certificate file, use

```sh
work=$(mktemp -d)
cc -std=c11 -Wall -Wextra -O3 -fPIC -shared replay.c -o "$work/replay.so"
head -20 certificates.jsonl > "$work/sample.jsonl"
python3 -B replay.py "$work/replay.so" --minors-only \
  --input "$work/sample.jsonl" --table "$work/sample.tsv"
```

## Exact rank certificate and audit

Put $m=\sum_i(n_i-1)$, $\Pi=\prod_i n_i$, $D=r(m+1)$. In each factor choose a basis numbered from zero and write $X(x)=\bigotimes_i(e_0+x_i)$ with $x_i$ supported on nonzero indices. For the special point take $x=0$ and $v_i=e_1$. All ordinary points have pivot coordinate one in each mode. The matrix has $\Pi$ rows in lexicographic tensor-coordinate order and the following $D$ columns, ordered within each derivative by increasing mode and then increasing nonpivot index.

1. The collision value $X(0)$ and the $m$ chart derivatives $DX(0)$.
2. The $m$ contracted second derivatives $D^2X(0)[v,-]$.
3. The single cubic coefficient $[z^3]X(zv)$.
4. At each of the remaining $r-2$ points, the value and its $m$ chart derivatives.

The file [certificates.jsonl](certificates.jsonl) contains one JSON object per format. The fields `dims`, `r`, `ordinary` and `omit` specify all input integers and the complement of the selected $D$-row minor. `seed` records the successful trial and is ignored by verification. The integer determinant reduces modulo 251 to the value in [residues.tsv](residues.tsv). Nonzero reduction proves a nonzero integer determinant and full column rank over both the reals and the complex numbers. It makes no assertion of generic identifiability.

- [census.py](census.py) grows the sorted formats from the smallest side. The discovery driver [discover.py](discover.py) generates deterministic bytes via SHAKE256 on the Python representation of the tuple (format tuple, rank, trial number), then reduces bytes modulo 251. It constructs generator rows by tensor products and reshaping. [eliminate.c](eliminate.c) searches for pivots in the transposed rectangular matrix. Trial zero succeeded in 1746 records. Trial one succeeded in the other nine. A failed trial never establishes failure of the geometric criterion.
- [replay.py](replay.py) validates the shapes and coordinates and enumerates from the **largest** side, imports neither discovery file and does not use NumPy. [replay.c](replay.c) constructs each retained tensor coordinate independently. The derivative with respect to a chart coordinate at an ordinary point is the product over the remaining modes when the corresponding index agrees, and zero otherwise. A contracted column records two excited modes, with the other nonzero index equal to one. The cubic column records exactly three excited modes all equal to one. The replay computes the selected square determinant by row reduction with column swaps, recording signs and multiplying pivots. It exhaustively builds the inverse table modulo 251.
- The C routines delay integer reductions. Every update adds one product of two residues in $[0,250]$ to a slot. The replay checks $D\le\Pi\le10000$, giving an upper bound $250+10000\cdot250^2<2^{32}$. Discovery allows 60000 with the same strict inequality. Each normalization first reduces its input. Subscript products are bounded by the allocated sizes. The scanner cannot accept a zero residue. Every check is an ordinary conditional and still runs with Python optimizations.
- [regress.py](regress.py) uses exact finite differences and Lagrange interpolation instead of support formulas. For the 17 stored formats of product at most 81 it evaluates full integer determinants by fraction-free elimination, checks each against the C result, and reports them in [regress.log](regress.log). It also checks rejection of a repeated point and a corrupted minor, and evaluates all 16 maximal minors of one sample at the known defective $2\times2\times2\times2$ rank three. The proof of defectivity in the paper's source references is independent of this sample.
- [replay.log](replay.log) records determinant replay and the coverage audit. There are 2305 minimal requests across ranks 2 through 40. Of these 696 reproduce the earlier bounded result at ranks up to 25, while 1609 are at larger ranks. At product at most 1024, the dimension screen and two exclusions leave 1586 formats and 26528 format/rank pairs above the largest side. Among these 227 formats require a top-rank test above rank 40. One successful witness can serve multiple requests by deleting ordinary blocks or enlarging modes, as proved in the paper. There are 1755 distinct records including examples outside the two scans.

For the fixed-rank recursion a branch stops at its first format of order at least three with $D\le\Pi$, except for $(3,4,4;5)$ and $(2,2,a,a;2a-1)$. The verifier retains this node for direct checking unless decreasing one side by one (deleting a singleton) gives a qualifying smaller format. Any eligible format has such a stopping suffix, perhaps itself. Induction on the product justifies each omitted node. The recursion is finite since $2^d$ eventually exceeds $r(1+d(r-2))$ for every fixed rank. These reductions and the two exclusions follow [Zer0codestuff, sections 4–5](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/3a4b8daaaa5247f9b2cfbd6fd492720f7422ce7a/results/tensor-mean-condition-number-perfect-and-bounded-rank/PROOF.md). Earlier bounds were 25 and 512. The search and verifier here were written independently. The rank-$D-1$ tangential test is also in [Pullagurla, Theorem 1](https://doi.org/10.5281/zenodo.25593538). We test the stronger augmented matrix throughout.

## Scope of the identifiability table

[classify.py](classify.py) produces [classification.tsv](classification.tsv) and [classify.log](classify.log) for the product cap, sorted by product and then format. The sufficient test is [Chiantini, Ottaviani and Vannieuwenhoven, Theorem 1.1](https://arxiv.org/pdf/1403.4157#page=3) with the strict subgeneric bound and the entire exception list. Applying that published result gives 26226 confirmed pairs and leaves 302 unclassified by this test. The code does not reverify that paper. An unclassified entry does not mean the format is nonidentifiable. The `focus` column isolates 118 confirmed triples above the earlier two caps which fail a set of previous sufficient tests and have no smaller admissible format by dimension. This is a screen against the criteria described in the manuscript, not an exhaustive originality claim.

## Symbolic, interval and high-precision diagnostics

[symbolic.py](symbolic.py) differentiates product charts directly, finds exact minors of the two-label limiting block and verifies the cross-Gram decomposition in [census.tex](census.tex). [symbolic.log](symbolic.log) records its outputs. The local example has three summands $t^{-1}(e_0+te_1)^{\otimes3}$, $-t^{-1}(e_0-te_1)^{\otimes3}$ and $e_2^{\otimes3}$. The extra tangent is orthogonal to the other two by support. For $0<t\le1/8$, [interval.py](interval.py) evaluates normalized rational expressions over $[0,1/8]$ by exact rational interval operations and encloses square roots by consecutive dyadics with denominator $2^{96}$. It checks the singular bands, squared Jacobian and a Gaussian lower bound, as recorded in [interval.log](interval.log). The polynomial identities entering the intervals are independently derived in the paper and symbolic program.

[numerics.py](numerics.py) builds orthonormal tangent frames in tensor coordinates and computes the singular values and the Gram determinant with 160 decimal digits in mpmath. [numerics.tsv](numerics.tsv) records all 21 singular values in scaled groups at eight separations down to $10^{-16}$. This is a diagnostic on a single curve. The distributional conclusions require the positive-volume argument in the paper. No random-factor law or floating-point estimate enters the determinant verification.

OpenAI Codex (GPT-6) generated this suite and the accompanying census section on 2026-12-29.
