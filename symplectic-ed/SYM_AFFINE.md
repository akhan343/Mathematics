# The affine checks for SP-03

The [marked sample](SYM_RANK.md) is the symmetric datum over
$\mathbb F_{1009}$ with diagonal $(1,5,12,70,23,68,83,37)$ and
marks $7,11$. Let $U_d$ be the joint negative image of polynomials
of degree at most $d$ in its critical algebra. The three signs are
the isolated-pair involution, transpose and mirror. Write $g_i$ for
the eleven [invariant selectors](SYM_HIDDEN.md), numbered from zero.

The affine proof starts with the 433 words below. The [quartic
calculation](SYM_AFFINE_NEXT.md) gives a list of 1,854. The [quintic
calculation](SYM_AFFINE_HIGH.md) uses ordered products and cancellations
in degree six. The [closing pencil](SYM_AFFINE_NEXT.md) reduces all
higher degrees to two matrices of order 220. The resulting rank bound
is the only premise of [`from_marked_rank`](lean/SP03/SymInputResult.lean).

[SymAffineBorder](lean/SP03/SymAffineBorder.lean) describes a second,
sufficient test on polynomial representatives. The ordered products
are evaluated in the quotient itself, so this alternative test is
unnecessary.

## Verified generation and filtration

[SymAffineSign](lean/SP03/SymAffineSign.lean) proves the three sign
rules on every selector and on ordinary products in the quotient.
[SymAffineSeed](lean/SP03/SymAffineSeed.lean) applies the nine checked
moving quadratic pivots from [SymHidden](SYM_HIDDEN.md), including their
affine tails. It gives a list of 54 generators of $U_2$. The list starts
with three linear selectors and eighteen moving pairs. The other 33
are the products of the three linear selectors with the eleven $g_i$.

[SymAffineStep](lean/SP03/SymAffineStep.lean) proves for every $d\ge 2$
$$
 U_{d+1}=U_d+\sum_{i=0}^{10}g_iU_d .
$$
For the forward inclusion, extract an odd triple from a word of
length $d+1$ with odd isolated-pair bit. The four checked cubic
reductions express its product in the degree-two space plus products
of that space by the $g_i$. Multiplying by the remaining $d-2$ letters
and then projecting gives the stated recurrence. The reverse inclusion
uses invariance of $g_i$ and the degree bound.

In [SymAffineBound](lean/SP03/SymAffineBound.lean),
`SymAffine.twenty_one` proves that the first 21 words generate
the whole joint image over the invariant coordinates. Counting
commutative products gives the verified estimate
$$
 \dim U_{d+2}\le 3\binom{11+d+1}{d+1}+18\binom{11+d}{d}.
$$

## The checked 433 words through degree three

[SymAffineThird](lean/SP03/SymAffineThird.lean) improves the
degree-three estimate from 450 to 433. It identifies $U_3$ with the
span of the projections of the [433 retained words](lean/SP03/SymAffineKept.lean).
The proof requires no independence of these words. They consist of
three linear, 51 quadratic and 379 cubic monomials.

[SymAffineLeading](lean/SP03/SymAffineLeading.lean) uses the first
64 rows of the [boundary calculation](lean/SP03/SymBoundaryStart.lean)
on all 528 quadratic columns. These are the coefficients of the
quadratic part of the first orientation of the critical equations.
In the actual affine quotient, each such quadratic equals a polynomial
of degree at most one. Its product with one chart letter therefore
belongs to degree at most two. No boundary trace conditions are imposed
on the affine points.

Projection kills all words outside the joint character. For each
multiplier the [column checks](lean/SP03/SymAffineThreeTest.lean)
give mutually inverse lookups between the remaining unretained words
and the applicable columns of a selected minor. The
[transfer](lean/SP03/SymAffineTransfer.lean) expresses its rows as
elements of the retained span, using the preceding degree for the
affine correction. The [two stages](lean/SP03/SymAffineStage.lean)
then solve for every omitted word.

| Degree | Joint columns | Retained in this degree | Checked square minor | Determinant modulo 1009 from FLINT |
|---|---:|---:|---:|---:|
| 2 | 60 | 51 | [9](lean/SP03/SymAffinePairs.lean) | 88 |
| 3 | 721 | 379 | [342](lean/SP03/SymAffineTriples.lean) | 816 |

Lean checks invertibility via explicit right inverses. For the larger
minor the maximum input row sum is 25,439. Multiplying this bound by
1,024 still gives less than $2^{28}$. The proof checks this inequality
row by row to rule out carries in the packed matrix multiplication.

## An alternative test on polynomial representatives

Let $R_6$ be the span of the [two orientations](lean/SP03/SymCompressResidue.lean)
of the compressed affine quadratic equations multiplied by all words
of length at most four. The [row space](lean/SP03/SymAffineRows.lean)
used below is
$$
 R=R_6+\sum_{i=0}^{31}X_i(R_6\cap K[X]_{\le5}).
$$
The intersection keeps exactly the combinations whose degree-six
coefficients cancel. Lean proves all these rows vanish under the
projected evaluation.

For each transition, the input words and their eleven products must
lie in the span of the output words plus $R$. The output lists are
[concrete data](lean/SP03/SymAffineWords.lean). The 433 and 1854
lists are suffixes of the 3423 list. The last stage appends 220
degree-six words. The rightmost column counts distinct products after
removing retained words and products already tested at an earlier
stage. The counts were computed by the external checker.

| Degree | Input words | Output words | New reductions |
|---|---:|---:|---:|
| 4 | 433 | 1854 | 1001 |
| 5 | 1854 | 3423 | 6374 |
| 6 | 3423 | 3643 | 8734 |

There are 16,109 distinct reductions across these stages. In addition,
862 specified products must have their stated coefficients modulo
the low list and $R$. These are the products by $x=g_0$ and $y=g_1$
of two lists of 220 and 211 selected quintics. The hypotheses are
the seven fields of `SymAffine.Border`. They involve no unknown bases,
quotient dimensions or abstract multiplication maps. The first two
fields suffice for the degree-five bound. The external calculation uses
the [homogeneous tables](code/sym_rank.cpp), the [affine eliminations](code/sym_affine.cpp)
and the [projected multiplication tables](code/sym_pencil.cpp).
The [extractor](code/sym_affine_extract.cpp) recovers representatives
by locating exact unit rows of the reduced table and checks the two
suffix identifications against the earlier computations.

## Kernel verification of the closing products

Denote the two selected lists by $u$ and $b$. Their $x,y$ tables
in the 220 high words are $X,Y$ and $V,W$. Let $N$ be the
[last checked minor](lean/SP03/SymRankLast.lean), with first 211 rows
$N_1$ and last nine rows $N_2$. For the concrete 220 by 220 matrix
$T$ written vertically as $T_1,T_2$, the
[packed checks](lean/SP03/SymAffineData.lean) prove
$$
 T_1 X=V,\qquad T_1 Y+N_1=W,\qquad
 T_2 X=N_1[0,\ldots,8],\qquad T_2 Y=N_2.
$$
The [product theorem](lean/SP03/SymAffineProduct.lean) reuses the
verified right inverse of $X$. The other contraction is checked
against the required sums directly. Each 28-bit digit contains at
most 220 products of 10-bit integers. The proof uses ordinary Lean
kernel reduction.

[SymAffineClosure](lean/SP03/SymAffineClosure.lean) now takes
$v=b-T_1u$, $t=T_2u$. Modulo $U_5$, the entries of $xv$ vanish and
$xt$ equals the first nine entries of $yv$. The $y$-products of the
concatenated list $v,t$ have table $N$. This constructs the actual
[closing rows](lean/SP03/SymRankClosure.lean) under the specified
polynomial checks.

## Reproduction

The [reconstruction log](logs/sym-affine-rebuild.txt) records a separate
run of the generators in [check.sh](check.sh) for the quartic, quintic
and sextic calculations. Every comparison with a stored Lean table passed.
[Negative controls](code/CheckSymAffine.lean) check that changing one bit
in a coefficient or omitting the second-stage multipliers invalidates the
corresponding row. The unchanged rows must also pass. These tests are
separate from the theorem and run with

    lake env lean symplectic-ed/code/CheckSymAffine.lean

Run the lower-degree checks from the workspace root using the compiler,
BLAS and Python dependencies of [the rank calculation](SYM_RANK.md).

    python3 -B symplectic-ed/code/sym_affine_rows.py
    python3 -B symplectic-ed/code/sym_affine_three.py
    lake build +SP03.SymAffineBorder +SP03.SymAffineNextResult

The first script reruns the marked affine calculation and compares
the two generated Lean files byte for byte. The second reads those
words and the existing [boundary data](lean/SP03/SymBoundaryData.lean)
to check the three files for the retained words and the two minors.
Adding `--write` regenerates the files for the chosen script.
The reported runs used Python 3.15.2, python-flint 0.9.0,
Apple clang 21.0.0, Accelerate and the pinned Lean toolchain. The
new Lean modules use only the three standard axioms.

## Declaration of AI assistance

OpenAI Codex developed the affine reduction, its Lean proofs and the
table extractor.
