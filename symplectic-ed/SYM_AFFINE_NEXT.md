# Quartic reduction and the closing pencil for SP-03

Let $k=\mathbb F_{1009}$ and use the [marked sample](SYM_RANK.md).
Write $U_d$ for the joint negative projection of the filtered image
through degree $d$ in the affine algebra. The eleven invariant selectors
are $g_0,\ldots,g_{10}$. The [lower degree proof](SYM_AFFINE.md)
establishes the 433-word description of $U_3$ and the recurrence
$$
 U_{d+1}=U_d+\sum_{i=0}^{10}g_iU_d \qquad (d\geq2).
$$
The following calculations use only spanning statements. A list may
have dependent elements, and all products are taken in the actual
marked quotient before passing to a filtered piece.

## The 1,854 words through degree four

[SymAffineNextResult](lean/SP03/SymAffineNextResult.lean) proves
$U_4=\operatorname{span}_k\{\operatorname{image}(\texttt{four}(j))\mid
0\leq j<1854\}$ and $\dim_k U_4\leq1854$. These conclusions have no
extra rank hypotheses.

Use the 64 critical equations of the first orientation. With the
constant monomial represented by a homogenizer evaluated at one, each
row has 561 columns. The first 528 are the previously checked quadratic
columns. The last 33 account for the 32 linear terms and the constant
term. [SymAffineNextFullLinear](lean/SP03/SymAffineNextFullLinear.lean)
proves that each resulting affine combination vanishes in the quotient.
In particular, the lower-degree terms are retained when multiplying the
equations by a second column.

There are $561^2=314721$ ordered pairs of columns. Projection kills every
pair outside the joint character. Group the others according to their
sorted word in 7,224 possible words, including the 1,854 retained words.
Each has at most six ordered factorizations into two columns. Forward and
reverse tables prove a bijection between contributing pairs and occupied
positions in these groups. This is the reindexing in
[SymAffineNextFullCollect](lean/SP03/SymAffineNextFullCollect.lean).

The [generator](code/sym_affine_next_full.py) solves for multipliers on
the other $7224-1854=5370$ words over $k$. The solver gives 462 ordered
quartic products with one repetition. Of the 108 shorter products by
$g_9,g_{10}$, 44 already occur in the retained list and the 64 others
give 63 distinct targets. Thus $461+63=524$ distinct right sides suffice.
One natural number encodes the 524 coefficients at spacing 28 bits,
with a spare digit. Each word has at most six factorizations and each
uses at most 32 nonzero multipliers. The bound
$$
 6\cdot32\cdot1024^2+1023<2^{28}
$$
prevents carries even after adding the coefficients of the retained
words. [SymAffineNextFullMath](lean/SP03/SymAffineNextFullMath.lean)
decodes the checked equalities. The theorem
[`Next.Full.image_action`](lean/SP03/SymAffineNextFullResult.lean)
gives the exact displayed product in the 1,854 coordinates. Its
companion `small_action` handles the shorter products.

For each of the $11\cdot433$ products of an invariant with a cubic
representative, the proof checks one of four alternatives. The product
has degree at most three, is retained, has a checked expansion, or the
cubic has a smaller invariant factor. In the last case commute the two
invariants and apply induction on the outside index. This proves the
quartic spanning assertion.

## Passage from quintic relations to the three multiplication matrices

The [intermediate quintic presentation](SYM_AFFINE_HIGH.md) has
4,226 words $A_u$. In order,
the groups have sizes 803, 1,569 and 1,854. The middle group consists of
the retained full-length quintics $P_j$, and the final group belongs
to $U_4$. The lower-degree terms in the first group can be ignored only
after taking the image modulo $U_4$.

The 803 relations of [the quintic cancellation calculation](code/sym_affine_high_recycle.py)
have the following block form, with the first 803 columns split at 721.
$$
 J=\begin{pmatrix}I_{721}&D&E&F\\0&I_{82}&G&H\end{pmatrix}.
$$
For the proposed matrix $C$ of size $803\times1569$, write $C_1,C_2$
for the two row blocks. The checks are
$$
 G+C_2=0,\qquad E+DC_2+C_1=0.
$$
[SymAffineNextBetaReduction](lean/SP03/SymAffineNextBetaReduction.lean)
proves that if the rows of $J$ vanish on $A$, these conditions imply
$A_u-\sum_j C_{uj}P_j\in U_4$ for $u<803$. This uses only the asserted
word identifications and membership of the final group in $U_4$.
The proof starts with the last 82 rows.

Let $W_j$ be the first 1,421 retained quartics. For $i=1,2,3$ let $B$
be the unreduced action $g_iW$ in the 4,226 words. Splitting its columns
into the same three groups gives $B=(B_1,B_2,B_3)$. The three matrices
$\beta_i$ used below satisfy
$$
 \beta_i=B_1C+B_2,\qquad
 g_iW_j-\sum_s(\beta_i)_{js}P_s\in U_4 .
$$
[SymAffineNextBeta](lean/SP03/SymAffineNextBeta.lean) verifies the
conversion using 34-bit digits for the large rows and 10-bit digits
for the resulting matrices. In the files the names `B2`, `B3`, `B4`
reflect the convention that index zero is the homogenizer.

## Elimination of the degree-six products

Put $x=g_0$ and $y=g_1$. The retained quintics satisfy
$$
 P_s=yW_{894+s}\ (0\le s<148),\qquad
 P_{148+j}=xW_j\ (0\le j<1421).
$$
Take the 1,717 products
$$
 L=(yP_0,\ldots,yP_{147},xP_0,\ldots,xP_{1568}).
$$
Their last 220 entries are the retained sextics. Write $Y$ for the
matrix of $yP$ in this list and $Z_i$ for that of $g_iP$ for $i=2,3$.
All rows here are interpreted modulo $U_5$. The first 148 rows of
$Y$ are the corresponding rows of the identity, and its remaining
rows are $(0,\beta_1)$. The first 148 rows of $Z_i$ are rows
894 through 1041 of $\beta_iY$, and its remaining rows are $(0,\beta_i)$.
[SymAffineNextPencilSlots](lean/SP03/SymAffineNextPencilSlots.lean)
justifies these substitutions using $g_iU_4\subseteq U_5$.

Each row of $\beta_iY-\beta_1Z_i$ represents zero modulo $U_5$ by
commutativity. Form the $1497\times1717$ matrix $R$ from the first
894 such rows for $i=2$ and the first 603 for $i=3$. The certificate
checks a single product
$$
 A R=(-I_{1497},T).
$$
Here $A$ is a proposed negative inverse for the leading block. The
equation expresses the first 1,497 products in the last 220 slots,
with coefficient matrix $T$. The proof does not require a separate
determinant check. It is given in
[SymAffineNextPencilCommute](lean/SP03/SymAffineNextPencilCommute.lean).

Appending the identity to the last 1,349 rows of $T$ gives the
$1569\times220$ matrix $X$ for $xP$. The first 148 rows of $T$
followed by $\beta_1X$ give the analogous matrix for $yP$.
The [ordered multiplication argument](lean/SP03/SymAffineHighSteps.lean)
therefore gives $U_6\subseteq U_5+\operatorname{span}(\texttt{high})$
once the degree-five spanning statement is known. The two existing
batches of 220 and 211 quintics are products by $g_1$ or $g_2$ of
specified quartics. [SymAffineNextPencilWords](lean/SP03/SymAffineNextPencilWords.lean)
identifies these words and matches all four product matrices used by
[the closing argument](lean/SP03/SymAffineClosure.lean).
There are nine additional generators. With the degree-five bound,
the resulting estimate is $3423+220+9=3652$.

## Lean statements

The degree-six calculation ends in
[`Next.P6.rank`](lean/SP03/SymAffineNextPencilResult.lean).
It takes exactly two inputs, the three action identities packaged as
`Next.P6.Leading` and the inclusion `U₅ ≤ High.lowSpace`. All the
degree-six integer tests are discharged in `Next.P6.tests`. In
particular, the multiplication tables for the final pencil are checked
against the two lists of actual quintic words.

The [quintic proof](lean/SP03/SymAffineHighResult.lean) supplies both
inputs to [the marked target](lean/SP03/SymAffineNextFinal.lean).
Lean verified `Next.rank : Place.RankAtMost (data SymRank.sample) 3652`
with no additional hypotheses. Its axiom report lists only `propext`,
`Classical.choice` and `Quot.sound`. Its scope is the specialized
algebra at the marked sample. The two pieces
`Next.base` and `Next.inputs` are the affine arguments of
[`TracePole.bound`](lean/SP03/SymTracePlace.lean), which also
requires the boundary analysis to pass to independent complex data.

## Reproduction

The checked data are part of the Lean sources. The Python generators
can be rerun independently to compare the complete data and tests.
The [reconstruction log](logs/sym-affine-rebuild.txt) includes the
comparison of the quartic, quintic and degree-six inputs.
The tested versions are Lean 4.37.0-rc1, Python 3.15.2, NumPy 2.5.5 and
python-flint 0.9.0. Run the following from the workspace root with
a Python interpreter containing those two packages. The C++ stages
of the [table generator](code/sym_affine_high_tables.py) require C++17
and BLAS or Apple Accelerate.

```sh
work=$(mktemp -d)
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python -B symplectic-ed/code/sym_affine_next_full.py --compare
python -B symplectic-ed/code/sym_affine_high_tables.py "$work"
python -B symplectic-ed/code/sym_affine_high_recycle.py "$work"
python -B symplectic-ed/code/sym_affine_next_beta.py "$work" --relations
python -B symplectic-ed/code/sym_affine_next_pencil.py "$work" --compare
```

The generator option `--write` emits the corresponding Lean data.
The source tables and Boolean checks use kernel reduction. The full
marked-data target and the three useful intermediate targets are
available separately.

```sh
LEAN_NUM_THREADS=1 lake build +SP03.SymAffineNextResult
LEAN_NUM_THREADS=1 lake build +SP03.SymAffineNextBetaResult
LEAN_NUM_THREADS=1 lake build +SP03.SymAffineNextPencilResult
LEAN_NUM_THREADS=1 lake build +SP03.SymAffineNextFinal
```

The [replay log](logs/sym-affine-next-replay.txt) records the individual
module names, independent `leanchecker` commands and exit codes.
All 58 modules in the `SymAffineNext` family passed replay in 14 batches.

## Declaration of AI assistance

OpenAI Codex developed the quartic reduction, the degree-six pencil
calculation, the table generators and their Lean proofs.
