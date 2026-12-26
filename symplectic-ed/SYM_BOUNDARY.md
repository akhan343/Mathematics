# Two finite projective checks for SP-03

The two projective tests arise from the [marked pole law](lean/SP03/SymSpectrumResult.lean).
This note covers the common quadratic and cubic steps and a sufficient
criterion based on degree-twelve row spans. The [power certificate](SYM_POWER.md)
uses the same cubic result and directly excludes nonzero points.
It avoids the remaining 23,876 higher-degree reductions per test in
the [row-span criterion](lean/SP03/SymInputResult.lean).

## What Lean checks

At degree $d$, call a relation valid if every product of it with $12-d$
variables belongs to the span of the specified degree-twelve equation
multiples. This is the submodule [Steps.valid](lean/SP03/SymTracePlaceSteps.lean).
Multiplication by a variable preserves validity at the next degree. No
Hilbert function or independence of the surviving words is assumed.

1. [Frame](lean/SP03/SymBoundaryFrame.lean) identifies the 32 columns with
   the actual inverse chart. [Rows](lean/SP03/SymBoundaryRows.lean) checks
   the oriented equations, the linear trace multiplied by every variable,
   and each alternative quadratic trace. [Columns](lean/SP03/SymBoundaryColumns.lean)
   combines both orders of each mixed monomial and checks the 528-column bijection.
2. [Product](lean/SP03/SymBoundaryProduct.lean) proves the packed integer
   products correct in the prime field. The inner dimension is 162 and
   $162\cdot1024^2<2^{28}$. For each test the multiplier on the other test's
   last row vanishes. The first 128 columns of the product are the identity.
   The remaining 400 columns determine [all quadratic products](lean/SP03/SymBoundaryStart.lean).
3. [Edge](lean/SP03/SymBoundaryEdge.lean) puts coordinate zero, the trace
   pivot, last. If a word begins with $x_j$ and the outside factor $x_i$
   comes later, commute $x_i$ past $x_j$, apply the previous table and
   recurse with outside factor $x_j$. The order strictly decreases. A
   retained product needs no reduction. This leaves only the missing
   products with $i$ no later than $j$. See the [canonical row proof](SYM_CANONICAL.md)
   for the corresponding numerical method.
4. [Pencil](lean/SP03/SymBoundaryPencil.lean) and
   [Shift](lean/SP03/SymBoundaryShift.lean) close degrees eleven and twelve
   from the degree-ten rows described below. The numerical checks on the
   small matrices are unconditional. Matching those matrices to the
   polynomial products is part of the degree-ten input.

## Row counts in the degree-twelve criterion

The [lists](lean/SP03/SymBoundaryWords.lean) encode every retained word by
its first variable and an index into the previous list. The
[checks](lean/SP03/SymBoundaryMiddle.lean) require membership in the span
of the retained words plus valid relations, except for the prescribed
coefficients of the two pencil slices. The [counts](logs/sym-boundary.txt)
are computed by the list generator.

| Incoming degree | Ordinary traces | Mixed traces |
|---:|---:|---:|
| 3 | 643 | 643 |
| 4 | 3,834 | 3,834 |
| 5 | 9,757 | 9,696 |
| 6 | 3,291 | 3,323 |
| 7 | 2,141 | 2,142 |
| 8 | 2,515 | 2,543 |
| 9 | 1,792 | 1,792 |
| 10 | 546 | 546 |
| **Total** | **24,519** | **24,519** |

These are counts of individual polynomial claims. They have very different
costs and are not independent proof tasks. A single row reduction may
settle many claims. Lean verifies degree three. The rows in degrees four
through ten belong to the longer criterion.

## The two cubic determinants

The cubic step has $3284$ canonical products before retaining $2641$.
Modulo those retained products, assign each of the remaining 643 a
distinct coordinate vector and assign zero to the retained products.
For $b_s=x_a x_b$ in the 400-word list, write $E(i,s)$ for the
coordinates of $x_i b_s$. If $i$ follows $a$ in the order, the verified
quadratic table $T$ gives the recursion
$$
 E(i,s)=\sum_k T(i,b,k) E(a,k).
$$
Thus no new multiplication table is assumed. The rows
$$
 \sum_k T(j,l,k) E(i,k)-\sum_k T(i,l,k) E(j,k)
$$
are zero modulo the polynomial relations and retained words when
evaluated on the missing monomials. [Lean proves](lean/SP03/SymBoundaryCubic.lean)
that invertibility of the square matrix of [selected rows](lean/SP03/SymBoundaryJobs.lean)
puts every omitted monomial in the required span.

The [selector calculation](code/sym_boundary_cubic.py) found 643
independent rows among 804 candidates for each test. It obtained
determinants **228** for the ordinary test and **378** for the mixed
test modulo 1009. These numerical values are external. Nonvanishing of the full
determinants is one sufficient condition.

The current proof instead uses [eight blocks per test](lean/SP03/SymBlockData.lean)
of orders 81, 91, 69, 91, 62, 91, 67 and 91. Lean verifies every
right inverse, the [coverage of the missing products](lean/SP03/SymBlockCover.lean)
and the [assignment of their columns to blocks](lean/SP03/SymBlockResult.lean).
The [Agrees condition](lean/SP03/SymBlockTransfer.lean) asks
that each commutation have the stored coefficients on its block and
zero coefficients on the other seven. The [independent checker](code/sym_block_match.py)
reads the Lean data, constructs sparse coordinate vectors recursively,
and compares all $643^2$ entries per test, including the zeros. It uses
integer arithmetic in the Python standard library. All 826,898 entries
matched.

Lean proves that the [quadratic reductions](lean/SP03/SymGradeTable.lean)
respect the three signs of the marked chart. By induction in the outside
letter, so do the [cubic coordinates](lean/SP03/SymGradeCoords.lean).
Every stored row and column in a block has the same [checked label](lean/SP03/SymGradeBlock.lean).
The [support theorem](lean/SP03/SymGradeResult.lean) therefore discharges
all 721,340 off-block zeros. The [cubic proof](lean/SP03/SymCubicResult.lean)
checks all 105,558 within-block entries, 52,779 per system, including
zeros. This verifies the entire pair of $643\times643$ commutation
matrices.

The [sparse table](lean/SP03/SymSparse.lean) gives the support and
coefficients of each quadratic pivot. The [coordinate lookup](lean/SP03/SymPosition.lean)
identifies a canonical product with its position in the checked block.
Each nonzero vector of missing cubic coefficients is encoded using
96 positions in base $2^{28}$. In the two systems the largest block
has order 91. [SymCubicWord](lean/SP03/SymCubicWord.lean) bounds each
digit of the linear combinations and checks the two sides modulo
1009. [SymCubicTransfer](lean/SP03/SymCubicTransfer.lean) identifies
those coordinates with the recursively defined commutations.
The [kernel replay](logs/sym-cubic-replay.txt) covers all fourteen modules.

## Why two degree-ten slices suffice

Use column vectors of polynomials. Let $u$ denote the 75 selected
degree-nine words and $v$ the 38 retained degree-ten words. Write $x=x_1$
and $y=x_2$ with zero-based indices. The two [specified slices](lean/SP03/SymBoundaryTailData.lean)
require $xu=Av$ and $yu=Bv$ modulo valid relations. For each test the
external computation selects 75 independent rows of $[A\ B]$ from 509.
To find the certificate, write a kernel vector as $(a,b)$ and choose a
row $w$ with $wa=1$ and $wb=0$. Put $N=-bw$ and solve
$M[A\ B]=[N\ I]$. [Lean checks](lean/SP03/SymBoundaryTailCheck.lean)
the three identities actually used,
$$
 MA=N,\qquad MB=I,\qquad N^2=0.
$$
Commuting $x$ and $y$ on $u$ gives $xBv=yAv$. Thus $xv=yNv$
and $x^2v=y^2N^2v=0$. The 546 obligations consist of the 150
prescribed products and 396 further products by $x$.

Every degree-nine and degree-ten representative begins with $x$.
Consequently any variable times a degree-nine word can be rewritten as
$x$ times a combination of degree-nine words, using the preceding step.
The same holds in degree ten. Moving each of two outside variables past
the initial $x$ now reduces every degree-twelve product to a combination
of the entries of $x^2v$. In particular all 32 pure twelfth powers vanish
modulo the required Macaulay row span.

## Reproduction

From the project directory run the following with the [rank dependencies](SYM_RANK.md).

    python3 code/sym_boundary.py
    python3 code/sym_trace.py --alternate --save-tail build/sym-trace
    python3 code/sym_boundary_tail.py build/sym-trace
    python3 code/sym_boundary_words.py build/sym-trace
    python3 code/sym_boundary_cubic.py build/sym-trace
    python3 code/sym_block_cover.py
    python3 code/sym_grade_table.py
    python3 code/sym_block_match.py
    python3 code/sym_sparse.py
    python3 code/sym_position.py
    python3 code/sym_cubic.py

The generation scripts compare their Lean source with
the stored files. Append `--write` to regenerate. The second writes small
local checkpoints using the host binary layout. From the workspace root
run `lake build +SP03.SymCubicResult`. All concrete evaluations in these
modules use kernel reduction.

## Declaration of AI assistance

GPT-6, used through OpenAI Codex, developed the pencil argument, the
formalization, the computations and this note.
