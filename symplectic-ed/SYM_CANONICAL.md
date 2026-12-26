# Canonical products in the SP-03 projective checks

The [external calculation](code/sym_trace.cpp) uses the product reduction
in [Block::apply](code/sym_rank.cpp). The following Lean results prove
the algebraic rules behind that reduction in terms of the actual
[degree-twelve Macaulay span](lean/SP03/SymTracePlaceSteps.lean).
The coefficients and pivot identities for the large numerical blocks
remain inputs to these results.

## One degree step

Write $f\equiv_d g$ if every monomial multiple of $f-g$ with multiplier
degree $12-d$ belongs to the prescribed degree-twelve row span.
This is membership of $f-g$ in `Steps.valid c polar d`. The relation
is linear and multiplication by any variable raises the index by one.

Suppose the old words are $u_l$ in degree $d$ and the current words are
$v_j=X_{a_j}u_{b_j}$ in degree $d+1$. A verified table $T$ gives
$$
 X_i u_l\equiv_{d+1}\sum_k T_{ilk}v_k .
$$
The pair $(i,j)$ specifies the product $X_i v_j$. For a chosen weight
$w$ on the outside letters, call this pair canonical if
$w(i)\le w(a_j)$. List the canonical products as $q_h$. On these
products set $R_{ij}$ to the corresponding unit coordinate vector.
For the other products require the vector equality
$$
 R_{ij}=\sum_k T_{i b_j k}R_{a_j k}.
$$
[Canonical.table](lean/SP03/SymCanonical.lean) proves
$X_i v_j\equiv_{d+2}\sum_h R_{ijh} q_h$ by induction on $w(i)$.
Indeed $X_i v_j=X_{a_j}(X_i u_{b_j})$ and $w(a_j)<w(i)$ at every
recursive use. Neither uniqueness of normal forms nor linear
independence of the retained products is required.

## Relations and elimination

For a job $(i,j,l)$ the canonical commutation row is
$$
 \sum_k T_{jlk}R_{ik}-\sum_k T_{ilk}R_{jk}.
$$
It represents the difference between two expansions of $X_iX_j u_l$.
`Canonical.difference_mem` proves it valid. The positive term uses
outside letter $i$. In the C++ loop with variables `j < i` the
corresponding Lean job thus has the order `(j,i,l)`.
Choose any sufficient list of jobs. An additional valid product row $f$
can be included by replacing it with $\sum_{i,j} f_{ij}R_{ij}$ using
`Canonical.project_mem`. In degree four the trace quartic can be handled
this way after `Steps.generator_mem`, or imposed after the first
elimination by a second application of `Canonical.table_of_span`.

Let $M$ consist of the chosen canonical rows, $A$ be a proposed matrix
reducing the $q_h$ to the surviving list, and $E$ select those survivors
from the $q_h$ in order. The exact requirement `Canonical.Spanned` is
that every row of $I-AE$ belongs to the row span of $M$. There are two
verified ways to prove it.

* [spanned_of_matrix](lean/SP03/SymCanonicalRows.lean) accepts
  $LM=I-AE$ for an explicitly supplied matrix $L$.
* [spanned_of_lu](lean/SP03/SymCanonicalProfile.lean) accepts
  $LH=M_{\rm selected}$ on any selected rows, with $L$ lower triangular
  and its diagonal nonzero. It also checks the implications of $HA=0$
  and a profile specifying that every column is free or a pivot.
  A free column has the corresponding unit row in $A$. For each pivot
  there is a row of $H$ with a nonzero pivot entry and all other nonzero
  entries strictly later. Lean uses natural-number weights for both
  triangular orders, increasing for the rows of $L$ and decreasing for
  the columns of $H$ in standard echelon order.

For the second method, forward induction gives each row of $H$ as a
member of the row span of $M$. Set $C=I-AE$. Free rows of $C$ vanish
and $HC=H$. Back substitution at each nonzero pivot proves that every
row of $C$ belongs to the same span. There is no need to record an
inverse of the pivot minor or to verify that every row of $M$ was used.

## Lean interface

Import `SP03.SymCanonicalStart` for the full interface. The algebraic
results have namespace
`SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical`.
Use `SP03.SymCanonicalProfile` when only the generic field lemmas are
required.

| Application | Result |
|---|---|
| `table t sw fix` | First pass, given the previous table, the `Swaps` equations and the `Fixed` unit rows. |
| `table_of_span r rows span` | Compose table `r` with $A$ by matrix multiplication, given validity of each row and the span certificate. |
| `passes t sw fix jobs span sw' start` | Verify a proposed second pass by the same recurrence with canonical rows initialized from $A$ via `Starts`. |
| `next chain t sw fix jobs span` | Extend the chain by one degree using the computed product $RA$. |

The [marked chart connector](lean/SP03/SymCanonicalEdge.lean) uses
`SP03.SymBoundary.Tail`. Letter zero is the eliminated trace pivot.
The [initial table](lean/SP03/SymBoundaryStart.lean) already contains
the correct reductions for all 32 letters. Whenever no current word
starts with zero, `restore s T R` fills its missing outside rows by
$$
 R'_{0j}=\sum_k T_{0 b_j k}R_{a_j k}.
$$
All other outside rows are unchanged. The corresponding proof helpers
are `restore_swaps`, `restore_fixed` and `restore_start`. With zero
last in the [chosen order](lean/SP03/SymBoundaryEdge.lean), the filled
rows need no further certificates. `restore_differences` proves the
commutation rows are unchanged for jobs using two nonzero letters.

The [degree-three specialization](lean/SP03/SymCanonicalStart.lean)
checks in the Lean kernel that none of the 400 quadratic words begins
with the pivot. Thus `Tail.cubic_table p sw fix` needs only the first
pass equations for nonzero letters in either test. It supplies the full
32-letter table on the canonical products, before elimination.

Finally, `edge_of_table` or `edge_of_span` gives the corresponding
`Tail.Edge` required in [the middle degrees](lean/SP03/SymBoundaryMiddle.lean).
For a computation split into character blocks, the stated table
equalities are on the full index sets. One must justify the omitted
coefficients as zero and align the selected column lists when assembling
the blocks.

## Reproduction

From the workspace root, with the pinned Lean toolchain, run

    lake build +SP03.SymCanonicalStart

The printed dependencies of the principal results are propositional
extensionality, classical choice and quotient soundness.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed these Lean proofs and wrote this note.
