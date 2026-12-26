# Degree five at the marked SP-03 sample

The [affine filtration](SYM_AFFINE.md) uses the symmetric chart over
$k=\mathbf F_{1009}$ with diagonal $(1,5,12,70,23,68,83,37)$ and marks
$7,11$. Write $U_d$ for the projection of polynomials of degree at most
$d$ to the simultaneous negative character of the three involutions.
Let $x_0=1$ and $x_{i+1}=g_i$ for the eleven fixed coordinate functions,
with $0\le i\le10$. The index shift allows multiplication by $1$ to
retain lower degrees throughout the calculation.

This part of the proof places $U_5$ in the span of [3423 specified words](lean/SP03/SymAffineWords.lean).
Of these, 1569 have degree five. The other 1854 also appear in
[the quartic calculation](lean/SP03/SymAffineNextResult.lean).
An additional output is multiplication by $g_1,g_2,g_3$ from the
1421 quartic representatives to the 1569 quintic representatives,
modulo $U_4$. The subsequent pencil calculation uses those actions.

These are statements in the marked quotient over $k$. No assumption
of independence of a spanning family is needed. Transfer to independent
parameters and the complex field is a separate step.

## Lean results

[The verified degree-five theorem](lean/SP03/SymAffineHighComputed.lean)
proves `SP03.SymAffine.High.fifth`, the inclusion

$$
U_5\subseteq\operatorname{span}_k\{\operatorname{image}(w)\mid w\in\mathrm{low}\}.
$$

Its corollary `High.fifth_bound` gives $\dim_k U_5\le3423$.
[The three action theorems](lean/SP03/SymAffineHighResult.lean),
`High.Beta.valid1`, `High.Beta.valid2` and `High.Beta.valid3`,
supply the multiplication tables modulo $U_4$. The
[algebraic bridge](lean/SP03/SymAffineHighBridge.lean) takes three
finite checks. All 1444 folded commutations, all six ordinary
multiplication tables and all 803 sextic cancellations have passed
in the Lean kernel. The axiom reports for the resulting theorems
contain only `propext`, `Classical.choice` and `Quot.sound`.
[Independent kernel replay](logs/sym-affine-high-replay.txt) covered all
107 `SymAffineHigh` modules. All nine `leanchecker` runs exited with status 0.

## Ordered products

Let $a_t$ denote the representatives at one stage and $b_l$ those
at the preceding stage. The stored rows $B_i(l)$ satisfy

$$
 x_i b_l=\sum_t B_i(l,t)a_t.
$$

If $a_t=x_j b_l$ with $j<i$, commutativity gives

$$
 x_i a_t=x_j\sum_s B_i(l,s)a_s.
$$

The outer index strictly decreases, so processing outer indices from
largest to smallest terminates. Within each group of words with first
factor $x_j$, the shorter indices $l$ lie in at most three intervals.
[The folding proof](lean/SP03/SymAffineHighFold.lean) works for a
general table satisfying these identities. At degree five and degree
six, respectively, the numbers of retained input slots for each outer
index are as follows. Outer indices above six have no ordered slots.

| Outer index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Degree five | 1854 | 1421 | 1042 | 714 | 434 | 199 | 6 | 5670 |
| Degree six | 4226 | 2372 | 951 | 54 | 0 | 0 | 0 | 7603 |

At degree four, all $11\cdot433=4763$ products are needed for these
reductions. Of them, 3494 are retained, 783 are among the 524 distinct
[solved products](lean/SP03/SymAffineNextFullResult.lean), and 486
follow by commuting an invariant past an earlier one and using an
already determined lower-degree row. The
[quartic extension](lean/SP03/SymAffineHighFourProof.lean) accounts for
duplicates and keeps every affine correction.

## The ordinary quintic calculation

Applying the folding procedure to selected identities
$x_j(x_i b_l)-x_i(x_j b_l)=0$ gives 1444 relations $R$ on the 5670
ordered slots. Order the slots by decreasing outer index, then by
increasing representative index, starting at zero. The eliminated
positions are

$$
 [0,1293)\;\cup\;[1308,1313)\;\cup\;\{1315\}\;\cup\;[1353,1498).
$$

There are 4226 remaining positions. Write $A_5$ for their ordered
representatives. For each eliminated position $p_i$, the
[linear-combination certificate](lean/SP03/SymAffineHighSolve.lean)
checks

$$
 L_iR + \operatorname{pad}(T_i)=e_{p_i},
$$

where the padding inserts zeros at the eliminated positions. This
expresses the corresponding product in terms of $A_5$. FLINT finds
determinant 437 modulo 1009 for the selected minor. The Lean proof
uses the displayed identities directly.

[The action checks](lean/SP03/SymAffineHighOrdinary.lean) then cover
all 1854 quartic representatives for each of $x_1,\ldots,x_6$.
In an unordered product, the first factor of the input identifies a
strictly earlier outer index. Multiplication either retrieves a row of
that earlier action, multiplies the earlier table by a quartic row, or
places a lower-degree row in the last 1854 coordinates.

## Recovering 803 quintic relations from degree six

Of the 7603 ordered sextic slots, the first 3377 represent sextics and
the last 4226 represent $A_5$. The cancellation uses 1767 selected
commutations on the ordinary quintic action tables. Their inner indices
are quartic representatives, numbered from zero.

| Outer pair $(i,j)$ | Inner indices $l$ | Count |
|---|---|---:|
| $(3,2)$ | $[0,145)$ | 145 |
| $(4,2)$ | $[0,145)$ | 145 |
| $(4,3)$ | $[0,654)\cup[669,674)\cup\{676\}$ | 660 |
| $(5,2)$ | $[0,145)$ | 145 |
| $(5,3)$ | $[0,630)$ | 630 |
| $(6,2)$ | $[0,42)$ | 42 |

The [weights](lean/SP03/SymAffineHighWeights.lean) specify linear
combinations of these identities. The proof first combines entries
within each pair and then folds the six pairs into a single ordered
row. The first 721 rows have zero sextic part and give relations on
$A_5$. Multiplying each by the six fixed variables supplies 4326
additional candidate rows. Another 82 combinations of these and the
original commutations also have zero sextic part.
[The induction](lean/SP03/SymAffineHighResidual.lean) uses only
the first 721 relations in the second stage.

The resulting [803 rows](lean/SP03/SymAffineNextBetaJ.lean) have
block form

$$
 J=\begin{pmatrix}
 I_{721} & D & E & F \\
 0 & I_{82} & G & H
 \end{pmatrix}
$$

with trailing blocks of widths 1569 and 1854. Eliminating the first
803 positions modulo $U_4$ gives the
[coefficient table](lean/SP03/SymAffineNextBetaConcrete.lean)
$C$. The remaining positions of $A_5$ coincide with the 3423 specified
words. For the span bound it suffices to check only products by fixed
variables no larger than the input's first fixed variable. All the
other products reduce by commutation as in the
[filtered span argument](lean/SP03/SymAffineHighSteps.lean).
[The final application](lean/SP03/SymAffineHighApply.lean) uses the six
actions and $C$. Multiplying by the same $C$ in each of the three
required actions supplies the inputs to the degree-six pencil.

## Arithmetic and reproducibility

The [packed arithmetic](lean/SP03/SymAffineHighLanes.lean) stores entries
in 34-bit lanes. The bound $16000\cdot1023^2<2^{34}$ prevents carries
in the inner products. For normalization, replacing a factor of 1024 by
15 preserves each residue modulo 1009. The
[normalization proof](lean/SP03/SymAffineHighNormalize.lean) bounds
the number of replacements and verifies the final subtraction.
[The literal reader](lean/SP03/SymAffineHighLoad.lean) produces ordinary
natural number literals. The [generator](code/sym_affine_high_dense.py)
writes each coefficient as two base-32 digits, low digit first, starting
at ASCII 48. A high character from `P` through `Z` marks a run of zeros.
For a low digit $x$ and high character $y$ positions after `P`, the run
has length $1+x+32y$. Longer runs use multiple pairs. All table bounds,
commutations and coefficient identities are checked separately in Lean.

The ordinary commutations, row combinations and sextic cancellations
each split into independent files. The final file of each group imports
its predecessors and joins their proofs. This lets Lake check disjoint
intervals concurrently when memory permits.

From the project directory containing [requirements.txt](requirements.txt),
the following commands reproduce the numerical inputs and compare the
generated sources with the checked-in files. Use a Python environment
with those dependencies installed. Set `python_bin` to the interpreter
path if it differs from `python3`. The
[full reconstruction run](logs/sym-affine-rebuild.txt) includes the
preceding quartic and subsequent pencil checks.
The test environment used Python 3.15.2, NumPy 2.5.5, python-flint 0.9.0,
C++17 and Apple's Accelerate BLAS. The C++ generators also support a
CBLAS installation with `-lblas`. The scripts read the existing
lower-degree data. Their matrix products use integer summands whose
absolute sums are below $2^{53}$, so the binary64 computations are exact.

```sh
python_bin=python3
code="$PWD/code"
work="$(mktemp -d)"
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
"$python_bin" -B "$code/sym_affine_high_tables.py" "$work"
"$python_bin" -B "$code/sym_affine_high_four.py" "$work"
"$python_bin" -B "$code/sym_affine_high_five.py" "$work"
"$python_bin" -B "$code/sym_affine_high_solve.py" "$work"
"$python_bin" -B "$code/sym_affine_high_recycle.py" "$work"
"$python_bin" -B "$code/sym_affine_high_beta.py" "$work"
"$python_bin" -B "$code/sym_affine_next_beta.py" "$work" --relations
"$python_bin" -B "$code/sym_affine_high_actions.py" "$work"
"$python_bin" -B "$code/sym_affine_high_weights.py" "$work"
```

The Lean build requires only the sources, including the literal tables.
From the Lake workspace root, use the repository's pinned Lean toolchain.

```sh
LEAN_NUM_THREADS=1 lake build +SP03.SymAffineHighResult
```
