# Finite tests for escaping branches of SP-03

The escaping count on a free ray has an exact decomposition, and each pole on a conic is determined by finitely many coefficient matrices. Lean verifies both statements. **The upper bound of 416 is open.**

## Separating the remaining counts

Let \(U=D+tV\), with the eight diagonal entries of \(D\) and the 64 entries of \(V\) jointly algebraically independent over \(\mathbb Q\). Write \(L\) for the number of escaping solutions whose leading matrix lies on the base conic and \(O\) for the number outside all eight conics. Each solution is a critical matrix over the Hahn field with complex coefficients and rational exponents. Distinct conjugates count separately.

[Transfer](lean/SP03/EscapeCeilTransfer.lean) proves that all eight conics have the same count, even after imposing any restriction on the leading exponent. [The count](lean/SP03/EscapeCeilCount.lean) gives

\[
L\ge52,\qquad \#\mathrm{Esc}=8L+O,\qquad
D_4\ge31392+8(L-52)+O .
\]

These statements need neither finiteness of the diagonal fiber nor a projective certificate. When the diagonal fiber is finite, [`degree_residual`](lean/SP03/EscapeCeil.lean) proves the exact formula

\[
D_4=31392+32(b_*-750)+8(L-52)+O.
\]

The three corrections are nonnegative. Hence the degree is 31,392 exactly when \(b_*\le750\), \(L\le52\), and \(O=0\). The [projective criterion](lean/SP03/ConeCriterion.lean) suffices to eliminate \(O\).

## Why a finite prefix works

For two critical matrices \(X,Z\) for the same input, put \(A=X-Z\) and \(R(X)=(U-X)^T XJ\). The [cubic identity](lean/SP03/EscapeCeilContact.lean) is

\[
2(\operatorname{value}(U,X)-\operatorname{value}(U,Z))
=\operatorname{tr}\big(A^TJA(R(X)-R(Z))\big).
\]

Suppose \(X,Z\) are distinct and their orders are at least \(q\le0\). If \(r\) is the order of their difference, the [contact theorem](lean/SP03/BoundaryRouteContact.lean) forces a nonzero coefficient at \(r+1\) on the left. The right side has order at least \(3r+q\), giving \(r\le (1-q)/2\). When \(q<0\) and the leading matrix \(W\) of \(X\) satisfies \(JW=iW\), [linearizing the two matrix equations](lean/SP03/EscapeCeilEigen.lean) forces the order-\((q+r)\) coefficient of the multiplier difference to vanish if \(r>q\). This makes the bound strict. The [base conic](lean/SP03/EscapeCeilSectors.lean) has this eigenvalue.

Fix a leading exponent \(-k/s\) and allow all exponents in \(s^{-1}\mathbb Z\), where \(s,k>0\). The first \(N=\lceil(s+3k)/2\rceil\) matrices determine the branch. Agreement with a series on that lattice through these coefficients also rules out any later ramification, by applying uniqueness to a twist. See [the prefix lemma](lean/SP03/EscapeCeilGrid.lean).

For \(H=s+3k+N\), use \(H\) unknown coefficient matrices \(A_i\) at powers \((i-k)/s\) for \(0\le i<H\). Impose the [quadratic equations](lean/SP03/EscapeCeilCheck.lean) at powers \((n-2k)/s\) for \(0\le n<H\), and require the leading matrix to be nonzero in the base conic span. [`Grid.feasible_iff` and `Grid.exact_count`](lean/SP03/EscapeCeilExact.lean) prove that projecting this system onto the first \(N\) matrices counts exactly the full solutions on the lattice. Existence follows from the project's jet lifting theorem and uniqueness follows from the strict bound. Multiple completions of a prefix contribute only one point.

| Leading exponent | \(s\) | \(k\) | Matrices retained \(N\) | Matrices tested \(H\) | Upper bound needed per conic |
|---|---:|---:|---:|---:|---:|
| \(-1\) | 1 | 1 | 2 | 6 | 2 |
| \(-1/3\) | 3 | 1 | 3 | 9 | 18 |
| \(-1/2\) | 2 | 1 | 3 | 8 | 16 |
| \(-3/4\) | 4 | 3 | 7 | 20 | 16 |

[The four individual lower bounds](lean/SP03/EscapeCeilInventory.lean) are proved for these leading exponents on every free ray, without a restriction on later denominators. If \(L=52\), the 416 labels exhaust the conic poles. Their leading coefficients distinguish them at each exponent. A twist through the denominator of that exponent fixes the leading coefficient, so [it fixes the entire branch](lean/SP03/EscapeCeilEquality.lean). This proves that each branch at equality has exactly the denominator in the table.

## Remaining exclusions

[`Grid.classification_iff`](lean/SP03/EscapeCeil.lean) reduces exhaustion by the four rows to the absence of feasible prefixes of any other primitive pair \((s,k)\). A prefix is primitive if its nonzero coefficient exponents have least common denominator \(s\). This condition detects the [least period of the entire solution](lean/SP03/EscapeCeilPeriod.lean). The period is at most \(L\), hence at most 536,867,040 by the existing symmetry upper bound.

For a second cutoff, specialize the monic distance eliminant to \(U\). Let \(C\) be the maximum of zero and the ceilings of the negative orders of its nonzero coefficients. [The depth bound](lean/SP03/EscapeCeilHeight.lean) gives \(k\le(1+C)s\) since a pole of order \(-k/s\) forces a nonzero critical value coefficient at \(1-k/s\). This leaves a finite family in principle. The coefficient bound \(C\) has not been evaluated and a direct enumeration would be impractical.

[`Grid.local_iff_tests`](lean/SP03/EscapeCeil.lean) proves that \(L\le52\) is equivalent to excluding all unexpected primitive pairs and proving the four projected bounds. This equivalence needs no projective or diagonal hypothesis beyond the free, independent data. For the full degree, [`Grid.degree_iff_tests`](lean/SP03/EscapeCeil.lean) assumes a finite diagonal fiber and requires in addition \(b_*\le750\) and \(O=0\). The reductions leave these tests open.

## Reproduction

From the workspace root with Lean 4.37.0-rc1 run

```sh
LEAN_NUM_THREADS=4 lake build +SP03.EscapeCeil
LEAN_NUM_THREADS=1 lake env leanchecker --verbose SP03.EscapeCeil{,Check,Contact,Count,Eigen,Equality,Exact,Grid,Height,Inventory,Period,Sectors,Transfer}
```

The endpoint and its intermediate modules print their axiom dependencies.

## Declaration of AI assistance

OpenAI Codex developed the Lean modules and this research note.
