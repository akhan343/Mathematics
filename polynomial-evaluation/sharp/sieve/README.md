# An integer sieve for eight and nine products

Run `python3 -B check.py`. The checked output is in [result.txt](result.txt).
The bounds are **d(8) ≤ 56** and **d(9) ≤ 72**. This conventional proof
uses an exhaustive Python computation. A separate [Lean proof](../Transfer/Small.lean)
establishes the same bounds using a narrower four-pivot search. It
does not rely on this script. The two endpoint rows still have candidates.

## Proof

Use the independent-output argument from [the earlier proof](../../frontier/bounds.tex).
If degree-r outputs are dense, there is a program over a characteristic-zero
extension field with algebraically independent coefficients through r,
and all higher coefficients zero. Indeed a nonzero rational polynomial
does not vanish on every exact-degree vector. For each finite set of
such polynomials pick a real program avoiding the zero locus of their
product. Take an ultraproduct over finite sets with an ultrafilter
containing all inclusion tails. All programs can be padded to one fixed
shape, and register degrees are bounded by 2^m, so evaluation commutes
with the ultraproduct. It suffices to exclude this independent output.
The argument requires no bound on real parameters.

Let D be the decreasing list of degrees of nonzero vectors in the
current span. An echelon basis has one monic vector per pivot, with
zero coefficients at other pivots. Let s bound the number of scalars
over the rationals needed to generate a field defining this basis.
Initially D = (1,0) and s = 0. An active product of positive-degree
factors can be taken monic with both constant terms zero, by adding old
vectors and scaling. At gate i it costs at most 2(i-1) scalar
parameters, two per lower positive pivot. The readout costs at most
m+2. Thus r+1 ≤ m²+2. A redundant product can be deleted and would
give r ≤ (m-1)²+1, impossible in the tested range r ≥ m²-m for m ≥ 5.
All gates must add pivots. With n gates left, the raw cost still
available for products is n(2|D|+n-5). At the next pair subtract
the two zero-based indices of the chosen degrees, since those higher
pivots are unavailable in their factors. Each step at most doubles the
largest degree.

The new pivot z is the sum a+b unless that sum is in D. In that case
all absent positive degrees below the sum are tested. The cost increment
is at most the number of missing degrees below z, by normalizing and
clearing all old pivots. At D = (4,2,1,0), z = 8, the degree-7 coefficient
is already known, twice the cubic coefficient of the quartic pivot.

The two alternative bounds in `one_side` use the forced rows in
[Xu and Wang's formulation](../upstream/KhanBounds/Fees.lean).
Record the degree-A monic factor F in full, modulo constants. For
the monic degree-B factor G, process positive lower pivots j in
descending order. The coefficient at degree A+j of FG is the
coordinate of G at j plus an expression in already known data.
If A+j > z and A+j is absent from D, this coefficient is forced by
eliminating old pivots strictly above it, whose coordinates are already
known. Thus no scalar need be recorded for that j. This argument works
in either order. After the final product only pivots ≤ r are available
for the output, which must have r as a pivot.

The gap test is [the earlier sparse-top lemma](../../lean/MF25/Gap.lean).
Suppose the largest old pivots are c > y > u, with y < z < c and
2u < z. All active products through the current one have degree at
most c by nestedness, so both factors have degree below c. Write each
factor as a scalar times the monic pivot Y of degree y plus a vector
of degree ≤ u. Modulo polynomials of degree below z, every product
therefore belongs to Y times the old space. Since the inputs have
degree below z, a degree-z vector forces z-y to be an old pivot.

## Two final gates

An additional test uses the last two products jointly, as in
[Xu and Wang's terminal argument](../upstream/KhanSieve/EndPair.lean).
Here a coarser rank bound suffices. Suppose the penultimate gate
introduces a new maximum x > r. The last gate must have degree x.
If larger it contributes a still higher unique pivot and can be
deleted. If smaller, its two factors lie in the space preceding the
penultimate gate, and the latter gate can be deleted since its
degree x cannot be canceled. These cases are counted under `unused`.

In the equality case both last factors also belong to that preceding
space since both have positive degree strictly below x. Write d = m-1
for its number of nonconstant pivots. The output is a linear combination
of its m basis vectors plus a quadratic form in those d nonconstant
vectors, a sum of two scalar multiples of products of linear forms.
Its symmetric matrix has rank t ≤ 4. Some t-by-t principal submatrix
is invertible, since one can choose coordinate vectors forming a basis
modulo the radical of the symmetric form. Putting those coordinates
first, its blocks are A, B, transpose(B), transpose(B) A⁻¹ B. It costs
at most t(t+1)/2 + t(d-t) ≤ 4d-6 parameters, including the zero-rank
case. Hence r+1 ≤ s_before + m + 4d-6, with s_before the cost before
both terminal products. Violations are counted under `rank`.

The terminal tests remove respectively one and two paths at (8,57),
and three and one paths at (9,73). All larger degrees through m²+1
are already excluded before these tests. Caching preserves counts
because the tests use exactly the stated degrees and cost and, for the
last gate, the previous pivot and the cost before its introduction.
The calculation includes unordered factors and all possible drops
without assuming that a feasible combinatorial history is realizable.
No monotonicity of coverage in the target degree is used.

## How the Lean proof differs

Build `lake build +Transfer.Small` in the parent directory once the
upstream dependency is prepared. Theorems `MF25.upper_eight` and
`MF25.upper_nine` prove the two inequalities. `MF25.equation_from_eight`
and `MF25.separation_from_eight` give an algebraic obstruction and
positive distance at every degree strictly above m(m−1) for m ≥ 8.
The proof uses [Xu and Wang's KhanSieve](../upstream/KhanSieve/Main.lean)
with changed numerical estimates and an additional cancellation test.

### Growth and transitions

Write n = m−1, so n is 7 or 8. At k completed active gates the prefix
uses at most k(k−1)−e scalars. Here e is the sum of fees, each fee
being the maximum of the two operand-rank losses with their forced
rows and the loss from counting the remaining coefficient slots.
Write ρ(a) for the number of pivots strictly above a in the relevant
space. For a candidate independent output of degree r = n²+n+t with
t ≥ 1, [SmallWindow](../Transfer/SmallWindow.lean) proves that each
pivot x after k ≤ n gates satisfies

    x² 2^(n+1+e) ≤ (n²+n+1)² 2^(2k).

The extra 1 in the exponent matters. At the n-gate prefix, the last
product test gives e+t+ρ(a)+ρ(r−a) ≤ n+2 for a leading operand degree
a ≤ r. If X > Y are the largest pivots at most r, with X ≤ 2Y,
the two ranks sum to at least 2ρ(r), with an additional unit if
r < 2X and another if r < X+Y. Every pivot x satisfies x ≤ 2^ρ(r) X.
Considering r ≥ 2X, X+Y ≤ r < 2X and r < X+Y in turn yields
x² 2^(e+t) ≤ r² 2^n. In the middle case use 2X² ≤ r².
Now r² ≤ (n²+n+1)² 2^(t−1), and Xu and Wang's one-step square
inequality propagates the displayed bound backwards.

Conversely, for k ≥ 3 some pivot x satisfies 2^(2k+2) ≤ x² 2^e.
Combining this with the next stage of the displayed bound and
(n²+n+1)² < 2^(n+5) gives fee ≤ 3 for the next prefix gate. At k = n
the lower inequality and the terminal estimate give 2^(n+2+t) ≤ r².
Thus t is 1 or 2, using (n²+n+3)² < 2^(n+5) and the same square growth
estimate. Also 2^(2n+2) ≤ r² 2^(2ρ(r)+e) gives
2n+2 < n+5+2ρ(r)+e. The readout inequality
e+t+ρ(r)+ρ(a)+ρ(b) ≤ n+2 for ordered operands r ≥ a ≥ b
then gives ρ(b) ≤ 3.

It is therefore enough to keep four decreasing pivots x > y > u > v.
The next pair before the last gate must be xx, xy, xu, xv, yy or yu.
Forced rows and the repeated-product bound imply every new pivot is
above y. The search keeps all allowed drops. The six possible leading
quadruples after three gates and their lower bounds on e are
(8,4,2,1;2), (6,4,2,1;3), (5,4,2,1;4), (6,3,2,1;4),
(5,3,2,1;5) and (4,3,2,1;5). The reduction of all twelve searches,
two budgets per seed, uses `decide +kernel` in
[SmallSweep](../Transfer/SmallSweep.lean).

### The penultimate gap

Suppose x = 2y and the penultimate pair has bidegree (y,y).
The existing maximum was attained by an actual monic product AB
of that bidegree. For the new monic factors f,g, put

    L = (f−A)+(g−B),       R = (f−A)(g−A).
    fg−AB = A L + R.

Both differences forming L have degree at most u. Also deg R ≤ 2u.
Subtracting an old vector w to make the new pivot z gives
fg−w = A L + R + (AB−w). The last summand has degree below x,
since fg−AB and fg−w both do, so its degree is at most y.
If z > 2u and z > y+v, then deg L > v. As an old vector of degree at
most u it must have degree u. Consequently z = y+u in this case.
In particular, at (x,y,u,v) = (32,16,12,8) the apparent pivot 25
cannot occur. [SmallGap](../Transfer/SmallGap.lean) proves this under
arbitrary cancellations without treating pivot degrees as monomials.

### Exact final tests

With current four pivots q, replace each ρ by min(4,ρ), recoverable
from q alone. For both possible excesses t and all ordered final degree
pairs r ≥ a ≥ b among the four, the search requires

    e+t+ρ(a)+ρ(r−a) ≤ n+2,       e+t+ρ(b)+ρ(r−b) ≤ n+2,
    e+t+ρ(r)+ρ(a)+ρ(b)+δ ≤ n+2.

If a+b > r then a+b must be one of q. If a+b < r then r must be one
of q. When the penultimate move created the current maximum x > r,
the last degree sum must equal x. The additional δ is nonzero only
when the penultimate move made maximum x with the very same ordered
pair (a,b) and x = a+b. It is 1 if x = r and 3 if x > r, ρ(r) = 1 and
a = b. In all other cases δ = 0.

[SmallPair](../Transfer/SmallPair.lean) pulls both final factors back to
the older space when applying these joint tests. It uses Xu and Wang's
mixed-product count when the two top terms add to a nonzero coefficient
and their square-product count when they cancel. In the first case
the joint charge excluding the old readout is at most 2L(a)+2L(b),
where L counts positive pivots strictly below the argument before
the pair. In the second it is at most 4L(a)−2. The resulting losses
beyond the operand ranks are at least 2 and 4 respectively. The
weaker terminal test above uses 1 in the first case and ρ(r)+3 = 4
in the second. The Python script uses neither this decomposition nor
the four-pivot truncation.
