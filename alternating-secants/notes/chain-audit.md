# Audit of the repeated-cut bounds and tree assembly

Reviewed 2026-12-29. This is an internal mathematical and computational
check by a Codex agent. It does not constitute external peer review or a
second implementation of the Lean kernel.

## Reproduction

Run these commands from the project root with Python 3. The scripts use
only the standard library.

```sh
python3 code/audit_chain_transfer.py
python3 code/audit_chain.py --coefficients-only
python3 code/audit_chain.py
python3 code/audit_chain_trees.py
python3 code/orbit/opening4_audit.py
```

The [transfer check](../logs/chain-transfer-audit.log), [polynomial and
strip replay](../logs/chain-audit.log), [tree counts](../logs/chain-trees-audit.log)
and [quartic sweep check](../logs/opening4-audit.log) record those outputs.
The tree count script uses the independent tree replay from
[code/audit_forest.py](../code/audit_forest.py). It does not rerun
determinant verification, which is available in the full forest audit.
The other three checking programs do not import discovery programs,
read precomputed ranks, or invoke a computer algebra system.

## Triple transfer and orientation

The triple perturbation in [chain.tex](../chain.tex) keeps the first
summand as a **projection**. The groups in the second summand lie in
the kernel of that projection. On a later cut with paired stars the
direction reverses. Equivalently one can work with limits consisting
entirely of pure columns. Ranks of the two projections alone would not
suffice. The Lean implementation supplies exactly the oriented inclusions
in `TR31.Orbit.first`, `TR31.Orbit.chain` and `TR31.Orbit.co_chain`.
The same change of basis on a parent group may act on both children.
Intersecting the nonempty rank-open sets in the product of the
independent group parameters justifies this shared choice.

In degree four the changed generator is the first one of the diagonal
plane. The coefficient of an ordered word in the variation of the last
three is its number of first-block letters minus its number of
second-block letters. At the two words in the paper these numbers are
$1$ and $-1$. All twelve ordinary cofactors give equal coefficients on
the two words, including the diagonal cofactor omitting slot one.
This checks the sign in `TR31.Transfer.Four.gain_new`. For degree five
the first factor is instead the single common vector. The detector
argument in the original four-dimensional blocks applies to the
remaining four factors.

An independent check expands all wedge products over the integers,
then performs fraction-free elimination. In the following table the
support has dimension $p+4$. The projection adds one extra coordinate
to that support, and the shifted span uses one more transverse
coordinate, so $q=6$.

| Degree | Rank on support | Projection | Kernel | Shifted span |
|---:|---:|---:|---:|---:|
| 4 | 50 | 62 | 13 | 75 |
| 5 | 62 | 77 | 16 | 93 |

The program checks both the rank and the inclusions of the indicated
cofactor and variation columns. The extension to arbitrary $q$ is
proved by the repeated-coordinate construction in `TR31.FourChain`
and `TR31.ChainGeometry`. Each additional coordinate contributes
$3p$ dimensions to the first group through the independent cofactors.
All such groups can be split again until codimension four. The
subspace containing the $3p+1$ cofactor and variation columns has a
spare coordinate in the ambient hyperplane whenever $q\ge6$.

## Repeated-cut equations

Write $a=p-1$, $q=N-p$, $c=a(q-1)$ and $\rho=M-sd$.
The first division has numerator
$spc/N-q\rho/N$ by the binomial ratio. Hence $B$ is between
$sp/N-3$ and $sp/N+2$, since $d<2c$ for both degrees when $q\ge6$.
The quotient and remainder give $A=s-B-3h$. Substituting directly
shows that the horizontal weight is $\binom{N-1}p$ and the vertical
weight is $\binom{N-1}{p-1}-\rho$. In the infinite ranges, nonnegativity
of the counts follows from the envelope bounds. In the finite ranges,
the independent replay checks it with signed integers.

In the dual vertical list the local orders of $A,B$ are reversed.
The smaller capacity is $m=\binom{N-2}{p-2}$. There are $Z$ groups
of size $a$ and $t$ lines in it, and $Za+t=m$ with $t\ge(a-1)^2$.
The other side has largest dimension $c+1$, since $c\ge3p$.
Its early groups have size $c+1$ and the other nonlinear groups have
size at most $3p+1$. Thus the two prefix margins are $c^2$ and
$3pc$. The available margin before restoring the $z$ lines is
$z+\rho\ge3pc$. This argument includes negative $\rho$ at the
upper endpoint. The opposite plan in `TR31.ChainPlan` is used in Lean
as `TR31.Large.CoPlan p q B A h`.

For the horizontal list put $u_b=3pb+2$. The maximum dimension for
the stop test is $u_b$. The margins before and after adding the stars
are $(u_b-1)^2$ and $b(u_b-1)$. At an ordinary step, all groups in
$G$ have size at most $ab+1$ since $b\ge5$. Thus the margin for $G$
is $(ab)^2$, and when the faces of size $p$ are added it is
$(p-1)ab=a^2b$. Both inequalities are checked in exactly this order
in `TR31.Large.Chain.step`. With $x=A-y$, $z=B-w-2t$, weight conservation
takes the form

$$
 W_b(A,B)=W_{b-1}(x,z+y)+t+G+px+z.
$$

Consequently, when the right side fills, the reserve at the next step
is $K+t$. This reserve only counts spare dimensions. One needs to
restore the $t$ actual lines at the current cut, while any additional
available dimensions can remain unused. More generally, the
`Chain.step` constructor permits positive slack on the right if both
capacities are observed. Each step restores the lines only in the
child in which they arise.

## Coefficient checks

The independent checker builds each expression from the displayed
inequalities in the paper by direct rational evaluation. For the six
envelope checks it substitutes $s=M/d\pm1$ with the sign appropriate
to the inequality, $B\le sp/N+2$, and $A\ge sq/N-4d$.
It multiplies by $p!Nd$. The first, second and last tests in
`TR31.Large.Envelope` cancel a further positive factor $N$.
For the two row bounds the substitutions are
$N\le2b$, $d\le2pb$, and $s\le(w_0 b/v)^{p-1}/g$. The multipliers
are $p!$ and $p!g v^{p-1}$ respectively, as in
`TR31.Large.RowEnvelope`.

For the separate stopping inequality use $b=vN/w_0$, where the margin
$(q-1-b)(T-p)-b(3pb+1)$ is smallest among the permitted smaller $b$.
Multiply by $w_0^2$. After shifting $N=N_0+X$, the resulting
polynomials are

$$
 197566644+97386X+12X^2,\qquad 647648+8928X+25X^2
$$

for $p=4,5$ respectively. In the complementary range,
$w_0b\ge vN$ implies $b\ge b_0$ and $N\le2b$.
Each cleared polynomial has degree at most $p+2$. The term
$NqM$ in the second check reaches that degree. The checker uses
finite differences at consecutive nonnegative integers, expands the
Newton basis to monomials and checks extra sample points. The log lists
coefficients in ascending order. All 18 lists are nonnegative, with
positive constant terms.

For the rounding step,
$b[p(A+3h)+B]\le W_b$ yields $R\ge2pb(T+N)$.
Since $\ell\le T+N$, this implies
$R-\ell\ge2p(b-1)\ell$ and hence $u\ge2p\ell$.
Then $y\ge2\ell$, $w<a$, $T-p\le t\le T+N$, and
$yL+wb+t(2b-1)=R$. For both rows in the table of constants,

$$
 (p-1)^2+2(T/N+1)\le(3p+1)^2,
$$

so $B\ge a^2b+2(T+N)$ and $z\ge a^2 b$. Also
$z+y\ge B$ and the new sum of ordinary counts is $A+z\le A+B$.
For the bound on $x$, subtract $yL+C\le H_b$ from the row identity.
Use $h u_{b-1}\le 3d(pb+1)$ and $K\le N(T+N)$ to obtain

$$
 p(A-y)L\ge p\left[\binom{p+b-1}p-bs-3d(pb+1)-N(T+N)\right]
 \ge (ab)^3\ge (ab)^2L .
$$

Since $L>0$, this implies $px\ge(ab)^2$. The three inequalities for
the right child now follow from $G+px+z=H_b$. This is the argument
formalized in `TR31.ChainStep` and `TR31.ChainNumbers`.

## Finite strip replay

The cut-selection heuristic is reconstructed from `TR31.Large.Quick.pick`.
Natural subtraction is truncated only inside that heuristic. The
replay verifies all bounds, signed deficits, capacities and weight
identities independently of the choice of candidates. Equal critical
counts are checked once. Lean's `Quick.both` checks both expressions
even when equal.

| Degree | Dimensions | Distinct endpoints | Steps | Longest chain | Least terminal b |
|---:|---:|---:|---:|---:|---:|
| 4 | 495–4095 | 7,202 | 3,837,830 | 641 | 216 |
| 5 | 82–255 | 347 | 8,491 | 34 | 42 |

In this replay the right weight at every step was equal to capacity.
The difference between the relaxed and exact tests therefore has no
effect on these data. The endpoints join the infinite ranges in
`TR31.ChainRange` with no omitted integer.

## Tree checks and assembly

The promotion check requires a nonexceptional ordinary result with
strictly smaller ambient dimension. The bound on the number of promoted
groups is evaluated at the **full** tangent dimension. The subsequent
stationarity margins use the **restricted** groups and their actual
dimensions, because the first part of the proof has already restricted
the independent translates. This is precisely the order in
`TR31.Node.promote_of_rank`. The lower bounds on ambient dimension exclude
the exceptional formats. Complementing a ball about $I$ gives the ball
about the complementary set, so the complementary containment check
preserves the same hypothesis.

The two-stage list test in `TR31.Layered.bound` checks all occupied
widths against $D$. Each last member of width larger than $m$ incurs
margin at most $(D-1)^2$, and the remaining groups of width at least
two incur at most $(m-1)(D-1)$. The inequalities allow $m>D$, in
which case the first stage is empty. Every one of the 10,112 pairs
in the 2,528 supplied plans has positive $D$ and $m$. The leaf rank
is the minimum of weight and capacity because the remaining groups
are lines. The parent compares the required rank with the sum of
the two independently attained ranks.

There are 42 small ordinary formats, 25 below ambient dimension
6,000. The other 17 formats give 31 distinct endpoints. In the selected
assembly the original degree-four JSON records are used through
$N=144$. Their uncompressed subrange contains 233 roots, 18,126 cuts,
15,931 promotions, 1,795 stationary leaves and 866 numerical leaves
using 65 distinct keys. The broader replay through 234 overlaps
`TR31.Bridge4` and does not represent additional distinct cases.
The replacement ranges 145–234 and 235–494 have 700 endpoints in
total, with 148,835 quartic cuts and 17,419 additional cubic cuts.
Their independent count replay is
[code/orbit/opening4_audit.py](../code/orbit/opening4_audit.py).
The subsequent degree-five interval ends at 81, adjoining its chain
bound. The high-degree partition consists of 24 small cases, 2,528
two-cut plans and 302 trees. The three counts sum to 2,854 distinct
endpoint tests.

The final compact records use 1,300 cuts, 306 promotions, 557 stationary
leaves and 499 numerical leaves using 325 separately named keys. The counts
changed during the optimization of the record for $(4,26,168)$ and the addition of six formats with ambient dimension between 6,000 and 9,999. This audit checks the mathematics and the stated
arithmetic data. The full theorem and dependency status should be read
from the final Lean build and axiom logs.
