# Independent audit of the six-row contact bounds

A separate GPT-6 agent working through OpenAI Codex checked
[signcontact.tex](signcontact.tex) and
[the original program](experiments/signcontact.py) on 2026-12-26.
This is an AI review. It includes a second exact computation and a
mathematical review of the arguments outside the computation.
The two bounds here have no Lean verification in this audit.

**Finding.** I found no gap in the upper bound of fourteen contacts for
a real rank-three projection on six indices with
$0<w_i<1$ and $H_{ii}>0$, where $H=P-\operatorname{diag}(w)$.
I also checked the bound of thirteen under independence of the six
row outer products and $\sum_i w_i<1$. Contacts here are triples with
a singular positive semidefinite principal block of $H$.
These conclusions leave families of at most thirteen to be analyzed.
They give no proof of GTZ for rank three.

## Exact reproduction

I ran both commands in the project directory using Python 3.15.2.

```sh
python3 -IB experiments/signcontact.py
python3 -IB experiments/signs_check.py
```

The [second program](experiments/signs_check.py) uses integer arithmetic
and the Python standard library. It reads no certificates and imports
no code from the first program.

| Selected triples | Labeled families | Permutation orbits | Distinct-line parity survivors | Marked repeated-line cases | Repeated-line parity survivors |
|---|---:|---:|---:|---:|---:|
| 15 | 15,504 | 43 | 0 | 1,260 | 0 |
| 14 | 38,760 | 94 | 450 | 8,820 | 0 |

The second program checks every labeled family before using permutations
to identify the surviving representatives. It verifies the two orbit
counts separately by Burnside's lemma. For a fixed permutation, a fixed
omission set is a union of cycles on triples. Thus its count is the
coefficient of degree five or six in $\prod_C (1+t^{|C|})$.

At each contact, the chosen indices and the remaining indices form the
two parts of the exchange graph. Adding equations along a cycle cancels
all local sign bits. Conversely, if every cycle sum vanishes, assign the
bits along a spanning forest and the remaining edge equations follow.
The checker enumerates the 15 nonempty even subgraphs of each of the 20
possible $K_{3,3}$ graphs. It activates a constraint only if every
required triple occurs. The reordering bit counts intervening selected
indices directly.

For a repeated line the checker enumerates all 90 choices of the
support pair and its two extension labels. It checks that the four
forced omissions have intersection of size at most two between
different choices. Any two compatible repeated lines have disjoint
sets of incident contacts. The checker exhausts all nonempty
collections satisfying this restriction, sharing one spanning forest
per line and dropping exchanges within the line. Marking one of the
repeated lines counts each collection once per line. Division by 90
gives 14 and 98 cases respectively, in agreement with the first
program. For size 15 both choices of which duplicate to drop also
give inconsistent distinct-line systems.

For each representative below I exhausted the $2^{14}$ determinant
assignments before quotienting by row flips. I enumerated all 64 local
sign words per contact for each retained representative assignment.
I used the angular equation only when the three pair signs had a unique
joint value. I checked the consequences over the rationals by testing
row-space membership with fraction-free elimination.

| Omitted triples | Labeled copies | Outcomes up to switching |
|---|---:|---|
| 015 024 035 125 134 234 | 180 | I, or a coordinate of absolute value greater than one |
| 015 034 124 145 235 345 | 180 | II |
| 014 015 024 135 234 235 | 60 | III |
| 013 023 045 124 125 345 | 30 | inconsistent equation system |

The four orbits are pairwise disjoint and exhaust the 450 survivors.

## Checks on the geometry

- **Translation.** For the contact reduction in [contact.tex](contact.tex),
  $U=W^{1/2}A H_w^{-1/2}$ is an isometry. The comparison is between
  $B^\top B$ and $I$ in the original coordinates and between $BB^\top$
  and $I$ in the new coordinates, with $B=A_S H_w^{-1/2}$. The matrices
  are square and their spectra agree including multiplicities at zero.
  The interpolating form in the new coordinates has trace $\sum w_i<1$
  and is positive definite, which gives $H_{ii}>0$.
- **Exchanges.** The range and kernel of the projection are definite
  subspaces with opposite signs for $H$, giving inertia $(3,3)$.
  Distinct null lines on neighboring triples force a definite overlap
  pair. The vector $v$ used in the manuscript exists because the positive
  diagonal shift makes each contact restriction of $U$ invertible.
  The combination $bh-ak$ is nonzero, and its negative squared form
  forces $ab\, h^\top Hk>0$. The sign of $b$ is that of the replacement
  coefficient because $w_j<1$. This argument requires real signs.
- **Rank one.** A complete four-set has invertible block because a kernel
  vector with any nonzero entry would let the corresponding coordinate
  be eliminated while preserving every quadratic value. The same
  elimination justifies the forbidden triples for repeated lines.
  A complete block's inverse has zero diagonal and equal negative
  triangle products, giving negative edges after switching and equality
  on opposite edges. When three complete four-sets meet on a fixed
  triple, the positive null line in those switched coordinates fixes
  the signs there up to a global flip. The three switched columns on
  the common triple therefore agree. After eliminating a definite pair,
  the remaining form has signature $(1,3)$. The three-index block has
  zero diagonal and edges $t,t,s$ with $t\ne0$ and $s\le0$.
  For $s<0$ its determinant is negative and trace zero, giving two
  positive eigenvalues. For $s=0$ the positive eigenvalue and the
  zero eigenvalue give a nonnegative plane. Both cases contradict
  the signature.
- **Angles.** In a connected exchange component containing the three
  selected indices, every selected index has a nonzero null coordinate.
  A singular pair would force one of these coordinates to vanish.
  The three vectors in the switched planar Gram realization have a
  strictly positive dependence, so each successive angular gap is
  less than $\pi$ and the three gaps sum to $2\pi$. This yields the
  right side one in the normalized angular equation. A sign change
  negates the relevant angle coordinate.

## Checks on the projection constraints

Only the linear off-diagonal equations for fixed $G$ are averaged.
The averaged variables preserve positive weights, positive $x_i$ and
the mass bound. No conclusion that they still define a projection is
needed. In cases I and II the second checker substitutes the two angle
templates into the off-diagonal equations, verifies the permutation
symmetries, and checks the elimination identities by integer
interpolation. The identities are linear in eight unknowns and have
degree at most three in each of $p,q$. A basis and a four-by-four grid
therefore suffice.

In I, using the manuscript's variables, the $03$ and $02$ equations
give $2(a+b)=X$ and $pz-qw=-rX$ because $p+q>0$. Combining $01$ and
$23$ gives $(1+4pq)(X-z-w)=0$ after using $pq+r^2=3/4$.
Combining $04$, $25$ and $45$ gives $(2+4r^2)(c+d+X)=0$.
These yield $w_4+w_5=1$, impossible under the total mass bound.
In II the sum of four residuals is $(p+q)^2 w$, strictly positive.
The variable $w$ here denotes a common positive diagonal entry of $H$.

In III, independence passes to the complementary frame by expanding
the three-by-three determinant of off-diagonal products. Transposition
pairs each term with the inverse permutation of the same sign.
Restricting the identity for $R'=D^{1/2}(R+B)D^{1/2}$ to the two
eigenspaces of $R$ then determines both diagonal forms $D\pm 2E-F$
as zero. Thus $B=0$, $D=I$ and the signed permutation preserves the
projection itself. Let $J$ denote its induced orthogonal involution on
the three-space, with positive eigenspace of dimension $d$. Conjugation
by $J$ on symmetric matrices has negative eigenspace of dimension
$d(3-d)\le 2$. All three independent differences of paired row outer
products would lie in this eigenspace, a contradiction.
