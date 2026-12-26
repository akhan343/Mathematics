# The symmetric rank test in 32 coordinates

For the symmetric family with eight independent diagonal entries and two
independent symmetric marks, write $A$ for the affine critical algebra.
Let $\sigma$ change signs at the isolated pair, let $\tau$ transpose and
let $\mu$ change the signs of the off-diagonal blocks. Put

$$
 P=(1-\mu)(1-\tau)(1-\sigma), \qquad
 j=\dim_{\mathbb C} A^{---}.
$$

The three signs commute. On the joint negative space $P$ acts by eight.
For independent complex data, [the degree reduction](lean/SP03/SymmetricCutCeiling.lean)
gives $j\ge3652$ and $D_4=31392$ if and only if $j\le3652$.
The tests below give sufficient conditions for this upper bound. They
separate the affine computation at a prime from its transfer to independent
complex data.

## Independent complex data

The 32 infinitesimal orbit equations are linear relations in the actual
critical ideal. A chart chooses a quotient by their linear span and a
linear section. Denote substitution into the resulting 32 coordinates
by $s$, and expansion by $e$. The identity $se=1$ holds on polynomials,
whereas $es=1$ holds after passing to the affine quotient.

Each involution preserves the span of the orbit equations. Thus the
induced operator $P_{32}$ on the smaller polynomial ring satisfies

$$
 P_{32}s=sP,\qquad P_{32}=sPe,\qquad P_{32}^2=8P_{32}.
$$

[SymCompressAction](lean/SP03/SymCompressAction.lean) proves these
identities for every chart, without requiring the section to respect the
symmetries. Write $W_d$ for the 32-variable polynomials of total degree
at most $d$, $V_d=P_{32}W_d$, and $F_d$ for the image of $V_d$ in $A$.
The theorem **sector_image** in [SymCompressRows](lean/SP03/SymCompressRows.lean)
identifies $F_d$ with the original joint negative filtered piece in the
64-variable presentation. The rows $R_h$ are the projections of all
multiples, with multiplier degree at most $h$, of the two orientations
of the compressed critical equations. Then $R_h\subseteq V_{h+2}$ and
all its rows vanish in $A$.

For a finite-dimensional subspace $R$ of valid relations define

$$
 g_d(R)=\dim(V_d+R)-\dim R .
$$

The following results are proved in [SymCompressRank](lean/SP03/SymCompressRank.lean).

* **filtered_bound** gives $\dim F_{h+2}\le\dim V_{h+2}-\dim R_h$.
  Equivalently one can pad the terms to homogeneous degree $h+2$ with a
  homogenizing variable. Each multiplier contributes its entire product.
* **gain_upper** gives $j\le g_d(R)$ if $g_{d+2}(R)=g_d(R)$. Both ranks
  use the same $R$. Equality gives a common span of representatives, so
  $F_{d+2}\subseteq F_d$ and the [two-degree criterion](lean/SP03/SymmetricCutBorder.lean)
  applies.
* **cutoff32** proves the equivalence
  $D_4=31392\ \Longleftrightarrow\ \exists h,\ g_{32}(R_h)\le3652$.
  No upper limit on $h$ is supplied. **recycled_test** also allows repeated
  multiplication of low-degree consequences within a fixed degree window.

The [augmented minor test](lean/SP03/SymCompressMinor.lean) can replace
the comparison of rank increments. Append at most 3652 representatives
from $V_d$ to valid rows in $V_{d+2}$. If they span $V_{d+2}$, then
$\dim F_d\le3652$ and $F_{d+2}=F_d$. **sector_minor** uses a nonzero
specialized determinant and a bound on the dimension of the polynomial
sector. **full_minor** allows the other sign spaces to be included by
using the rows $8p-P_{32}p$ in the full monomial basis. The row identities
must hold after embedding the coefficient ring into the independent
complex family. [SymCompressTransfer](lean/SP03/SymCompressTransfer.lean)
also proves a spanning criterion when a lift of each residue monomial
is available in the desired characteristic-zero span in the same degree.
These statements transfer nonzero minors. A cancellation that occurs
only at the sample requires a separate justification.

## The marked affine computation

Take $k=\mathbb F_{1009}$ with diagonal
$(1,5,12,70,23,68,83,37)$ and symmetric marks $(7,11)$, as in
[SymRankMarked](lean/SP03/SymRankMarked.lean). In the remainder of this
section all spans and dimensions are over $k$. The algebra may have
nilpotents. [SymCompressField](lean/SP03/SymCompressField.lean) proves
stability of its critical ideal under the three signs when two is a unit.
Theorems **finite_test** and **rank_test** in
[SymCompressResidue](lean/SP03/SymCompressResidue.lean) and
[SymCompressResidueRank](lean/SP03/SymCompressResidueRank.lean) give a
general test by multiplication closure of a list for the entire algebra,
followed by the bound on its projected image.

The marked test uses less data. Its chart is the explicit
**Marked.chart** of [SymCompressSection](lean/SP03/SymCompressSection.lean).
The first 32 rows of the checked matrix are the orbit vectors, as proved
in [SymCompressFrame](lean/SP03/SymCompressFrame.lean). The other 32
are eight diagonals and the sums and differences

$$
 X_{i,j+4q}\pm X_{j+4q,i}, \qquad 0\le i<j<4,\quad q\in\{0,1\}.
$$

**section_ok** verifies these selectors in the affine quotient.
The eleven invariant variables $g$ consist of the eight diagonals and
the symmetric sums on pairs $01,03,13$. The remaining 21 variables are
the moving coordinates. **reconstruct_diff** proves that the moving
matrix $Y$ computed using the checked inverse differs from $X$ by
entries in the span of $g$. Put $L_d$ for the image of $W_d$ in the
affine algebra and $\operatorname{step}_g(U)=U+\sum_i g_i U$.
The theorem **Marked.tail** in [SymCompressTail](lean/SP03/SymCompressTail.lean)
proves that all entries of both $Q(Y)$ and $Q(Y^\top)$ lie in
$\operatorname{step}_g(L_1)$, where

$$
 Q(Y)=Y^\top JY-Y^\top YJ-(Y^\top YJ)^\top .
$$

The link to the [cubic determinants](SYM_HIDDEN.md) is
**quadratic_generation** in [SymCompressHidden](lean/SP03/SymCompressHidden.lean).
Its polynomial input is membership of each grade of each tabulated
moving quadratic row in $\operatorname{step}_g(L_1)$. With those row
identities, the four verified cubic minors reduce every moving triple
with odd $\sigma$-parity into $\operatorname{step}_g(L_2)$.
[SymCompressCubic](lean/SP03/SymCompressCubic.lean) proves the resulting
induction. An even word is annihilated by $P$. In an odd word of length
at least three, either the first triple is odd, or an odd letter of the
tail together with two letters of the first triple of equal parity gives
an odd triple. After substitution, invariant factors commute with $P$,
so the remaining word degree strictly decreases. Hence

$$
 \operatorname{range}P\ \subseteq\ k[g]F_2
       \ \subseteq\ k[g]F_5 .
$$

[SymCompressMarked](lean/SP03/SymCompressMarked.lean) verifies the signs
of the selected coordinates. [SymCompressOrbit](lean/SP03/SymCompressOrbit.lean)
realizes $P$ on the special quotient. [SymCompressPencil](lean/SP03/SymCompressPencil.lean)
and [SymCompressSector](lean/SP03/SymCompressSector.lean) prove that a
recurrence $\operatorname{step}_g(U)\subseteq\operatorname{step}_t(U)$
implies $k[g]U\subseteq k[t]U$ for any retained family $t$, by
commutativity of multiplication. They also treat coupled sign spaces.

For $U=F_5$, the conditional [closure theorem](lean/SP03/SymRankClosure.lean)
uses two $220\times220$ determinants and the associated affine row
identities to bound $\dim k[g]U$ by $\dim U+220+9$.
[SymHiddenComplete](lean/SP03/SymHiddenComplete.lean) proves generation
for this exact chart. The [quintic calculation](SYM_AFFINE_HIGH.md)
bounds the first term by $3423$, and the [sextic
calculation](SYM_AFFINE_NEXT.md) identifies the entries of the
two matrices with products in the quotient.

## Transfer and verification

[SymCompressFinal](lean/SP03/SymCompressFinal.lean) combines finite-field
rank criteria with [the one-prime theorem](lean/SP03/SymPlaceBoundary.lean).
This route requires **FamilyCuts** at the same datum. Its hypotheses are
homogenized identities valid on the independent symmetric family, plus
a radical containment excluding nonzero initial directions over the
sample. A rank bound in the affine special algebra alone leaves this
condition open.

The [trace argument](SYM_TRACE.md) gives a separate way to transfer
the same affine bound. The [direct argument](SYM_ADAPT.md) and
[spectral splitting](SYM_SPECTRUM.md) prove the moment law for normalized
poles in Lean. [Direct exclusion by powers](SYM_POWER.md) supplies the
two projective tests. The resulting [transfer](lean/SP03/SymInputResult.lean)
uses only the [rank bound at the marked sample](SYM_RANK.md).

The Lean sources use the workspace toolchain, Lean 4.37.0-rc1. From the
repository root run

    lake build +SP03.SymCompressTail +SP03.SymCompressTransfer

These targets import all the modules named SymCompress. The displayed
axiom checks use only propositional extensionality, classical choice
and quotient soundness.
