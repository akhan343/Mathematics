# Spectral splitting of a normalized SP-03 pole

The [trace test](SYM_TRACE.md) needs a necessary condition on leading
matrices of actual escaping solutions. Lean proves this condition in
[SymSpectrumResult](lean/SP03/SymSpectrumResult.lean) for every integral
datum in dimension eight at any prime of odd residue characteristic.
For a normalized pole with leading matrix $Y$ and reduced datum $D$, set
$B=YD^\top$ and $C=JYJD^\top$. The conclusion is
$$
 \operatorname{tr} B=0\quad\text{and}\quad
 \left[
 (\operatorname{tr} B^2=\operatorname{tr} B^4=0)
 \quad\text{or}\quad
 (\operatorname{tr}(CB)=\operatorname{tr}(CB^3)=0)
 \right].
$$
In particular,
`marked_law : Law marked` covers the datum at $p=1009$ without any
additional hypotheses. The proof uses an exact polynomial projector over
the valuation ring, rank inequalities and a trace calculation on each
selected block.

## Scope of the Lean checks

The following results are in the namespace
`SP03.SymmetricCut.Place.TracePole.Spectrum`, except for the three
auxiliary trace modules and `SymAdaptResult` in `SP03.SymmetricCut.Place.Adapt`.
The table distinguishes implications that start from the defining
equations of a pole from those that require additional data.

| Module | Verified statement |
|---|---|
| [SymSpectrumJoint](lean/SP03/SymSpectrumJoint.lean) | Every normalized pole satisfies both balance equations. The spectral operators are symmetric, anticommute with $J$ and intertwine the pole. |
| [SymSpectrumPole](lean/SP03/SymSpectrumPole.lean) | For every matching orthogonal pair of projectors, the projected matrix satisfies the integral pole identities, including the exact commutator errors. |
| [SymSpectrumFactor](lean/SP03/SymSpectrumFactor.lean) | A monic polynomial over the valuation ring admits a selector for its unit roots, with an inverse on the selected summand. |
| [SymSpectrumProject](lean/SP03/SymSpectrumProject.lean) | Every normalized pole has matching integral projectors with the required invertible and nilpotent parts after reduction. |
| [SymSpectrumRank](lean/SP03/SymSpectrumRank.lean) | On these summands the projected leading rank is exactly half the projector rank. It also proves the rank and Gram estimates used below. |
| [SymSpectrumResidual](lean/SP03/SymSpectrumResidual.lean) | For leading rank at most three, the linear trace equation on the selected summand implies the full matrix is in the nilpotent case or the residual contractions below hold. |
| [SymSpectrumLaw](lean/SP03/SymSpectrumLaw.lean) | The first and mixed odd traces on half-rank summands imply the moment law at all leading ranks when $m\le4$. |
| [SymSpectrumLinear](lean/SP03/SymSpectrumLinear.lean) | The first trace vanishes under explicit anticommutation and square identities on a kernel and its quotient. |
| [SymSpectrumDivide](lean/SP03/SymSpectrumDivide.lean) | The integral trace difference descends to the residue field with both commutator error terms retained. Rectangular cyclic identities relate the compressed and ambient moments. |
| [SymSpectrumUnproject](lean/SP03/SymSpectrumUnproject.lean) | Both traces are unchanged by replacing the datum by its compression on a matching projected summand. |
| [SymAdaptResult](lean/SP03/SymAdaptResult.lean) | The half-rank trace statement follows from the pole identities for any matching pair of projectors in odd residue characteristic. |
| [SymSpectrumResult](lean/SP03/SymSpectrumResult.lean) | Every normalized pole in dimension eight satisfies the moment law in odd residue characteristic. The specialization to the marked datum has no outstanding assumptions. |

In particular the existence, matching and ranks of the projectors are
proved without any spectral assumptions on the input matrices.
The theorem `of_half` takes the half-rank trace statement
`HalfLaw 4 p` as an explicit argument. The final theorem `law` supplies
it using `Adapt.moments`. This proves the required
[moment law](lean/SP03/SymTracePlaceLeading.lean) directly, bypassing
the stronger `Adapted` hypothesis in the earlier
[conditional theorem](lean/SP03/SymTraceResult.lean). No claim about
arbitrary solutions of the leading equations is required. The [power certificates](SYM_POWER.md)
exclude both resulting types of projective points. The separate
[affine argument](SYM_AFFINE.md) concerns the rank at the marked prime.

## Integral construction

Work over the valuation ring $\mathcal O$ of $\mathbb C_p$ with maximal
ideal $\mathfrak m$. Write a normalized pole as $Z=tX$, where $X$ is
critical for the integral datum $U$, $0\ne t\in\mathfrak m$, and $Z$
is integral with an entry equal to one. Put $D=\bar U$ and $Y=\bar Z$.
For the standard alternating matrix $J$, set
$$
 N=ZU^\top+JUZ^\top J,\qquad M=Z^\top U+JU^\top ZJ.
$$
The two critical equations and their transposes give
$$
 Z^\top JZ=ZJZ^\top=t^2J,\qquad
 F+JFJ=tN,\qquad G+JGJ=tM,
 \quad F=ZZ^\top,\quad G=Z^\top Z.
$$
These imply $N^\top=N$, $M^\top=M$, $NJ=-JN$, $MJ=-JM$ and
$NZ=ZM$. In particular the squared operators commute with $J$.

For a monic $g\in\mathcal O[x]$, factor $g=su$ into monic parts whose
roots reduce to zero and to nonzero elements respectively. Every
nonconstant monic polynomial has a root in $\mathbb C_p$ by algebraic
closedness. Such a root lies in $\mathcal O$ by integrality and integral
closedness in the fraction field. Division by the monic linear factor
and induction give the factorization. Roots in opposite classes differ
by a unit, so the linear factors are relatively prime across classes.
Consequently $\bar s=x^n$, $(s,u)=1$ and $(x,u)=1$, including the
cases when either factor equals one. Choose Bézout identities
$$
 vs+wu=1,\qquad ax+bu=1.
$$
For $f=vs$ this gives
$$
 f^2=f,\qquad axf=f,\qquad s(1-f)=0\pmod{g}.
$$

Use $g=\chi_{N^2}\chi_{M^2}$ and take
$P=f(N^2)$ and $Q=f(M^2)$. Cayley–Hamilton makes both projectors
exactly idempotent over $\mathcal O$. They are self-adjoint, commute
with $J$ and satisfy $PZ=ZQ$ by polynomial evaluation. Moreover
$$
 \bar P\bar N=\bar N\bar P,\qquad
 \bar a(\bar N^2)\bar N\cdot\bar N\bar P=\bar P,\qquad
 \bar N^{2n}(I-\bar P)=0
$$
and likewise for $Q,M$. These statements include all generalized zero
eigenspaces and require no semisimplicity.

The same algebra proves the hypotheses for the half-rank block
argument on $PZ$. For example,
$(PZ)(PZ)^\top=P F$, and
$N'=P N P$ is the spectral operator of $PZ$ with datum $PUQ$.
Then $[J,PF]=t J N'$. The cubic identity for $PZ$ follows by left
projection from the [normalized cubic](lean/SP03/SymTraceSpectral.lean),
using $\bar N Y=YD^\top Y$ and $\bar P\bar N=\bar N\bar P$.

## Rank and residual contractions

Write $W=\bar P Y=Y\bar Q$ and $R=(I-\bar P)Y$. By isotropy
$W^\top J W=0$. Its image lies in the nondegenerate alternating space
given by $\bar P$, and thus $2\operatorname{rank} W\le
\operatorname{rank}\bar P$. Lean proves the inequality using
[the Tau Ceti rank inequality](https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/TauCeti/LinearAlgebra/Matrix/Rank.lean)
on $I-\bar P,W,W^\top J$. For the reverse bound,
$\bar P\bar N\bar P$ is invertible on the image of $\bar P$ and equals
the sum
$$
 W(\bar P D\bar Q)^\top+J(\bar P D\bar Q)W^\top J.
$$
Each term has rank at most $\operatorname{rank} W$. Transposition
proves the same equality for $\bar Q$. The ranks of $W$ and $R$
sum to at most the rank of $Y$, by disjointness and matching on the
right. At rank four one can instead take $P=Q=I$.

Suppose $\operatorname{rank} Y\le3$ and $\operatorname{tr}(WD^\top)=0$.
The action identities give
$$
 \bar N W=WD^\top W,\qquad \bar N R=RD^\top R.
$$
The nilpotent complement implies $RD^\top$ is nilpotent, since
$(RD^\top)^{j+1}=\bar N^jRD^\top$. If $W$ has rank at most one then
$WD^\top W=\operatorname{tr}(WD^\top)W=0$. Invertibility on the chosen
summand forces $W=0$, and $YD^\top$ is nilpotent. This avoids counting
nonzero eigenvalues of $YD^\top$.

Otherwise $\operatorname{rank} R\le1$, and the same rank-one formula
gives $\bar N R=0$. Unless $R=0$ already, $\operatorname{rank}W=2$.
Projection and transposition now give
$$
 WD^\top R=RD^\top W=RD^\top R=0.
$$
Both Gram matrices of $R$ commute with $J$. Multiplication by $J$
turns them into skew matrices of rank at most one, which vanish in
odd characteristic. Thus $Y^\top R=YR^\top=0$ by orthogonality.
Expanding $\bar M JR^\top=0$ and transposing gives $RJD^\top Y=0$.

At least one Gram matrix of $W$ vanishes. If $W^\top W$ has rank
at most one, use the same skew argument. Otherwise its image equals
that of $W^\top$, and $WW^\top W=0$ from the projected cubic gives
$WW^\top=0$. Applying the complementary projector to
$\bar N JW=-J\bar N W$ in the first case, or its transpose-side
analogue in the second, gives
$$
 RD^\top JW=0\quad\text{or}\quad WJD^\top R=0.
$$
These are exactly the hypotheses of
[the residual deletion lemma](lean/SP03/SymTraceResidual.lean).
The linear and two required mixed traces of $Y$ therefore agree with
those of $W$.

## Trace calculations in a half-rank block

Consider a matching pair of projectors with
$\operatorname{rank}\bar P=\operatorname{rank}\bar Q=2\operatorname{rank}W$.
The identities $\bar P W=W=W\bar Q$ and commutation with $J$ allow us to
replace $D$ by $D'=\bar P D\bar Q$ inside either trace. For instance,
put $B_W=WD^\top$ and $C_W=JWJD^\top$. Compression replaces these by
$B_W\bar P$ and $C_W\bar P$. In the trace of their product with any
number of $B_W$ factors, each $\bar P$ is absorbed by the next factor
cyclically.

The [block argument](lean/SP03/SymAdaptBlock.lean) chooses a factorization
$W=L R^\top$ with $\operatorname{rank}W$ columns in each factor.
Put $T=R^\top(D')^\top L$, $V_1=R^\top J(D')^\top L$ and
$V_2=R^\top(D')^\top JL$. Cyclicity of the trace for rectangular
products gives
$$
 \operatorname{tr} B_W=\operatorname{tr}T,\qquad
 \operatorname{tr}(C_W B_W^{2n+1})=
 \operatorname{tr}(V_1 T^{2n} V_2).
$$
The [two compressed commutator equations](lean/SP03/SymAdaptJoin.lean)
and the projected cubic prove the vanishing of both right sides.
The division by $t$ in the [trace difference](lean/SP03/SymTraceMiddle.lean)
takes place over $\mathcal O$ before reduction, retaining both commutator
error terms. The [half-rank proof](SYM_ADAPT.md) gives the integral
factorization and the cancellation of these terms in detail.

The auxiliary theorem `Adapt.trace_linear` uses the subspace
$\ker A$ in the compressed block argument. Suppose $T,U,V$ preserve
that subspace. Assume $U^2=-I$ and $TU=-UT$ on it, and $V^2=-I$ and
$TV=-VT$ on the quotient. Choose $S$ with $ASA=A$ and put $E=SA$.
For each preserving operator $B$ one has $EBE=EB$. Therefore
$B\mapsto\operatorname{tr}(EB)$ is cyclic on this algebra, as is
$B\mapsto\operatorname{tr}((I-E)B)$. For each of these traces $f$, the corresponding
operator $C=V$ or $C=U$ gives
$$
 0=f((TC+CT)C)=2f(C^2 T)=-2f(T).
$$
Adding the two vanishing traces proves
$\operatorname{tr}T=0$. This computation does not require an
invariant complement.

## Reproduction

From the workspace root, using the pinned Lean toolchain and dependencies,
run

    lake build +SP03.SymSpectrumResult

The printed dependencies of `law` and `marked_law` consist of
propositional extensionality, classical choice and quotient soundness.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed the spectral reduction, the Lean
proofs and this note.
