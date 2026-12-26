# The maximal-rank moment identities

Lean verifies [Adapt.moments](lean/SP03/SymAdaptResult.lean) for every
residue characteristic different from two. It gives the linear and all
odd mixed trace identities on a matching summand of a normalized pole
whose leading rank is half the summand dimension. Combined with
[the spectral reduction](lean/SP03/SymSpectrumLaw.lean), this proves
[Spectrum.marked_law](lean/SP03/SymSpectrumResult.lean) without extra
hypotheses. The projective and affine matrix computations needed for
the [symmetric rank certificate](SYM_TRACE.md) are separate inputs.

This proof retains the two commutator errors throughout the calculation.
They cancel in the trace. It therefore uses a single frame even when both
ordinary Gram matrices are singular. The [three-block argument](SYM_FOUR.md)
is another proof of the maximal-rank trace identities.

## Hypotheses and conclusion

Write $\mathcal O$ for the valuation ring of $\mathbb C_p$, $k$ for
its residue field, and bars for reduction. Assume $2\ne0$ in $k$.
Let $Z=tX$ be a [normalized pole](lean/SP03/SymTracePlaceLeading.lean)
for the integral datum $D$, with $0\ne t$ in the maximal ideal.
Let $P,Q$ be integral symmetric projectors commuting with $J$ and
satisfying $PZ=ZQ$. Put $Z'=PZ$, $Y=\overline{Z'}$. Assume

$$
\operatorname{rank}\bar P=\operatorname{rank}\bar Q=
2\operatorname{rank}Y.
$$

Writing $D_0=\bar D$, the conclusion is

$$
\operatorname{tr}(YD_0^\top)=0,\qquad
\operatorname{tr}\big(JYJD_0^\top(YD_0^\top)^{2n+1}\big)=0
\quad(n\ge0).
$$

Inside the traces the datum can be replaced by
$\bar P D_0\bar Q$ by [cyclicity](lean/SP03/SymSpectrumUnproject.lean).
In the proof below we make this replacement and use $D'=PDQ$ and
$D_1=\overline{D'}$.

## A frame over the valuation ring

Set $r=\operatorname{rank}Y$. Choose an invertible minor of order $r$
over $k$, and invert the corresponding integral matrix using its unit
determinant. This gives [selectors](lean/SP03/SymAdaptFrame.lean) $H,E$
such that
$$
 HP=H,\qquad EQ=E,\qquad H Z' E^\top=I_r.
$$
Put $L=Z'E^\top$, $R=Z'^\top H^\top$. Then
$HL=ER=I_r$.

The [projector splitting](lean/SP03/SymAdaptRank.lean) over $k$ gives
$$
 \bar L\bar H+\bar S\bar L^\top J=\bar P,\qquad
 S=-JH^\top+L H J H^\top.
$$
Indeed the block column $(\bar L\ \bar S)$ has left inverse with rows
$\bar H,\bar L^\top J$ by isotropy. Its columns span the image of
$\bar P$ by the rank equality, and both block rows are supported on
$\bar P$. In particular the integral matrix
$I-P+LH+SL^\top J$ is invertible, since it reduces to $I$.
Multiplying it by $Z'-LR^\top$ leaves only the last term.
That term is divisible by $t^2$ by
$Z'^\top J Z'=t^2 QJ$. We obtain
$$
 Z'=LR^\top+O(t^2),\qquad Y=\bar L\bar R^\top .
$$
Here $O(t^2)$ means divisibility of every entry.

Write
$$
 A=L^\top L,\quad B=R^\top R,\quad U=HJL,\quad W=(EJR)^\top.
$$
The [normalized identities](lean/SP03/SymSpectrumPole.lean) and their
[compression to the frame](lean/SP03/SymAdaptGram.lean) give integral
matrices $H_0,E_1,F_1$ satisfying
$$
 BA=tH_0,\qquad UB+BU^\top=tE_1,\qquad
 AW+W^\top A=tF_1,\qquad
 \bar H_0=\bar R^\top D_1^\top\bar L.
$$
For the first identity multiply $Z'Z'^\top Z'$ by $H$ and
$E^\top$, replacing its middle factor by $RL^\top$ modulo $t^2$.
For the second compress the commutator $[J,Z'Z'^\top]$ by $H,H^\top$.
The last commutator is the transposed problem with selectors interchanged.

## The radical and quotient

In the remaining formulas all matrices except the explicitly integral
identities are reduced. Suppress bars and put
$$
 T=\bar H_0,\quad C=R^\top J D_1^\top L,\quad
 X_1=R^\top D_1^\top JL,\quad
 K_1=R^\top D_1^\top JH^\top,\quad K_2=L^\top D_1 J E^\top.
$$
By symmetry of the Gram matrices and the integral identities,
$$
 AB=0,\qquad AT=T^\top A,\quad TB=BT^\top,\qquad
 UB=-BU^\top,\quad AW=-W^\top A.
$$
For instance $A H_0=H_0^\top A$ follows over the integral domain by
multiplying by $t$ and cancelling it.

The [reduced spectral equations](lean/SP03/SymAdaptReduced.lean) in
[both orientations](lean/SP03/SymAdaptSide.lean) give
$$
 X_1=-UT-K_1^\top A,\qquad C=TW+BK_2,\qquad
 \bar E_1=-(K_1+K_1^\top),\qquad
 \bar F_1=-(K_2+K_2^\top).
$$
Indeed the symmetric operator
$N=YD_1^\top+JD_1Y^\top J$ anticommutes with $J$ and satisfies
$NL=LT$. Apply $H$ to $NJL=-JLT$ for the first formula, and use
$H J N H^\top$ for the third. The other two follow by transpose.

All three matrices $T,U,W$ preserve $\ker A$. The projector splitting
gives $JL=LU-SA$, so $U$ squares to $-I$ and anticommutes with
$T$ on $\ker A$. The opposite orientation and $AB=0$ show that
$W$ squares to $-I$ and anticommutes with $T$ on the quotient by
$\ker A$. Thus the linear trace vanishes on each piece, as checked
in [trace_linear](lean/SP03/SymSpectrumLinear.lean).

The same observation gives a useful [trace identity](lean/SP03/SymAdaptCyclic.lean)
for all $d,j\ge0$,
$$
 \operatorname{tr}(WT^dUT^j)=(-1)^d\operatorname{tr}(WUT^{d+j}).
$$
On the subspace move $T^d$ through $U$. On the quotient move it
through $W$ and cycle the trace. Lean uses an inner inverse $G$ with
$AGA=A$ to carry out this calculation. An invariant complement is
unnecessary.

## Cancellation of the two errors

For odd $a=2n+1$ set $P_a=T^aUB$ and $Q_a=AWT^a$. Both are symmetric.
Indeed $TUB=-UBT^\top$ by the radical action and $AB=0$.
Likewise $-T^\top AW=AWT$ by the quotient action.

The [integral trace difference](lean/SP03/SymTraceMiddle.lean) and
[its reduction](lean/SP03/SymSpectrumDivide.lean) give
$$
 \operatorname{tr}(WT^aUT)-\operatorname{tr}(WUT^{a+1})
 =\operatorname{tr}(\bar F_1 P_a)
 -\operatorname{tr}(W^\top A T^a \bar E_1).
$$
By the trace identity the left side is $-2\operatorname{tr}(WUT^{a+1})$.
The right side is $-2\operatorname{tr}(K_2 P_a)-2\operatorname{tr}(K_1 Q_a)$
by symmetry. Meanwhile substitution for $C,X_1$ gives
$$
 \operatorname{tr}(C T^{a-1} X_1)
 =-\operatorname{tr}(WUT^{a+1})+
 \operatorname{tr}(K_2 P_a)+\operatorname{tr}(K_1 Q_a).
$$
The term containing both $B$ and $A$ vanishes by cyclic permutation
and $AB=0$. The other three terms use the trace identity with $d=a-1$,
the radical action and the quotient action, respectively.
This proves the [cancellation](lean/SP03/SymAdaptOdd.lean) since
$2\ne0$. The [two orientations](lean/SP03/SymAdaptJoin.lean) and
[ambient factorization](lean/SP03/SymAdaptBlock.lean) give the desired
mixed trace for every $n$.

## Reproduction

From the workspace root with the pinned Lean toolchain run

    lake build +SP03.SymAdaptResult +SP03.SymSpectrumResult

The maximal-rank identity and the marked moment law use only propositional
extensionality, classical choice and quotient soundness.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed the proof, implemented the Lean
formalization and wrote this note.
