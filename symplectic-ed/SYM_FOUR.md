# Trace conditions for a pole of maximal leading rank

The [direct proof](SYM_ADAPT.md) and [spectral splitting](SYM_SPECTRUM.md)
now prove the required [moment law](lean/SP03/SymSpectrumResult.lean)
in Lean. This note records the alternative adapted-block argument.

The following argument works in any even ambient dimension, including the
four-dimensional spectral summands in [the place argument](SYM_PLACE.md).
Its conclusion is a necessary condition for escape. Lean verifies the
trace argument from adapted block data. Constructing those data from a
pole and testing the condition at the marked datum are separate steps.

## Scope of formal verification

In the namespace `SP03.SymmetricCut.Place.TraceUnit`, the theorem
[Schur.traces](lean/SP03/SymTraceUnitLift.lean) gives the linear
trace and every odd-power trace in the statement below. For the
standard symplectic matrix, [Schur.moments](lean/SP03/SymTraceUnitLift.lean)
gives [TracePole.Moments](lean/SP03/SymTracePlaceLeading.lean) directly.
The assumptions are a homomorphism from an integral domain to a field
of characteristic different from two and a value of
[Schur](lean/SP03/SymTraceUnitLift.lean). This value supplies a
factorization of the leading matrix, the adapted triangular forms of
three compressed operators, the reduced block identities, and an
integral lift of the middle block with its two commutator errors.

The [first and last block arguments](lean/SP03/SymTraceUnit.lean),
[integral middle block argument](lean/SP03/SymTraceMiddle.lean) and
[assembly of the three traces](lean/SP03/SymTraceUnitAssembly.lean)
are checked in Lean. The construction of the frames, the two changes
of coordinates and the derivation of the block identities from the
pole equations are mathematical arguments below. In particular,
the Lean result does not assert that every normalized pole supplies
the required data.

For a lower-rank leading matrix the [decomposition test](lean/SP03/SymTraceUnitLaw.lean)
permits either vanishing of the ordinary traces of powers $1,2,4$ of
$YD^\top$, or a decomposition $Y=W+R$ with Schur data on $W$ and
the [residual identities](lean/SP03/SymTraceResidual.lean) on $W,R$.
The theorem `TraceUnit.law` derives the moment law if each normalized
pole supplies such a decomposition. The theorem `TraceUnit.oriented_law`
also allows the transposed pair. The [trace argument](SYM_TRACE.md)
explains the geometric construction and the external elimination.

From the repository root the command
`lake build +SP03.SymTraceUnitLaw` checks these modules. The printed
axiom dependencies consist of propositional extensionality, classical
choice and quotient soundness.

## Statement

Let $\mathcal O$ be a valuation ring with maximal ideal $\mathfrak m$,
residue field $k$ of characteristic different from two, and
$0\ne t\in\mathfrak m$. Use two free modules of rank $2n$ with perfect
symmetric pairings, and write $*$ for the adjoint. Each module has an
operator $J$ satisfying $J^*=-J$ and $J^2=-I$. The two occurrences of
$J$ in $JZJ$ act on the corresponding sides of the map $Z$.
A bar denotes reduction. Assume

$$
 Z^*JZ=t^2 J,\qquad ZJZ^*=t^2 J,\qquad Y=\bar Z,\qquad
 \operatorname{rank} Y=n.
$$

Set $F=ZZ^*$ and $G=Z^*Z$. Suppose $[J,F]$ and $[J,G]$ are divisible
by $t$ and $FZ/t$ is integral with reduction $YD^*Y$ for a residue map
$D$ in the same direction as $Y$. Also suppose

$$
 N=DY^*+JYD^*J,\qquad M=D^*Y+JY^*DJ
$$

are self-adjoint and anticommute with $J$. Then

$$
 \operatorname{tr}(YD^*)=0,\qquad
 \operatorname{tr}\big(JYJD^*(YD^*)^a\big)=0\quad
 \text{for every positive odd }a.
$$

The marked rank-four test uses $n=4$ and $a=1,3$.
There is no condition on the eigenvalues of $N$ or $M$.

The hypotheses hold for the normalized escaping critical matrices of
[the place argument](SYM_PLACE.md). They also pass to matching spectral
summands when the reduced rank there equals half the summand dimension.
Indeed, let $P,Q$ be self-adjoint integral projectors commuting with
$J$, with $PF=FP$, $QG=GQ$, $PZ=ZQ$ and reductions commuting with
$N,M$ respectively. Restrict $PZ$ to the two
images and replace $D$ by $\bar P D\bar Q$. The identities involving
$J$, the commutators and the reduced operators follow by compression.
For the cubic identity, self-adjointness gives
$NY=YD^*Y=YM$ by isotropy. The projected reduction is
$\bar P NY=\bar P N\bar P Y$. This is exactly the cubic expression on
the summands by isotropy again.

## Two changes of frame

Choose $n$ columns of $Z$ independent after reduction in any integral
basis, and call the resulting frame $L$. Let $P_L$ be an integral left
inverse. The square matrix with rows $P_L$ and $L^*J$ is invertible.
Indeed $\bar L$ spans a Lagrangian by isotropy, and the first block
restricts to an isomorphism on it. Thus $Z-LP_L Z$ is divisible by
$t^2$, since the first block kills it and the second sends it to
$O(t^2)$. Here $O(c)$ means entrywise divisibility by $c$. Put
$R^*=P_L Z$. Then

$$
 Z=LR^*+O(t^2),\qquad L^*JL=O(t^2),\qquad R^*JR=O(t^2).
$$

Both frames have full rank modulo $\mathfrak m$. Their coordinate
spaces use the standard symmetric pairing, so adjoints between those
spaces are transposes.

Write $A=L^*L$ and $B=R^*R$. The approximation
$FZ=LBA R^*+O(t^2)$ implies that $H=BA/t$ is integral with

$$
 T=\bar H=\bar R^*D^*\bar L.
$$

This follows by multiplying by integral one-sided inverses.
In particular $AB=tH^\top$. Dual changes of frame
$L\mapsto LS$, $R\mapsto RS^{-\top}$ preserve the factorization.
By congruence, split $B$ into an invertible block $B_1$ and a block
vanishing modulo $\mathfrak m$. Such a split comes from choosing a
complement of the radical after reduction, lifting a basis, and
subtracting projections using the inverse of the first block.
Now the first block row and column of $A$ are $O(t)$. Within the
remaining coordinates, apply the same construction to $A$, placing the
invertible block $A_2$ last. Number the three blocks $1,0,2$, in that
order, allowing empty blocks. We have

$$
 A=\begin{pmatrix}
 O(t)&O(t)&O(t)\\
 O(t)&A_0&0\\
 O(t)&0&A_2
 \end{pmatrix},\qquad
 B=\begin{pmatrix}
 B_1&0&0\\
 0&B_0&O(t)\\
 0&O(t)&O(t)
 \end{pmatrix},\qquad \bar A_0=\bar B_0=0.
$$

The last two entries of the last column of $B$ are $O(t)$ by the
last column of $BA=tH$ and invertibility of $A_2$. Block multiplication
shows that $T$ is upper block triangular. Its middle diagonal block
$T_0$ is the reduction of $H_0=B_0 A_0/t$.

Choose integral left inverses of the new frames and put
$U=P_L JL$ and $V=P_R JR$. Compressing the commutators of $F,G$
with $J$ gives

$$
 UB+BU^\top=O(t),\qquad VA+AV^\top=O(t).
$$

For instance $F=LBL^*+O(t^2)$ and
$P_L[J,F]P_L^*=UB+BU^\top+O(t^2)$.
The two middle blocks therefore satisfy

$$
 U_0B_0+B_0U_0^\top=O(t),\qquad
 V_0A_0+A_0V_0^\top=O(t).
$$

## The reduced flags and traces

In this paragraph all matrices except $H$ are reduced, and bars are
suppressed. On $\ker A$ one has $JL=LU$, because $L^*JJL=-A$ and
$\ker(L^*J)=\operatorname{im} L$. This kernel of $A$ is stable under
$U$ since $L^*JL=0$, and there $U^2=-I$. Also $U$ preserves
$\operatorname{im} B$ by the commutator equation. The corresponding
statements for $V$ hold on $\ker B$ and $\operatorname{im} A$.
Consequently $U$ and $W=V^\top$ are upper block triangular. In
particular $U_1,U_0,W_0,W_2$ square to $-I$.

Self-adjointness of $N,M$ and isotropy give $NL=LT$ and
$MR=RT^\top$. Applying anticommutation with $J$ to these identities
gives $TU=-UT$ on $\ker A$ and $T^\top V=-VT^\top$ on
$\ker B$. Thus $T_1,T_0$ anticommute with $U_1,U_0$, and $T_2$
anticommutes with $W_2$. Each has trace zero by conjugation.
This proves $\operatorname{tr}(YD^*)=\operatorname{tr}T=0$.

Put $X=R^*D^*JL$ and $C=R^*JD^*L$. On the first two block columns
$X=TU$. On the last two block rows $C=-WT$ by taking adjoints of
$JR=RV$ on $\ker B$. Both matrices are upper block triangular.
The equalities $R^*JMR=0$ and $L^*JNL=0$ give

$$
 CB+BC^\top=0,\qquad AX+X^\top A=0.
$$

We also have $TB=BT^\top$ and $AT=T^\top A$ directly from the
definition of $H$. For positive odd $a$ the desired trace is
$\operatorname{tr}(CT^{a-1}X)$ by cyclic permutation. Consider its
three block contributions.

* In block $1$ the contribution is $\operatorname{tr}(C_1 T_1^a U_1)$.
  For the pairing with matrix $B_1^{-1}$, $C_1$ and $U_1$ are
  skew-adjoint and $T_1$ is self-adjoint. Anticommutation and oddness
  make $T_1^a U_1$ self-adjoint. The trace of its product with $C_1$
  is zero by transposition.
* In block $2$ the contribution is $-\operatorname{tr}(W_2 T_2^a X_2)$.
  For the pairing $A_2$, $W_2$ and $X_2$ are skew-adjoint and $T_2$
  is self-adjoint. Now $W_2 T_2^a$ is self-adjoint, so the same trace
  argument applies.
* In block $0$ it remains to show
  $\operatorname{tr}(W_0 T_0^{a+1} U_0)=0$.

For this last step return to integral middle blocks, omitting the
subscript $0$. Put $W=V^\top$, $H=BA/t$. The trace
$\operatorname{tr}(A W H^a U B)$ equals
$t\operatorname{tr}(W H^a U H)$ by cyclic permutation. On the other
hand $AW=-W^\top A+O(t)$ and $UB=-BU^\top+O(t)$.
Both $A,B$ vanish modulo $\mathfrak m$, so using both replacements
changes the trace only by an element of $t\mathfrak m$. With
$AH=H^\top A$ and $AB=tH^\top$ the new trace is

$$
 \operatorname{tr}(W^\top A H^a B U^\top)
 = t\operatorname{tr}(W^\top (H^\top)^{a+1}U^\top)
 = t\operatorname{tr}(W U H^{a+1}).
$$

Divide by $t$ and reduce. Since $T$ anticommutes with $U$ on this
block and $a$ is odd, the two expressions are negatives of one another.
Characteristic different from two proves the remaining vanishing.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed the proof, wrote this note and
implemented the Lean trace calculation.
