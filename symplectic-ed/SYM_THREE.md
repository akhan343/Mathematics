# The rank-three case with neither space invariant

This independent check complements the invariant-space case of
[the one-prime transfer](SYM_PLACE.md). It uses the same marked datum
$D$ at $p=1009$, the same leading equations and the same spectral
argument. The finite-field computations and the spectral argument are
external to Lean. [SymThreeTrace](lean/SP03/SymThreeTrace.lean) verifies
the last two-dimensional trace identity, with the splitting and
nonvanishing hypotheses made explicit.

## Geometry of the two projections

Let $Y$ be the reduction of a normalized pole, of rank three. Write
$E=\operatorname{im}Y$, $E'=\operatorname{im}Y^\top$ and suppose neither
space is invariant under $J$. Work over an algebraic closure of the
residue field. Put $G=Y^\top Y$ and $F=YY^\top$. Both are symmetric
and commute with $J$. Their restrictions to the $i,-i$ eigenspaces
have equal ranks, because the ordinary symmetric pairing identifies
those two eigenspaces as perfect duals. Here $i=469$.

If $G\ne0$, then $E'$ contains the invariant subspace
$\operatorname{im}G$ of dimension at least two. Since $E'$ is
symplectically isotropic, this subspace lies in the ordinary radical of
$E'$. Thus the ordinary pairing on $E'$ has rank at most one. Its
pullback through the surjection $Y^\top$ has the same rank, so
$\operatorname{rank}F\le1$. Hence $F=0$. We can therefore assume
$G=0$ by transposition, which preserves the symmetric datum.

Now $L=E+JE$ is totally null for the ordinary pairing, by $G=0$ and
symplectic isotropy. Its dimension is four, since it strictly contains
$E$ and is null in dimension eight. Its eigenspace dimensions are the
ranks of $(I+iJ)Y$ and $(I-iJ)Y$ in some order. Both are positive.
The mirror involution exchanges them while fixing $D$. We need only
consider $(1,3)$ and $(2,2)$. In the first case $E$ meets one eigenspace
trivially, by projecting onto the other. Consequently $F=0$ since its
image lies in $E$ and its two signed ranks are equal.

Define
$$
 N=YD^\top+JDY^\top J,\qquad M=D^\top Y+JY^\top DJ,
 \qquad A=YD^\top|_L.
$$
Symmetry of the reduced critical operators identifies these formulas
with the operators in [the transfer note](SYM_PLACE.md). Both
anticommute with $J$ and $NY=YM$. Since $Y^\top J L=0$, we have
$N|_L=A$. In particular $A$ is off-diagonal between the two eigenspaces,
with image in $E$. Put
$$
 \tau=\operatorname{tr}((YD^\top)^2)=\operatorname{tr}(A^2),\qquad
 \theta=\operatorname{tr}(JYJD^\top YD^\top).
$$
The trace equality holds since $YD^\top$ maps into $L$. The calculation
below proves $\tau\ne0$ in both cases and proves $F=0,\ \theta\ne0$ in
the second case. Thus $(1,3)$ is impossible, since one off-diagonal
block vanishes and $A^2=0$.

For $(2,2)$ the intersection of $E$ with either eigenspace is a line,
by projection onto the other. Both off-diagonal blocks of $A$ have rank
at most one. Since $\tau\ne0$, both have rank one, and $A$ on its image
$U$ is an invertible off-diagonal two by two matrix of square
$(\tau/2)I$. Thus $L=U\oplus\ker A$. Since $F=0$, the same reasoning
applies on $L'=E'+JE'$ to $M|_{L'}=Y^\top D|_{L'}$. Transposition and
cyclic permutation preserve $\tau$. We obtain the corresponding
invariant two-plane $U'$.

## The four-dimensional summand

The action of $N$ on the quotient by $L$ is dual to $A$ because $N$ is
symmetric and $L=L^\perp$. Its generalized nonzero spectral subspace
therefore has dimension four. The zero-primary part is killed by $N^2$,
since it is killed by $N$ on both subquotients. The same holds for $M$.
Choose the integral projectors $P,Q$ onto the nonzero part as in
[the spectral construction](SYM_PLACE.md), using the squares. With bars
denoting reduction, write
$$
 W=\bar P Y=Y\bar Q.
$$
The image of $W$ is $U$, since $U\subseteq E$ and $\bar P|_L$ projects
onto $U$ along $\ker A$. Its row space is $U'$ by the same argument.
Both Gram matrices of $W$ vanish by symmetry of the projectors. Moreover
$\bar P N Y=NW\ne0$ since $N$ is invertible on $U$. Thus the
four-dimensional Gram argument in the transfer note applies to $PZ=ZQ$,
where $Z$ is the normalized integral matrix. In signed frames $U_0,V_0$
for $U,U'$ ordered by eigenvalues $i,-i$, write
$$
 W=U_0 H V_0^\top,\qquad H=\begin{pmatrix}a&b\\c&d\end{pmatrix}.
$$
That argument forces $ad+bc=0$.

On the other hand $YD^\top JY=WD^\top JW$. Indeed the image of $Y-W$
lies in $\ker A$, which is $J$-stable, and $YD^\top JW$ maps into $U$.
By cyclic permutation $\theta=\operatorname{tr}(JWJD^\top WD^\top)$.
Put $B=V_0^\top D^\top U_0$. The matrix of $A|_U$ is $HB$ and
$JWJ=U_0 H^\#V_0^\top$ where $H^\#$ negates the off-diagonal entries of
$H$. For $s=\tau/2$ this gives
$$
 \det H\cdot\theta=\det H\cdot\operatorname{tr}(H^\# B H B)
 =s\operatorname{tr}(H^\#\operatorname{adj}H)=2s(ad+bc).
$$
This contradicts $\theta\ne0$. The Lean theorem
`Three.signed_nonzero` proves the implication from the splitting,
frame identities, invertibility, off-diagonal action and nonzero signed
trace. Its matrix argument $D$ stands for $D^\top$ in these formulas.

## Residue computation

[The checker](code/sym_three.py) uses the marked 32-variable chart of
[the low-rank calculation](code/sym_place_rank.py). Apply the invertible
change of rows given by top four rows plus or minus $i$ times bottom
four rows, and the same change of columns. The rows in each half
measure the corresponding projection rank. Start with the homogeneous
quadrics in both orientations and $G=0$. For $(1,3)$ impose $F=0$ and
all second minors of the first half. For $(2,2)$ impose all third
minors of each half. In both cases impose fourth minors of the entire
matrix. Only one or two rows respectively from the first half need
be chosen, as the other minors already vanish by the projection ranks.

The calculation separates the characters of the isolated-pair sign,
also using the mirror in the balanced case. These symmetries preserve
the relevant equations, so averaging in odd characteristic preserves
valid relations. [The C++ stage](code/sym_three.cpp) expands fourth
minors using the cubic reduction tables, then continues the homogeneous
multiplication algorithm of [the one-prime note](SYM_PLACE.md). The
spanning list sizes are

| Projection ranks | Degree 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $(1,3)$ | 243 | 552 | 481 | 464 | 464 | | |
| $(2,2)$ | 417 | 2354 | 5180 | 5589 | 5472 | 5472 | 5472 |

For the last degree $e$, the tables satisfy $x_j v_{e-1}=B_jv_e$ on
columns of word values at any projective point. [The final checks](code/sym_three_spectral.py)
verify $B_0=I$ on every character. Thus $x_0\ne0$, since otherwise
every degree-$e$ monomial would vanish. Normalize $x_0=1$, so
$v=v_{e-1}=v_e$ and $x_jv=B_jv$. The final word of the trivial sector
is the pure power of $x_0$, with value one. Write $e_0$ for the row
selecting it. Then $x_ix_j=e_0B_iB_jv$. For $(2,2)$ the corresponding
rows of every entry of $F$ vanish in all sectors.

For each invariant quadratic $f=\sum c_{ij}x_ix_j$ the checker verifies
that the symmetrized coefficients vanish across distinct characters.
Thus $\sum c_{ij}B_iB_j$ acts on the trivial sector, which contains
a nonzero component of $v$ with eigenvalue $f(x)$. For $(1,3)$ this
operator for $\tau$ has rank 232 out of 232. For $(2,2)$ both operators
for $\tau,\theta$ have rank 1516 out of 1516. This proves the asserted
nonvanishing without any reducedness hypothesis.

Run from the workspace root with NumPy, python-flint and a C++17 compiler
with BLAS or Accelerate.

    lake build +SP03.SymThreeTrace
    python3 -B symplectic-ed/code/sym_three.py

The [external run](logs/sym-three.txt) used Python 3.15.2, NumPy 2.5.5, python-flint 0.9.0 and
Apple clang 21.0.0 with Accelerate on Darwin arm64. Products accumulated
in binary64 use nonnegative integer residues with dot lengths bounded
so that every partial sum is below $2^{53}$.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed the argument, the Lean lemma,
the external calculation and this note.
