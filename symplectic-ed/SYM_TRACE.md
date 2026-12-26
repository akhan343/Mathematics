# The trace test for SP-03

The [transfer theorem](lean/SP03/SymInputResult.lean) bounds the joint
dimension for independent complex parameters by the size of any spanning
list at the marked prime. Lean proves the [normalized pole law](lean/SP03/SymSpectrumResult.lean)
using [spectral projectors](SYM_SPECTRUM.md) and a [half-rank trace
calculation](SYM_ADAPT.md). The [projective exclusion](lean/SP03/SymPowerResult.lean)
below rules out both kinds of poles. The [affine proof](SYM_AFFINE.md)
constructs the spanning list separately. The older [block proof](SYM_FOUR.md)
and the full degree-twelve calculation provide comparisons.

## The two tests

Write $D$ for the marked symmetric matrix modulo $1009$ in [the rank certificate](SYM_RANK.md).
Work over the algebraic closure of the residue field. Let $Y$ satisfy the
two homogeneous quadratic systems and the two linear orbit conditions from
[the one-prime reduction](SYM_PLACE.md). Define

$$
 B=YD^\top,\qquad C=JYJD^\top.
$$

The computation proves that $Y=0$ if $\operatorname{tr}B=0$ and **either**
of the following pairs of equations holds.

* The nilpotent test imposes $\operatorname{tr}B^2=\operatorname{tr}B^4=0$.
* The second test imposes $\operatorname{tr}(CB)=\operatorname{tr}(CB^3)=0$.

Here is why these alternatives suffice for every possible escape.

## Isolating the nonzero spectrum

Suppose a critical matrix escapes at an integral lift of $D$ in
$\mathbb C_{1009}$. Keep the notation $t,Z,Y,F,G,N,M$ of
[the place argument](SYM_PLACE.md), so $Y=\bar Z\ne0$. In particular

$$
 \bar N=B+JDY^\top J,\qquad
 \bar M=D^\top Y+JY^\top DJ,\qquad
 \bar N Y=BY=Y\bar M .
$$

Both reduced operators are symmetric and anticommute with $J$.
If $Y$ has rank four, apply the full-rank lemma directly and use the second test.
The rank cannot exceed four by isotropy. Assume henceforth that $r=\operatorname{rank}Y\le3$.

The orbit pairing gives $\operatorname{tr}B=0$. For completeness put
$T=\left(\begin{smallmatrix}0&Y^\top\\Y&0\end{smallmatrix}\right)$,
$K=\operatorname{diag}(J,J)$, $S=KTK$ and let $L$ be the analogous double of $D$.
Then $TS=ST=0$, $T^2=S^2$ and $[S,KLK]=-[T,L]$. The first two identities
follow from isotropy and commutation of the Gram matrices with $J$, the last
from the two orbit conditions. Choose a complement $A$ to $\ker T^2$, and
let $H$ assign weights $-1,0,1$ on $A,TA+SA,\ker T\cap\ker S$ respectively,
and weight zero on a remaining complement in $\ker T^2$. This is well defined.
Both latter spaces lie in $\ker T^2$, and if $Ta+Sb$ lies in the common kernel
with $a,b\in A$, applying $T,S$ gives $T^2a=S^2b=0$. Thus
$[H,T]=T$ and $[H,S]=S$. Pair the commutator identity with $H$ by trace.
It gives $2\operatorname{tr}(TL)=0$, hence $4\operatorname{tr}B=0$.
This is the argument of [RayGrading](lean/SP03/RayGrading.lean) and
[RayPairing](lean/SP03/RayPairing.lean) over the residue field.

Let $d$ count the nonzero eigenvalues of $B$ with algebraic multiplicity.
If $d=0$, the nilpotent test applies. Since the trace is zero, $d=1$ is
impossible. Thus $2\le d\le r\le3$. The product $(JDY^\top J) B$
is zero by isotropy. Taking determinants in the resulting product identity gives

$$
 \det(I-z\bar N)=\det(I-zB)\det(I+zB).
$$

Indeed $JDY^\top J$ is similar to $-B^\top$. Consequently the nonzero
generalized eigenspaces of $\bar N$ have total dimension $2d$. The restriction
of $\bar N$ to $\operatorname{im}Y$ is $B$ there. All nonzero generalized
eigenspaces of $B$ lie in that image, since $B$ acts by zero on the quotient.

As in [the projector construction](SYM_PLACE.md), use a common polynomial of
$\bar N^2,\bar M^2$ to project onto their nonzero generalized eigenspaces,
zero on the full generalized zero space. The two dimensions agree since
$NZ=ZM$ and $Z$ is invertible over the fraction field. Lift to self-adjoint
integral idempotents $P,Q$ by iteration of $3x^2-2x^3$, preserving commutation
with $J$, the Gram matrices and the respective operators, and preserving
$PZ=ZQ$. The images carry perfect pairings since the projections are self-adjoint.
Put $Y_* = \bar P Y=Y\bar Q$, $Y_0=Y-Y_*$. The ranks are $d,r-d$.
The full-rank lemma applies on these two matching $2d$-dimensional summands.
All traces for $Y_*$ computed with compressed $\bar P D\bar Q$ agree with the
ambient traces using $D$, since $J$ commutes with the projections and every
datum factor lies between projected factors under the cyclic trace.

## Deleting the residual part

If $Y_0$ is nonzero then $d=2$ and $Y_0$ has rank one.
The image of $Y_0$ is the dimension-one generalized zero space inside
$\operatorname{im}Y$, so $\bar N Y_0=Y_0\bar M=0$. Both Gram matrices of
$Y_0$ vanish. In fact they commute with $J$ by orthogonal compression, and a
rank-one symmetric matrix $u u^\top$ cannot commute with $J$. Its image would
be a $J$ eigenline, and skew symmetry would force the eigenvalue to equal its negative.
The two projected parts have mutually orthogonal images and row spaces.

Write $B_i=Y_i D^\top$ for $i=*,0$. From isotropy
$Y D^\top Y_0=\bar N Y_0=0$ and $Y_0 D^\top Y=Y_0\bar M=0$.
Projecting on the two sides gives $B_0^2=B_* B_0=B_0 B_*=0$.
Thus $B^3=B_*^3$. Also $\bar N JY_0=0$ and $\bar M JY_0^\top=0$,
whence

$$
 YD^\top JY_0=0,\qquad Y_0 J D^\top Y=0 .
$$

The terms with $JY_0J$ consequently vanish in both traces.
The sole remaining cross term is $\operatorname{tr}(JY_* J D^\top Y_0 D^\top)$.
At least one Gram matrix of $Y_*$ vanishes. Indeed their ranks are even
since they are symmetric and commute with $J$ (the two eigenhalves of $J$
pair perfectly and the restrictions are adjoints). Their sum of ranks is at
most two since $Y_* Y_*^\top Y_*=0$. This last identity follows from the
integrality of $FZ/t$ by projection. More explicitly, the image of $Y_*^\top Y_*$
lies in $\ker Y_*\cap\operatorname{im}Y_*^\top$, which has dimension
$\operatorname{rank}Y_*-\operatorname{rank}(Y_*Y_*^\top)$. If $Y_*^\top Y_*=0$, projecting
$\bar N JY_*=-J\bar N Y_*$ to the complementary summand gives
$Y_0 D^\top JY_*=0$. If $Y_*Y_*^\top=0$, the transposed argument gives
$Y_* J D^\top Y_0=0$. Either equality kills the cross term.

Thus the second test applies to $Y$, contradicting its nonvanishing.
The argument excludes escape for any integral lift with the specified reduction.
By [independent lifting and specialization](lean/SP03/SymPlacePrime.lean),
the marked bound now gives $j\le3652$ for independent complex parameters.
Combining with the lower bound and $D_4=2176+8j$ gives $D_4=31392$.

## External elimination

After imposing the trace hyperplane the chart has 31 free coordinates.
The [Python program](code/sym_trace.py) computes the quadratic and cubic
relations and the coefficients of the trace quartic. The
[C++ continuation](code/sym_trace.cpp) imposes the quartic in degree four,
then uses the homogeneous multiplication and commutation procedure of
[the affine calculation](code/sym_rank.cpp). Each basis size bounds a
homogeneous component from above. The three signs preserve both trace
polynomials by transposition and cyclicity and by conjugation.
All operations remain valid after extending the field. An empty list in
degree twelve kills every twelfth power, which excludes every nonzero point.

| Test | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Nilpotent |400|2641|8097|8354|6825|4816|2301|509|38|1|0|
| Second |400|2641|8097|8415|6854|4844|2301|509|38|1|0|

## Lean proof of transfer

The earlier [reduction](lean/SP03/SymTraceResult.lean) uses an adapted
decomposition, two degree-twelve span tests and two affine bounds. The
proof of [`FiniteRows.from_marked_rank`](lean/SP03/SymInputResult.lean)
uses the pole law directly and only needs to exclude nonzero points of
the two projective systems. Its sole premise is the rank bound 3,652 on
the joint projector at the marked sample.

| Step | Lean result |
|---|---|
| Normalized poles | [The moment law](lean/SP03/SymSpectrumResult.lean) applies to every normalized pole. |
| Cubic coefficients | [All sixteen blocks](lean/SP03/SymCubicResult.lean) have the prescribed entries and the required inverses. |
| Ordinary and mixed tests | [Pure powers](SYM_POWER.md) force the eleven selected coordinates to vanish in each system. The cubic reductions then eliminate the other coordinates. |
| Passage to characteristic zero | [`joint_of_rank`](lean/SP03/SymInputResult.lean) transfers any rank bound. [`no_smaller_list`](lean/SP03/SymInputResult.lean) rules out every bound below 3,652. |

The alternate elimination in the preceding table is useful as an
independent numerical check. To restore the trace pivot, replace it by
the linear combination from the trace equation. Each degree-twelve
expression changes by a multiple of the trace form with a homogeneous
multiplier of degree eleven. The formal proof uses a degree-thirteen
identity at a common zero and does not require the entire degree-twelve
row span. See the [boundary notes](SYM_BOUNDARY.md), [quartic trace
identities](SYM_FOURTH.md) and [power certificates](SYM_POWER.md) for
the exact checks and their generators.

## Reproduction

From the workspace root run the checks with the dependencies in
[the rank notes](SYM_RANK.md). The [boundary log](logs/sym-trace.txt)
and [affine log](logs/sym-rank.txt) record separate computations. The [alternate chart](logs/sym-trace-alt.txt) and [affine rerun](logs/sym-rank-recheck.txt) reproduce the dimensions and the closing determinants.

    python3 symplectic-ed/code/sym_trace.py
    python3 symplectic-ed/code/sym_boundary.py
    python3 symplectic-ed/code/sym_trace.py --alternate --save-tail symplectic-ed/build/sym-trace
    python3 symplectic-ed/code/sym_boundary_tail.py symplectic-ed/build/sym-trace
    python3 symplectic-ed/code/sym_boundary_words.py symplectic-ed/build/sym-trace
    python3 symplectic-ed/code/sym_boundary_cubic.py symplectic-ed/build/sym-trace
    python3 symplectic-ed/code/sym_block_cover.py
    python3 symplectic-ed/code/sym_grade_table.py
    python3 symplectic-ed/code/sym_block_match.py
    python3 symplectic-ed/code/sym_affine_rows.py
    python3 symplectic-ed/code/sym_affine_three.py
    lake build SP03
    lake env lean symplectic-ed/lean/Dependencies.lean
    lake env lean symplectic-ed/lean/Statements.lean

Both boundary runs used Python 3.15.2, NumPy 2.5.5, python-flint 0.9.0,
Apple clang 21.0.0 and Accelerate on macOS arm64. The alternate run
overlapped other checks. The [kernel replay](logs/sym-trace-replay.txt)
lists the exact command and module names.

## Declaration of AI assistance

GPT-6 through OpenAI Codex developed the proof, wrote this note and
implemented the computations.
