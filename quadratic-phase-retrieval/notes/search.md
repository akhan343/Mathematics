# How the eight-dimensional example was found

The direct starting point was the [September 2026 dimension-seven upper bound](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/verification/reviews/FR-11-review.md). I first considered enlarging the quotient kernel on complex cubics. The sign attached to an unordered factorization has to change on replacing a polynomial by its negative. Repeated roots constrain the possible sign assignments. See [the separate obstruction proof](obstruction.md). The search below uses a different family of maps.

## A spectral search for strict certificates

Use the Frobenius inner product. For real skew matrices $H_a$ define a self-adjoint operator on symmetric matrices by
$$T(S)=\sum_a H_a S H_a^T.$$
For $S=(uv^T+vu^T)/2$, direct expansion gives
$$\langle S,T(S)\rangle=-\tfrac12\sum_a(u^TH_av)^2,\qquad
\|S\|^2=\tfrac12(\|u\|^2\|v\|^2+\langle u,v\rangle^2).$$
If $T$ has at least $d(d+1)/2-m$ positive eigenvalues, take the $m$ measurement matrices to be an orthonormal basis of its bottom eigenspaces, splitting a multiple eigenvalue if needed. A vanishing measurement vector puts $S$ in the complementary positive space, forcing $S=0$ and thus $u=0$ or $v=0$. More explicitly, if the bottom eigenvalue is $a$ and the $(m+1)$-st eigenvalue in increasing order is $b>0$, then
$$\sum_{j\le m}(u^TA_j v)^2\ge \frac{b}{2(b-a)}\|u\|^2\|v\|^2.$$
Indeed $0\ge\langle S,T(S)\rangle\ge b\|S\|^2-(b-a)\|P_M S\|^2$, with $M$ the span of the first $m$ eigenvectors. Here $a\le0$ by taking $S=uu^T$.

This criterion also detects the existence of a strict **bilinear sum-of-squares certificate** for some family of size $m$. To see the reverse implication, suppose
$$\sum_j (u^TA_jv)^2=c\|u\|^2\|v\|^2+\sum_k(u^TB_kv)^2,\qquad c>0.$$
Average with the swapped variables to split each $B_k$ into its symmetric and skew parts. Decompose the $c$ term using orthonormal bases of all symmetric and skew matrices. Transferring the skew terms to the left gives an identity of quadratic forms in $S$ of the form
$$\sum_j \langle S,A_j\rangle^2+2\langle S,T(S)\rangle
=c\|S\|^2+\sum_k\langle S,\operatorname{sym}(B_k)\rangle^2.$$
This holds on every symmetric matrix. In fact a quadratic form vanishing on every $u\odot v$ vanishes on $xx^T$ and $xx^T-yy^T=(x+y)\odot(x-y)$. Polarization then shows its associated bilinear form vanishes on every pair $xx^T,yy^T$, which span the symmetric matrices in each slot. Thus $T$ is positive definite on the common orthogonal complement of the measurements. This reverse implication concerns the certificate class. It gives no universal lower bound for phase retrieval.

The numerical code writes the coordinates of the $H_a$ in a fixed orthonormal skew basis as columns of $X$, and normalizes $\|X\|_F=1$. The matrix of $T$ is a linear function of $X X^T$ obtained by exchanging the second and third tensor indices, then restricting both slots to the symmetric basis. The normalization leaves a compact feasible set. The objective in [search_sos.py](../code/search_sos.py) is a smooth minimum over all but the smallest $m$ eigenvalues, using temperatures $10^{-2},3\cdot10^{-3},6\cdot10^{-4},10^{-4},2\cdot10^{-5}$. The gradient is the adjoint index exchange applied to a weighted sum of spectral projectors, followed by the derivative of $X X^T/\|X\|_F^2$. Crossing eigenvalues at the truncation index can make the objective nonsmooth. This is a discovery procedure.

## The unexpected rank drop

In the initial eleven-output run on seven variables, the best objective values were close to zero from below. The twelve-output runs did yield positive values near $0.0154$. I tried the neighboring dimension with a target of thirteen. Run 7, using a full-width factor in the skew basis and seed 23423, had only **twelve** negative eigenvalues. Multiplying the normalized spectrum by 120 gave approximate clusters
$$-9\ (12),\qquad 1\ (18),\qquad 3\ (5),\qquad 15\ (1).$$
The covariance appeared to have six nonzero eigenvalues, all near $1/6$. These observations suggested looking for an exact high-symmetry representative. The [numerical log](../logs/search_sos_8_13.txt) is evidence for the discovery process alone.

The [diagnostic code](../code/search_spectrum.py) computes the linearized stabilizer of the six-dimensional skew space $H$. Its three near-zero singular values and the equal singular values of each of the three stabilizer matrices suggested quaternionic units. Brackets of the six skew directions appeared to span a space of dimension ten. Its leading four singular directions $P$ were nearly orthogonal to $H$. Products of these four matrices with the three stabilizer matrices reproduced the twelve-dimensional negative eigenspace. This suggested a splitting $10=4+6$ inside the Lie algebra of quaternionic skew matrices of size two, or equivalently inside $\bigwedge^2\mathbb R^5$. A natural candidate was the alternating group on five letters, acting by permutations on six points. These were clues guiding the exact computation. No uniqueness of a symmetric optimum is asserted.

## From the group action to the matrices

[search_a5.py](../code/search_a5.py) builds the following spaces with integers. The order on pairs is lexicographic, with indices beginning at zero.

1. Use the fractional linear permutations of $\mathbb F_5\cup\{\infty\}$ from determinant-one matrices. Write $C$ for the $6\times15$ incidence matrix of edges $ij$, with entries $+1$ at $i$ and $-1$ at $j$. Set $W=6I-C^TC$. Let $P$ be the sum of the induced signed permutations on edges, weighted by $4,0,1,-1$ according as a permutation fixes $6,2,0,1$ points. Put $D=5W-2P$. Integer multiplication gives $P^2=15P$, $D^2=30D$ and $PD=0$. Their ranks are four and six.
2. For the masks $(p,q)=(1,1),(2,3),(3,6),(4,7),(5,4),(6,5)$ take $G_i e_a=(-1)^{\operatorname{popcount}(a\mathbin{\&}q)}e_{a\mathbin{\mathrm{xor}}p}$. They anticommute and square to $-I$. Write $E$ for the $15\times64$ array with rows the flattened $-G_iG_j$ for $j<5$ and $G_i$ for $j=5$. Put $J=G_0G_1G_2G_3G_4$ and $K=(I+G_0+\cdots+G_4)G_5$.
3. Read each row of $PE$ as an $8\times8$ matrix. Multiply on the right by $J,K,JK$ to give a spanning list for the measurement space $M$. The auxiliary spaces $H$ and $Q$ use rows of $DE$ and rows of $CE$ multiplied on the right by $J$, respectively.
4. To select small integral bases, compute the rational reduced row-echelon form, clear denominators, and divide on the left by the column Hermite normal form. The columns now span the full integer coordinate lattice, so the rows span the saturated lattice in their real row space. Apply LLL and split into mutually orthogonal blocks. Enumerate short primitive combinations within each block by exact LDL bounds. A clique search for mutually orthogonal vectors, filtering for squared norms dividing 240, gives the saved rationally weighted certificate. The exact sum-of-squares identity uses the twelve measurements, the identity, five additional symmetric matrices and six skew matrices. The weights for the four blocks are $240,-432,-48,-240$ divided by each row's squared Frobenius norm.

With $H$ now an orthonormal basis of the six auxiliary skew directions, the corresponding operator satisfies
$$20T=-9\Pi_M+\Pi_R+3\Pi_Q+15\Pi_{\mathbb RI},$$
where $R$ is the orthogonal complement of $M,Q,\mathbb RI$ within symmetric matrices. This can be checked by integer multiplication after scaling every projector by 240, as in [search_spectrum.py](../code/search_spectrum.py). To recover the signed identity, substitute $S=u\odot v$, use the two identities at the beginning, and note $\|\Pi_{\mathbb RI}S\|^2=\langle u,v\rangle^2/8$. The Lean proof instead checks the resulting coefficient equations directly. The spectral diagnostics, LLL selection, and the general reverse implication about certificates have not been formalized here.

## Eleven-output investigations

The [curvature optimization](../code/search_sos.py) tried 32 then 256 starts in dimension seven. A [variant](../code/search_regularized.py) tested 420 additional starts with several penalties and a variable preference for $T(I)$ close to a scalar matrix. The [block variant](../code/search_blocks.py) constrained the covariance to commute with prescribed simultaneous sign changes. Labels are bit strings and each skew coordinate has the exclusive-or of its two labels. These trials returned no strictly positive target value. The same search at twelve outputs found a seven-dimensional candidate, superseded here by restricting the certified eight-dimensional family.

[search_direct.py](../code/search_direct.py) also works directly on measurement subspaces. It searches numerically for real counterexample pairs, with no assumption of equal lengths of the original signals. Homogeneity permits independent normalization of the bilinear inputs.

* In the alternating-group experiment the input representation has dimensions $3+4$. Outputs have dimensions $1+1+4+5$. Group averaging produces intertwining matrices. I varied two coefficients in the five-dimensional summand over 5000 samples. A tangent Gauss–Newton run from 24 initial pairs always found an output norm below $3\cdot10^{-10}$ for these samples. See [log](../logs/search_equivariant.txt).
* The conditioning experiment takes $J_x$ with rows $(A_jx)^T$ and optimizes smooth penalties on $J_x^TJ_x+\tau I$ over frames with orthonormal rows. Gaussian quantiles of scrambled Sobol samples, normalized onto the sphere, approximate the integral. The penalties use the trace of inverse powers or a log-sum-exp of negative log determinants. Stages reduce $\tau$ from $0.1$ to $0.0008$. The [log](../logs/search_smooth.txt) gives the restart number, regularizer, exponent, loss, count of residuals below $10^{-8}$ and residual percentiles $0,20,50,80,100$. The probe stops as soon as a sufficiently small residual is detected at a checkpoint. The other percentiles need not describe converged points.
* The third experiment uses the expected one-dimensional zero set on $S^6\times S^6$. At a regular zero with differential $J$ and unit tangent $t=(t_1,t_2)$, the normal acceleration is $-J^T(JJ^T)^{-1}q$ for $q_j=2t_1^TA_jt_2$, by differentiating the equations twice. Radial acceleration terms vanish from the equations at a zero. This suggested a heuristic direction for shortening zero curves, contracting the symmetric product of the current pair with $(JJ^T)^{-1}q$. Regularization, clipping, resampling, momentum, and retraction to orthonormal rows make this an approximate search. The [log](../logs/search_flow.txt) gives restart, iteration, number of training residuals below $10^{-6}$, count below $10^{-8}$ in a fresh batch of 100, and fresh minimum and median residual. It did not isolate a zero-free example.

All these numerical observations are inconclusive about the minimum in dimension seven.

## Reproduction

Run from the project directory. Local versions were Python 3.15.2, NumPy 2.5.5, SciPy 1.18.1 and SymPy 1.14.0. Floating-point trajectories can vary with BLAS and CPU. The integer generator and Lean verification do not require agreement with any numerical run.

```sh
export VECLIB_MAXIMUM_THREADS=1
python3 code/search_a5.py --check certificates/eight.json
python3 code/search_sos.py --d 8 --m 13 --rounds 12 --steps 110 --seed 23423 --out /tmp/fr11-candidate.npy
python3 code/search_spectrum.py --numeric /tmp/fr11-candidate.npy
python3 code/search_sos.py --d 7 --m 11 --rounds 32
python3 code/search_sos.py --d 7 --m 11 --rounds 256 --steps 140 --seed 75631
python3 code/search_sos.py --d 7 --m 12 --rounds 16
python3 code/search_regularized.py --d 7 --rounds 420 --seed 597818
python3 code/search_regularized.py --d 8 --rounds 150 --seed 13184
for labels in 0001111 0011223 0123456; do
  python3 code/search_blocks.py --labels "$labels" --m 11 --rounds 100 --steps 110 --early .000001
done
for labels in 1234567 0011223 0012345 0011224; do
  python3 code/search_blocks.py --labels "$labels" --m 12 --rounds 40 --early .012
done
python3 code/search_direct.py equivariant --rounds 5000 --seed 47289
python3 code/search_direct.py smooth --rounds 12 --seed 241
python3 code/search_direct.py flow --rounds 20 --seed 96701
```

The exploratory spectral logs for $(d,m)=(10,17),(11,20),(11,19),(12,21),(15,28)$ use the same seed and step count as $(8,13)$, replacing the two dimension options and omitting the output path. None supplied a certified improvement.

## Quaternionic rows

The rank-six covariance in the eight-dimensional spectral experiment was
invariant under a three-dimensional Lie algebra. That suggested using four
imaginary quaternion outputs, each transforming under the same right action
on two quaternions. A single row with axis $u$ sends $z$ to $2\bar z u z$.
For the polar equation, fixing $z\ne0$ leaves one free real multiple
of $uz$. Four such conditions lead to two quaternion equations in two
unknowns. The determinant after clearing a common squared norm is a quartic
in the four real multiples. Restricting the first three rows to
$x,y,x+y$ with axes $i,j,k$ and the fourth to $x+py$ reduces the search
to small quaternion coefficients and one axis.

[search_hopf.py](../code/search_hopf.py) expands this quartic and recovers
the positive definite Gram matrix on the six pairwise products. The
choice $p=(1+i+j+k)/2$ with fourth axis $-i$ makes the Gram matrix very
simple. Four separate real rank-three tests handle the exceptional case
in which a row vanishes. The [integer data](../certificates/hopf.json)
contain a second family with twelve outputs on eight coordinates. The
formal verification starts from the formula itself and checks all
entries are in the indicated range.

I then tried dropping one output direction after a real hyperplane
restriction. [search_hopf11.py](../code/search_hopf11.py) samples 12,000
such choices, allowing correlated, planar, discrete and fully mixed
directions. Every candidate admitted a very small residual in the
[numerical search](../logs/search_hopf11.txt). The sign obstruction in
the paper proves failure if the surviving measurements include three
complete Hopf blocks. It leaves open general mixed projections.

## The general count

For $n$ quaternion inputs, every Hopf row on a pair $X,Y$ that is
independent over the quaternions costs three real parameters in a
collision count. Simultaneous right multiplication and relative real
scaling remove five parameters from the $8n$-dimensional pair. The
resulting count is $8n-4$ outputs, with a separate treatment needed for a
single quaternionic line. I initially considered only complete blocks.
The refinement to $2n$ blocks and $2n-4$ scalar rows achieves the count
without rounding it to a multiple of three. Adding a fixed norm term to
each scalar row also gives a positive definite output for $n\ge3$.
A direct linear argument shows $2n$ complete blocks are necessary even
with all norm-covariant scalar supplements. See
[the paper section](../sections/generic.tex).

To avoid an unspecified generic choice, I used lacunary binary digits
assigned to one coefficient at a time. Increasing lengths of the runs of
identical coordinate assignments allow univariate interpolation after a
denominator estimate. This gives an explicit formula in every dimension
$4n$ for $n\ge2$. It also permits arbitrary integer offsets. The unshifted
list is extremely ill conditioned in floating point. No small required
precision for its numerical realization is asserted.
[search_digits.py](../code/search_digits.py) lists the truncated row
coefficients with a common power-of-two denominator. The first omitted
term occurs at some exponent greater than the requested bit count $p$.
Comparing all omitted terms with the full binary tail gives an entrywise
error at most $2^{-p}$. This is an error bound for the coefficients,
without any guarantee that a given truncation retrieves.

## Rotation-equivariant measurements on seven real coordinates

I tested input coordinates of weights $0,1,2,3$ under one circle, using
one real output and complex outputs of weights $1,2,3,4,6$.
[search_rotation11.py](../code/search_rotation11.py) uses three kinds
of coefficients, random signs, real normals and complex normals, with
3,000 trials each. The highest output is a multiple of $c^2$. Therefore
one bilinear input can have its last complex component initialized at
zero. The [scores](../logs/search_rotation11.txt) are numerical.

The highest-weight output suggested applying the common-kernel obstruction
to *any* continuous orthogonal input symmetry. If the fastest input plane
has multiplicity one, the doubled frequency has real dimension at least
two. The slower input space has dimension five. For multiplicity two, a
pair of quadratic forms on the fastest four-space gives an additional
obstruction via the same plane argument as the quaternionic work.
Multiplicity three costs at least sixteen rows. Compactness turns the
infinitesimal calculation into a finiteness theorem for the entire
orthogonal symmetry group. This yields a rigorous exclusion beyond the
specific weights in the experiment.

For a sharp example in the infinitesimal symmetry class, I retained
the same five complex outputs but allowed two scalar components. The
choices $t^2,|a|^2$ reduce a polar collision to one purely imaginary
product and the equation $ts=0$. Using $i$ as the coefficient of the
weight-two term $2\bar a c$ forces the last undetermined product to vanish
after taking an imaginary part. The resulting matrix entries are all
$0,\pm1$. [search_rotation.py](../code/search_rotation.py) generates
[the matrices and infinitesimal generators](../certificates/rotation.json)
and checks their identities symbolically. The analytic argument and the
sharpness theorem are in [the paper](../sections/rotation.tex) and
[Lean](../lean/FR11/RotationExample.lean).

Additional commands from the project directory follow.

```sh
export VECLIB_MAXIMUM_THREADS=1
python3 code/search_hopf.py --scan --check certificates/hopf.json
python3 code/search_hopf11.py
python3 code/search_digits.py --n 3 --bits 128
python3 code/search_rotation11.py
python3 code/search_rotation.py --check certificates/rotation.json
lake build FR11.HopfEntries FR11.HopfExplicit FR11.RotationExample
```
