# An infinite family of rank-one gains by signed bands

**2026-12-29.** All rank-one gains asserted below concern uniform injectivity on unrestricted real matrices. The argument gives an existence result. It does not provide a matching lower bound by itself.

## Statement

Let $d\ge3$ and let $d-1$ not be a power of two. Then
$$
                  \mu_{\mathbb R}(d,1)\le4d-5 .
$$
Equivalently $M(d,d-2)\ge(d-2)^2+1$. In combination with the odd-degree obstruction and the standard complex-count upper bound, this answers the **strict gain** question for rank-one recovery. For $d>2$, put $c=d-2$ and let $P$ be the smallest power of two at least $c$. Odd degree is equivalent to $d\equiv\pm c\bmod 2P$ by [the cited degree calculation](literature.md). The positive sign requires $P=1$, i.e. $d=3$. The negative sign requires $P\mid d-1$. Since $P\ge d-2$ this means $P=d-1$ except in size three. Conversely $d-1$ a power of two gives odd degree. At $d=2$ the entire space is the difference cone, and $d-1=1$ is also a power of two. Thus strict gain occurs exactly when $d-1$ is not a power of two, subject to the cited conventional inputs. The amount of gain can require further estimates. For even dimensions the strict gain already follows from [Yang and Wang, Theorem 5.1](https://hexagonmath.org/pdf/2612.01101v1), which inspired our use of circle symmetry. Here the same signed-band argument works in either parity.

## Circle representation and tests

Write $d=2n+1$, allowing $n$ to be a half-integer. Let $p$ be the largest power of two strictly below $d-1$. The assumptions imply $n<p<2n$. Use complex coordinates indexed by $-n,\ldots,n$ in steps of one, with the reality rule $v_{-i}=\overline{v_i}$. The resulting real vector space has dimension $d$. In the basis given by real coordinates on $v_0$ when present and by real and imaginary parts on the positive-indexed entries, its complexification is $\mathbb C^d$. Real endomorphisms identify with complex matrices having $A_{-i,-j}=\overline{A_{ij}}$. The rank of a real endomorphism equals the rank of its complex matrix. Call the positions $i-j=s$ the signed band $s$.

Take the following real-linear tests.

* On the main diagonal take three real linear forms in its $d$ independent real coordinates.
* On each of the positive bands $p,2n$ take one complex-linear form. Each complex form supplies two real tests.
* On each other positive band take two complex-linear forms.

Choose all free real coefficient coordinates algebraically independent over $\mathbb Q(i)$. This is possible by avoiding successively the algebraic closures of countable fields. These choices give $3+4+4(d-3)=4d-5$ real tests. By evaluation on the real matrix units each test is a trace pairing. Every positive band tested twice has the property that any nonzero vector in its test kernel has at least three nonzero positions. In fact any one or two coefficient columns are independent by the nonvanishing of generic minors. Analogously a nonzero vector in the kernel of a single complex test requires at least two positions. In particular band $2n$ vanishes.

Suppose a nonzero matrix $A$ of rank at most two belongs to the common test kernel. Let $T$ be the set of its occupied signed bands, so $T=-T$. The largest signed band has at most two nonzero entries. Indeed, ordering its nonzero positions by increasing row also orders them by increasing column. Selecting these rows and columns gives a triangular matrix since higher signed bands vanish. If the largest signed band were zero then $A$ would be diagonal, with at most two nonzero entries. These entries supply at most two independent real coordinates, which the three generic tests separate. Consequently the largest signed band must be $p$ and it has exactly two nonzero entries. The smallest signed band is $-p$, again with two nonzero entries. In particular $A$ has rank exactly two.

## A counting lemma for rank-two supports

Write $I$ for the set of nonzero row indices and $J$ for the **negatives** of the nonzero column indices. We work with sums $i+j$ on $I\times J$, so the array entry of interest is $A_{i,-j}$. Put $m=|I|$, $l=|J|$, $t=|T|$. A rank factorization through $\mathbb C^2$ writes $A_{i,-j}=\det(u_i,v_j)$ using nonzero two-vectors. Give the rows and columns labels equal to their projective directions. There are $k$ distinct labels in the union. The entry is nonzero exactly when the two labels differ. For label $q$ let $a_q,b_q$ be the counts of rows and columns so labeled. A mixed label occurs on both sides. We claim
$$
               m+l+k-4\le 2t,\qquad
               m+l+k-4< 2t\quad\text{if }0\notin T .
$$

The first row and first column have the same label $\alpha$, since otherwise the smallest sum could occur at only their unique corner. Likewise the last row and last column share a label $\beta$. Any coordinatewise increasing chain of distinct good pairs, meaning unequal labels, yields that many distinct sums in $T$.

If $\alpha\ne\beta$, take the chain along the first row and then the last column, keeping the good pairs. It gives
$$
       t\ge m+l-1-b_\alpha-a_\beta .
$$
The corner counted once is good. The first column and last row give the bound $t\ge m+l-1-a_\alpha-b_\beta$. Add these and use
$$
                   m+l-k=\sum_q(a_q+b_q-1).
$$
This proves the weak inequality. Equality requires all labels other than $\alpha,\beta$ to occur only once.

If $\alpha=\beta$, let $\gamma$ be the label of the last row not labeled $\alpha$ and $\delta$ the label of the last column not labeled $\alpha$. They exist because the rank is two. Along the first row take all columns of label different from $\alpha$, ending at that last such column. Continue there by taking the remaining rows of label different from $\delta$. Reversing the roles of the two axes yields a second chain. Thus
$$
 t\ge m+l-1-b_\alpha-a_\delta,\qquad
 t\ge m+l-1-a_\alpha-b_\gamma .
$$
If $\gamma\ne\delta$ then $a_\delta\le a_\delta+b_\delta-1$ and $b_\gamma\le a_\gamma+b_\gamma-1$, since $b_\delta,a_\gamma\ge1$. Adding gives $2t\ge m+l+k-3$. If $\gamma=\delta$, the same sum gives $2t\ge m+l+k-4$, with equality possible only when all labels other than $\alpha,\gamma$ occur once.

In either case equality leaves precisely two mixed labels, say $q_1,q_2$, and all other labels are singletons. Form a rectangle using the rows labeled $q_1$ or pure row labels, and columns labeled $q_2$ or pure column labels. Form a second rectangle interchanging $q_1,q_2$ and keeping all pure rows and columns in both rectangles. The two rectangles consist entirely of good pairs. If $X,Y$ are their respective side sets for either rectangle, then $X+Y\subseteq T$ and $|X+Y|\ge |X|+|Y|-1$. This follows by walking along the two sides from the least to the greatest pair. The two lower bounds sum to $m+l+k-4$ since exactly $k-2$ singleton positions are used twice. Equality therefore forces both sumsets to equal $T$ and both inequalities to be equalities.

Neither side set can have size one. A single fixed row or column cannot see both $p$ and $-p$, since the other index has range at most $2n<2p$. For two sets of size at least two, equality in the sumset bound forces both sets to be arithmetic progressions with the same step. To see this, every monotone unit-step path through the ordered rectangle from the least to greatest pair must list the entire sumset in order. Switching the two steps across any elementary square equates the corresponding adjacent differences on the two sides. Thus $T$ is itself an arithmetic progression with at least three terms. If $0\notin T$ then symmetry makes $t$ even. Its step is $2p/(t-1)$, an integer. The positive odd number $t-1$ therefore divides a power of two, forcing $t-1=1$, impossible. This proves the claim.

Only the coincidence of the first labels is needed. One may always take the last row and column of label different from the first label, as in the second case. The indexing $0,\ldots,d-1$ on both sides shifts all sums by $d-1$.

## Elimination of a bad matrix

The transcendence degree over $\mathbb Q(i)$ of the matrix entries is at most $m+l+k-4$. Indeed, the $m+l$ vectors take one scalar per vector and one coordinate per projective point. To account for the subtraction of four, normalize two independent row vectors to the coordinate basis by a common invertible change $G$ on the row vectors, using $G/\det G$ on the column vectors to keep every determinant fixed. Now apply a change with four fresh independent transcendental entries in the same fashion. The resulting vectors determine both the four new entries and all the matrix entries, while their projective coincidences still allow the preceding $m+l+k$ bound.

Normalize a chosen nonzero entry on band $p$ to one by multiplying $A$ by a positive number and conjugating it by the diagonal unitary with entries $e^{ij\theta}$. These operations preserve all zero tests, rank and reality. This normalized matrix has transcendence degree at most $m+l+k-6$. To see the further subtraction of two, apply the same change again with fresh independent parameters for the scalar and the phase. One can take the phase itself transcendental on the unit circle over the field generated by the entries and the scaling factor. The two entries at the normalized position and its partner now have the form $s z^p,s z^{-p}$. They recover $s,z$ up to algebraic ambiguity. All normalized entries can then be recovered, also up to algebraic ambiguity. The previous bound applies to this transformed matrix, giving the stated subtraction.

Over the field generated by the normalized entries, the occupied bands impose
$$
                  2t-2+\mathbf 1_{0\in T}
$$
independent scalar equations on the test coefficients. Each occupied positive band except $p$ gives four real scalar conditions, $p$ gives two, and a nonzero diagonal gives three. To see independence, in each test choose one nonzero entry and solve for its scalar coefficient or its pair of real and imaginary coefficient parts using the equation and its conjugate. Conjugate matrix entries are present in the field by reality. The solved coefficients are disjoint among tests. Algebraic independence of all the free coefficient coordinates now forces the normalized entries to have transcendence degree at least the displayed number. This contradicts $m+l+k-6$ by the weak counting lemma when $0\in T$ and by the strict one otherwise.

Thus the asserted test system is uniformly injective on rank at most one by the difference criterion.

## Development record

The [size-seven pencil](seven.md) used a generic equivariant *kernel*. The complementary approach developed here chooses generic equivariant tests instead. Concentrating the exceptional short positive-band test at a power of two makes an equality case of the signed sumset count impossible. Yang and Wang's circle-normalization argument supplies relevant precedent. The signed-band choice, chain bounds and strict equality analysis were developed in this project. The degree parity rule relies on prior work. The signed-band proof of the upper bound works independently of the degree calculation.

## Formal version

The [paper section](bands.tex) follows [RA17.Bands](../lean/RA17/Bands.lean).
Reversing columns converts the offsets here into sums of zero-based row and column labels. After passing from tests on the real form to complex equations, Lean uses two complex scalings to set entries on opposite bands to two fresh algebraically independent scalars. It imposes no conjugation hypothesis on the rescaled matrix. The resulting contradiction uses the algebraic matroid on the complex numbers, with independence over the rationals. The powers-of-two obstruction from prior work is outside this formal theorem.

An earlier [preprint by Minwook Kim](https://github.com/rkka02/phase-retrieval-4d-5/blob/c7a0b4532cc65ea14b5bff02cc4a3dd5ac94f97a/paper/main.tex) gives a related criterion in complex phase retrieval. The [literature note](literature.md) compares the different real forms and gives details of the priority search.
