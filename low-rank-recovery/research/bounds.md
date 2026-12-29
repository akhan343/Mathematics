# Conventional measurement bounds for RA-17

Comparison date 2026-12-29. The table below combines specified mathematical arguments for the **uniform, real, unrestricted** problem. In the historical “Real” column a bold number means that prior rules give matching endpoints. A range records the reach of those rules. The final two columns add the lower rule R and the upper rules SB, S7 and C3 developed in this project. A remaining gap says nothing about methods outside this comparison. The rows do not depend on the project's finite grid theorem.

This comparison uses **conventional deductions** alongside identified Lean results. In particular, the index and cohomology inputs remain outside Lean. The arithmetic uses unbounded Python integers. The [CSV](bounds.csv) retains the full degrees, a maximal Schur witness in every row, the active historical rules and the strengthened lower endpoints. The table and the CSV can be rebuilt from the RA-17 project root with Python 3.10 or later and its standard library.

```sh
python3 code/bounds.py --max-d 32 --write
python3 -B code/test_bounds.py
python3 code/bounds.py --pair 7 2
python3 code/bounds.py --max-d 64 --gaps
python3 -B code/seven.py
python3 -B code/bounds.py --corank-three
```

The table through 32 contains 256 pairs. Compared to the 20,000-partition table in the [prior ZIP, identified and checked here](literature.md), the upper endpoint decreases in 96 rows. The two bounds match for seven additional pairs. In $(d,r,\mu)$ notation they are $(6,1,19)$, $(10,1,35)$, $(10,3,83)$, $(18,1,67)$, $(22,7,419)$, $(22,9,467)$ and $(26,11,659)$. The first two are consequences of Holden's rank-one argument and Yang–Wang's construction. The others use the archived index argument and Yang–Wang. The 139 and 247 cases already appear in the archive. The lower endpoint increases in eleven rows even before R is applied, thanks to the full Schur calculation and the padded-space comparisons. At larger sizes, $(32,15)$ gives $1012$–$1014$ and $(64,31)$ gives $4083$–$4084$.

### Additional results

The [signed-band theorem](rankone.md) lowers the historical upper endpoint for rank one at $d=7,11,13,15,19,21,23,25,27,29,31$ through size 32. The [five-weight argument](seven.tex) gives a second proof in size seven and lowers the upper endpoint for $(7,2)$. Combining SB and S7 with R gives $19$–$23$ and $33$–$39$ in size seven. Through size 32 these rules shorten 20 intervals relative to the historical endpoints, including 12 upper improvements. The [additional corank-three argument](#a-four-weight-construction-for-corank-three) below lowers five more upper endpoints at $(9,3),(15,6),(17,7),(23,10),(25,11)$. None of these changes closes an interval.

In the CSV, `lower`, `upper`, `gap` and `exact` retain the historical values. With R use `lower_with_R`. With SB, S7 and their transfers use `upper_SB_S7`. With all additional upper rules use `upper_with_new`. The field `new_upper_rules` records the additional rules attaining this last number, including ties. The fields `gap_with_new` and `exact_with_new` compare `lower_with_R` with `upper_with_new`. The `--gaps` listing filters on this last comparison, printing $d,r$ followed by the historical endpoints and then the strengthened endpoints.

## Reading the rules

Write $k=2r$, $c=d-k$, $m_0=d^2-c^2$, $s=\lfloor c/2\rfloor$, and $v=\nu_2\Delta(d,c)$. For $c>0$ the degree is

$$
\Delta(d,c)=\prod_{i=0}^{c-1}\frac{(d+i)!\,i!}{(d-c+i)!\,(c+i)!}.
$$

For clarity, the complementary dimension is $M=d^2-\mu$. The CSV omits the degree and valuation for $c=0$. Each lower rule supplies a lower bound on $\mu$, each upper rule an upper bound. A plus sign between codes records a tie. No contributions are added together.

The [literature audit](literature.md) gives complete bibliographic details and provenance. Here H1 denotes [Holden's first submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra17-2026-09-12/writeup/RA17_exact_cases_and_bounds.tex), I denotes the unsigned *Index obstructions and exact corank-one cases for RA-17* in the [prior ZIP of the second submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/957c36750778d0414bdaab6ee0b92d6db7396253/references/holden-ra17-continuation-2026-09-13/prior/RA17_extended_partial_resolution.zip), and YW denotes [Yang and Wang, December 2026, v1](https://hexagonmath.org/pdf/2612.01101v1).

| Code | Mathematical input |
|:---|:---|
| B | At $k=d$ the difference set is the entire space. All $d^2$ entries are necessary and sufficient. |
| E | The first $k$ rows span a $dk$-dimensional space of matrices of rank at most $k$. |
| DET | At $c=1$, $d$ is odd. A two-dimensional kernel pencil contains a singular direction by the sign change of the determinant on a circle. |
| OD | Odd determinantal degree forces $m_0$ by conjugate pairing and approximation by transverse sections. See [Neri–Zullo, Proposition 3.11 and Remark 3.12](https://arxiv.org/pdf/2601.15464). For $P$ the least power of two at least $c$, $v=0$ exactly when $d\equiv\pm c\pmod{2P}$. This uses parity. Signed counts of real intersections are not substituted for the complex degree. |
| SW | H1's Stiefel–Whitney bound, equivalently YW Proposition 4.6 after transposition. Take $dk+\max\{ \lvert\lambda\rvert: \lambda\subseteq (c^k),\ s_\lambda(1^d)\text{ odd}\}$. The algorithm below uses every partition implicitly. |
| PE | H1's Pontryagin–Euler bound $dk+2rs+(r(s+(d\bmod2))\bmod2)$ for $s\ge1$. For odd $d$ the Euler class has twisted coefficients. |
| EU | H1's rank-one refinement for $s\ge1$ gives $3d-2$, plus one if $d$ is even and either $s$ is odd or $\binom{d+s-1}{s}$ is not a square. |
| C | For $c=2$, the upper bound $M\le 2\nu_2(d)+2$ from [Causin, Theorem 3.5](https://arxiv.org/pdf/0911.1810). |
| H1 | The four-dimensional unoriented Grassmannian obstruction in H1 excludes ten measurements. |
| I | For even $d$, I Theorem 1.1 gives $dk+2q_++(q_+\bmod2)$ with $q_+=\max(2rs-v/2,0)$. The code checks the original bit-sum against $v/2$ independently. |
| YW | For even $c$, YW Theorem 1.1 bounds $M$ by $U(d,c)=c^2+v$ when $d$ is even. For odd $d,c$ use YW Proposition 7.1(c), bounding $M$ by the smaller of $U(d-1,c+1)$ and $U(d+1,c+1)$. |
| P | Restrict the measurements to an embedded $(d-1)$-square block, obtaining $\mu(d,r)\ge\mu(d-1,r)$. |
| D | Delete one row and column throughout the kernel. Rank drops by at most two. For $r\ge2$, $\mu(d,r)\ge2d-1+\mu(d-1,r-1)$. See I, the proposition on propagation. |
| T | Monotonicity in rank gives $\mu(d,r)\ge\mu(d,r-1)$ for $r\ge2$. |
| Z$j$ | Pad the kernel with $j$ zero rows and columns, giving $\mu(d,r)\ge\mu(d+j,r)+d^2-(d+j)^2$. Apply direct prior bounds at the larger size. The construction A shows there is no improvement over E once $(c+j)^2\ge dc$. |
| A | The antidiagonal construction of H1 yields $m_0$. The first occupied antidiagonal has at least $k+1$ nonzero entries and supplies a triangular minor. |
| HR | The [Hurwitz–Radon construction as used in YW, Theorem 1.2](https://hexagonmath.org/pdf/2612.01101v1), gives $M\ge\max_{\lvert j\rvert<c}\rho(d+j)$ by padding or truncation. Here $\rho(2^{4b+a}u)=8b+2^a$ for $0\le a<4$ and odd $u$. |
| X | For $d\equiv4\pmod 8$, [Xu's size-four pencil](https://arxiv.org/pdf/1505.07204) and the octonion blocks in H1 give five kernel dimensions with rank at least $d-1$ away from zero. |
| Y | For even $d,c$ and $v>0$, YW Theorem 5.1 gives $M\ge c^2+1$ by real linear spaces. No size is inferred from the asymptotic odd/odd result. |
| R | The additional argument below applies for odd $d,c$ with $3\le c<d$. It is excluded from the prior-results columns. |
| SB | [`RA17.Bands.rank_one_gain`](../lean/RA17/Bands.lean) proves $\mu(d,1)\le4d-5$ when $d\ge2$ and $d-1$ is not a power of two. The code checks that $d-1$ has more than one set bit. This includes the Lean upper bounds 23 and 35 in sizes seven and ten. For even $d$ the count already follows from Y. |
| S7 | The [size-seven pencils](seven.tex) give $\mu(7,1)\le23$ and $\mu(7,2)\le39$. Both upper bounds have Lean proofs by other arguments, [`RA17.Bands.mu_seven`](../lean/RA17/Bands.lean) and [`RA17.Seven.mu_seven_two`](../lean/RA17/Seven.lean). The [finite incidence checks](../code/seven.py) verify the separate conventional approach. |
| -b, -f | The suffixes on SB and S7 denote block extension and reflection, respectively. Their exact hypotheses are given below. |
| C3 | For $c=3$, $d\ge7$ and $d\equiv\pm1\bmod8$, the conventional proof below gives $\mu(d,(d-3)/2)\le d^2-10$. Its finite check is in [bounds.py](../code/bounds.py). The [projection proof](corank.tex) establishes the same bound in [Lean](../lean/RA17/C3.lean), including the [block permutations](../lean/RA17/C3/Words.lean). |

### Transport of the additional upper bounds

For the fixed corank parameter $c$, each initial result gives $p=c^2+1$ kernel dimensions at size $a$. For SB use $a=c+2$ when $c+1$ is not a power of two. For S7 use $a=7$ and $c=3$ or $5$. Restricting to $p$ parameters if necessary, every nonzero direction has nullity at most $c-1$. The following rules give the same guarantee in size $d$ and hence the upper endpoint $d^2-p$.

* For $d>a$ and $\rho(d-a)\ge p$, add a diagonal block given by an order-$(d-a)$ orthogonal design in the same $p$ variables. The new block has nullity zero off the origin. See [`RA17.Four.attained_add`](../lean/RA17/Four.lean).
* For $d+a\ge ap$ and $\rho(d+a)\ge p$, reflect across an order-$(d+a)$ design. The target size automatically satisfies $c\le d$. See [`RA17.Reflection.reflection`](../lean/RA17/Six/Reflection.lean) and its [linear-algebra proof](../code/examples/reflection.tex).

The [design constructions](clifford.md), transfer implications and seed upper bounds are formalized. The table evaluates the implications in Python. For example, from $a=7,c=3,p=10$, the first rule works for $d=32j+7$ when $j\ge1$. The second works for $d=32j-7$ when $j\ge3$. The threshold excludes $j=1,2$ in the latter application. The C3 argument covers those two sizes separately. Through size 32 the only new transfer entries are ties in sizes 12, 20 and 28, obtained from $a=4$. Simple padding or cropping by $l>0$ raises the guaranteed corank parameter to $c+l$, where $p\le(c+l)^2$ gives no improvement on A.

## Computing the full mod-two bound with binary row elimination

This is an algorithmic way to evaluate the criterion in H1. The Schur and Jacobi–Trudi identities are as in YW §2. Let $h_t=\binom{d+t-1}{t}$ for $t\ge0$ and $h_t=0$ otherwise. Form a binary matrix with rows $0\le a<d$, columns $1\le j\le k$, and entries $h_{a-k+j}\bmod2$. The nonnegative indices $t$ giving 1 are exactly those with $t$ and $d-1$ having disjoint binary supports, by the factorial valuation formula.

Selecting $k$ distinct rows in order $a_1>\cdots>a_k$ is equivalent to choosing a partition $\lambda_i=a_i-k+i$ in the $k$ by $c$ rectangle. Jacobi–Trudi identifies its minor with $s_\lambda(1^d)$ modulo two. The $k$ smallest row indices give a unit triangular matrix when listed in descending order. Thus the full matrix has rank $k$.

Read rows in descending order and accept each row precisely when it increases the rank. For every suffix of row labels $a\ge b$, the number accepted there equals the rank of all the rows in that suffix. No independent set can exceed this count. Summing over $b=1,\ldots,d-1$ proves maximality of the accepted sum of labels, hence of $\lvert\lambda\rvert=\sum_i a_i-k(k-1)/2$. The algorithm uses at most $dk$ pivot reductions on $k$-bit vectors. It has no partition cutoff. A separate hook-content computation checks that the selected Schur number is odd. The test suite also checks the maximum against exhaustive Weyl dimensions through $d=11$, including every intermediate rank.

## Additional conventional deduction R for odd sizes

This section combines a column restriction, the index calculation in YW and the half-spin obstruction in I. It is presented separately to distinguish it from published statements and from the Lean results. No priority claim is made.

**Claim.** Let $d,c$ be odd, $3\le c<d$, and let $U=U(d,c-1)=c^2-1+v$ by YW Theorem 1.1. Then

$$
 M(d,c) \le d+U-((U/2)\bmod2).
$$

**Proof.** For a candidate space $W$ and a fixed nonzero vector $e$, the subspace $W_0=\{A\in W:Ae=0\}$ has dimension at least $\dim W-d$. Its restrictions to $e^\perp$ have the same ranks. A nonzero restriction has nullity at most $c-2$. Over $G=\operatorname{Gr}_{c-1}(\mathbb R^{d-1})$ with tautological bundle $S$, any basis of $W_0$ therefore gives pointwise independent real sections of $dS^*$. Append a zero output coordinate, obtaining independent sections of the underlying real bundle of
$E=\operatorname{Hom}_{\mathbb R}(S,\mathbb C^{(d+1)/2})$.

These are precisely the Grassmannian and the complex bundle in YW §3 with matrix size $d$ and even parameter $c-1$. In particular, the underlying real rank is $N=(d+1)(c-1)$, divisible by four. By YW Lemma 3.5 and Proposition 3.10 with equation (3.10), $G$ has a $\operatorname{Spin}^c$ Dirac index and the index of $\Lambda^*E$ has exact 2-adic valuation $U/2$. The divisibility in YW Lemma 3.4 gives $\dim W_0\le U$. This application only needs the independent sections just produced.

Suppose $U/2$ is odd and equality holds. The complementary real bundle $F$ has rank $N-U\equiv2\pmod4$. It is orientable with a $\operatorname{Spin}^c$ structure induced from the complex bundle $E$ by splitting off the framed $U$-plane. Its spinor bundle is graded as $\Sigma^+F\oplus\Sigma^-F$. The total spinor for $E$ is $\Lambda^*E$ under the canonical complex $\operatorname{Spin}^c$ structure, and the trivial framed summand contributes $2^{U/2}$ to its multiplicity. Equivalently these multiplicities follow from the product of the spinor Chern characters. The rational Euler class of $F$ vanishes since $G$ has rational cohomology only in degrees divisible by four, by [He, Corollary 5.26](https://arxiv.org/pdf/1609.06243). As in I §3, the difference of the two half-spin Chern characters contains this Euler class as a factor. Their twisted indices agree and are integers. Therefore the index of $\Lambda^*E$ is divisible by $2^{U/2+1}$, contradicting its exact valuation. This proves the claim.

For $(d,r)=(7,2)$ the claim gives $U=10$ and $M(7,3)\le16$, hence $33\le\mu(7,2)\le40$. There is an independent check of the excluded dimension 17. Ten independent sections of $7S$ on $G=\operatorname{Gr}_2(\mathbb R^6)$ would have a rank-four complement $F_0$ with $p_2(F_0)=21p_1(S)^2$. On the oriented double cover, $p_1(S)^2$ is nonzero since $p_1(S)$ is the square of the hyperplane class of the smooth quadric of complex dimension four. The middle rational cohomology has dimension two and its invariant line is generated by $p_1(S)$. Its anti-invariant line is generated by $e(S^\perp)$, whose square is $p_1(S)^2$. These facts also follow from the oriented and unoriented presentations in [He, §§5–6](https://arxiv.org/pdf/1609.06243). As $w_1(F_0)=w_1(S)$ downstairs, its Euler class upstairs is anti-invariant. Writing $e(F_0)=a e(S^\perp)$ forces $a^2=21$ in $\mathbb Q$, an impossibility.

## A four-weight construction for corank three

**Claim C3.** For every $d\ge7$ with $d\equiv\pm1\bmod8$, there is a real ten-dimensional linear space of $d$-square matrices of minimum nonzero rank at least $d-2$. Consequently

$$
\mu\bigl(d,(d-3)/2\bigr)\le d^2-10 .
$$

This argument was developed in this project while studying propagation of the size-seven bounds. It uses the circle normalization of [Yang–Wang, §5](https://hexagonmath.org/pdf/2612.01101v1) and the incidence approach of [S7](seven.tex). The choice of weights, the boundary recurrence and the small exceptional patterns are presented here as a conventional proof with reproducible arithmetic, outside Lean. No claim of priority is made.

Together with OD this determines **when strict gain occurs at $c=3$**. The admissible orders are odd $d\ge5$. In residues $\pm3\bmod8$, OD forces the benchmark $d^2-9$. In residues $\pm1\bmod8$, C3 saves at least one measurement, with a second proof at $d=7$ from S7. These upper bounds alone leave the amount of the saving undecided.

### The pencil

Number rows and columns from $0$ to $d-1$. Use the real form of $\mathbb C^d$ fixed by conjugation followed by reversal. An array $A$ with $A_{d-1-i,d-1-j}=\overline{A_{ij}}$ acts on that real space. Complexification recovers the array, so its complex rank equals the rank of the resulting real operator.

Use four groups of parameters of weights $0,1,2,4$, respectively

$$
  (a,b)\in\mathbb R^2,\qquad (z,z')\in\mathbb C^2,\qquad
  w\in\mathbb C,\qquad y\in\mathbb C .
$$

On the diagonal take complex linear combinations of $a,b$, using real coefficients at the middle and the prescribed conjugation on the opposite half. At each position with positive $i-j$ in $\{1,2,4\}$ use a separate complex-linear form in the group of that weight. Fill the opposite positions by the conjugation rule, and put zero elsewhere. Choose all free real coefficient coordinates algebraically independent over $K=\mathbb Q(i)$, possible by adjoining one transcendental at a time to a countable field. The resulting pencil is real linear in ten real variables.

Fix a nonzero parameter. Write $S$ for the active weights, those with nonzero parameter group. In an active diagonal group every noncentral entry is nonzero since the two real coefficient rows of its real and imaginary parts are independent. On an active weight-one band at most one entry vanishes, since any two coefficient rows are independent over $\mathbb C$. Each active weight two or four has no zeros on its band. Thus when $4\notin S$ we have rank at least $d-2$. Indeed a diagonal alone gives at least $d-1$, and the largest positive active offset has at least $d-2$ nonzero positions giving a triangular minor.

For $S=\{4\}$ decompose indices by residue modulo four. Each path has nonzero weights in both directions between consecutive vertices. A path of even order has nonzero determinant by the unique adjacent pairing, and a path of odd order loses at most one rank by dropping an endpoint. Exactly one path has odd order since $d\equiv\pm1\bmod8$.

### Degrees of freedom on mixed supports

Assume $4\in S$ and $|S|\ge2$. Put $D=2|S|+2\mathbf 1_{1\in S}$ and let $L$ count the slots $(i,j)$ with $|i-j|\in S$, including slots where an entry happens to vanish. By scaling and conjugating by the diagonal with entries $\exp(i(j-(d-1)/2)\theta)$ we may set $y=1$. This leaves $D-2$ real parameters. Exactly as in S7, the $L$ entries of the normalized array satisfy

$$
\operatorname{trdeg}_K K(A)\ \ge\ L-(D-2).
\tag{1}
$$

Indeed, in each group choose one nonzero parameter coordinate. With the normalized parameters known, the entry and its reversed conjugate recover the real and imaginary parts of its corresponding coefficient given all other coefficients in that slot. At the central diagonal slot just one real coefficient is recovered. These choices recover $L$ distinct independent coefficient coordinates from the entries, the normalized parameters and the remaining coefficients. This proves (1), also when some slots vanish.

On $S=\{0,4\}$ the four residue blocks are tridiagonal with all off-diagonal entries nonzero. Each has nullity at most one by solving consecutively from its first coordinate. Nullity at least three forces three blocks singular. Each determinant is a nonzero polynomial in that block's slots, as witnessed by the diagonal monomial. The disjoint slot sets give transcendence degree at most $L-3$, contradicting (1).

### The boundary recurrence

There are six remaining mixed supports. Suppose the nullity is at least three. Take a three-dimensional complex subspace of the kernel spanned by three vectors from the real form. Arrange them as columns of $V$ and denote its rows by $v_j\in\mathbb C^3$. They satisfy $v_{d-1-j}=\overline{v_j}$. Either the first four or the last four rows determine the entire array $V$ via $AV=0$, using the nonzero outer bands to solve for the next row. Thus the first four rows span dimension three, as do the last four. Let $T\subseteq\{0,1,2,3\}$ be the support of the unique relation up to scale on the first four, and put $t=|T|$. The corresponding relation on the last four has the same support size by reversal.

Now change basis in the three-plane to put three independent rows among the last four into identity form. The fourth row has only $t-1$ nonzero coordinates. All row ranks and relation supports persist under this change. From these $t-1$ coordinates and the entries of $A$ in rows $i\ge4$, solve for all earlier $v_j$ in descending order, using the coefficient in position $(i,i-4)$. In rows $0\le i<4$ write

$$
 B_i=\{j:A_{ij}\ne0\},\qquad
 r_i=\dim\langle v_j:j\in B_i\rangle .
$$

Each such row of $A$ is subject to $r_i$ independent linear equations on its nonzero entries once $V$ is known. If $e$ of the $L$ slots vanish, this shows

$$
 L-\operatorname{trdeg}_K K(A)\ \ge\ e+\sum_{i=0}^3 r_i+1-t .
\tag{2}
$$

For $d\ge9$ the first four rows do not contain the middle diagonal slot. Their supports are determined by $S$ except possibly for one missing slot of absolute offset one. In fact the only possible pair of such zeros is exchanged by reversal, and $d\ge9$ puts at most one of the pair in these four rows. A missing slot therefore gives $e\ge2$. For $d=7$ include both members of each possible pair $(i,i-1),(6-i,7-i)$ for $1\le i\le6$ when weight one is active. Also allow the middle slot $(3,3)$ to vanish when weight zero is active.

Put $n=\min(d,8)$. To bound $r_i$, consider the relations among $v_0,\ldots,v_{n-1}$. They form a space of dimension $n-3$. Its basis consists of the first $n-4$ row equations of $AV=0$ and the relation of support $T$. Independence follows by the successive rightmost pivots at $4,\ldots,n-1$. Write $H$ for the resulting $(n-3)$-by-$n$ matrix. Projecting the relation space onto columns outside $B_i$ gives

$$
 r_i=|B_i|-(n-3)+\operatorname{rank} H_{*, B_i^c}.
\tag{3}
$$

In fact $|B_i|-r_i$ is the dimension of the kernel of that projection.

The [integer check](../code/bounds.py) bounds each rank on the right of (3) by a triangular minor. Choose any nonempty row of the restricted pattern, pivot in that row, and remove all its nonzero columns before choosing the next row. This guarantees zeros above the diagonal. Take the maximum length over the choices. Enumerate the fifteen nonempty $T$ for each support and missing-slot pattern. At $n=8$ use $e=0$ as a lower estimate with no missing boundary slot and $e=2$ with one. At $n=7$ count all missing slots. The table gives minima for the right side of (2), grouped by whether the enumeration records missing slots.

| $S$ | No missing slots, either width | With missing slots, $n=7$ | With missing slots, $n=8$ | Required $D-1$ |
|:---|---:|---:|---:|---:|
| 24 | 3 | — | — | 3 |
| 024 | 5 | 6 | — | 5 |
| 14 | 4 | 4 | 4 | 5 |
| 014 | 7 | 7 | 8 | 7 |
| 124 | 7 | 8 | 8 | 7 |
| 0124 | 9 | 10 | 9 | 9 |

Run `python3 -B code/bounds.py --corank-three` for all 45 patterns of width seven and 34 of width eight. The target $D-1$ contradicts (1). Only seven of the $79\cdot15=1185$ checks fall short. All seven give four instead of five at $S=\{1,4\}$.

* At either width a missing slot at $(0,1)$ with $T$ full is handled by applying (2) to the transpose, where the missing slot at $(1,0)$ and its reversed partner give a successful check for every $T$. Similarly in size seven the missing pair $(3,2),(3,4)$ with $T$ full transposes to the successful pair $(2,3),(4,3)$.
* The four remaining exceptions have no missing boundary slot, at either width with $T=\{1\}$ or $T=\{0,1,2,3\}$. If any slot vanishes elsewhere, adding its cost to (2) suffices.

### One extra constraint at row five

In the remaining two cases all slots are nonzero. Both relation supports imply $v_3\notin\langle v_1\rangle$. For the singleton support $v_1=0$ and $v_3\ne0$, while for full support every three of the first four rows are independent. Row zero of $AV=0$ implies $\langle v_4\rangle=\langle v_1\rangle$. Row two involves $v_1,v_3,v_6$ with nonzero coefficients, so $v_6\notin\langle v_4\rangle$.

When reconstructing $V$ backwards, just before using row five, all $v_j$ with $j\ge2$ are already known from the last four rows of $V$ and the entries of $A$ in rows $i\ge6$. Reduce row five modulo $\langle v_4\rangle$. The terms at columns one and four disappear, giving

$$
 A_{5,6}v_6+A_{5,9}v_9\equiv 0\pmod{\langle v_4\rangle},
$$

where the second term is absent for $d=7,9$. In those sizes this is impossible. Otherwise the equation determines $A_{5,6}$ from $A_{5,9}$ and the already reconstructed vectors because $v_6$ has nonzero class. This saves one further scalar in the count (2) before reconstructing $v_1$. The bound thus rises from four to five as required.

Every nonzero parameter now gives rank at least $d-2$. In particular the real pencil is injective. Its ten-dimensional image can be used as the kernel of $d^2-10$ linear measurements, proving C3.

<!-- generated bounds below -->

## All admissible pairs through $d=32$

Of 256 pairs, 79 have matching endpoints, 0 have an interval of width one, and 177 have wider intervals. R improves 9 lower endpoints.

SB and S7, including their transfers, lower 12 upper endpoints. C3 lowers 5 more, giving 17 upper improvements. Together with R these shorten 25 intervals and produce 0 new matches, giving 79 matches in total.

In the last two columns a blank retains the corresponding endpoint from Real. The upper column also records ties when an additional construction reaches the prior endpoint.

| $d$ | $r$ | $c$ | $v$ | Complex | Real | Lower rules | Upper rules | Lower with R | Upper with new results |
|---:|---:|---:|---:|---:|:---|:---|:---|---:|:---|
| 2 | 1 | 0 |  | 4 | **4** | B | B |  |  |
| 3 | 1 | 1 | 0 | 8 | **8** | SW+OD+DET | A+HR |  |  |
| 4 | 1 | 2 | 2 | 12 | **11** | PE+EU+I+H1 | X+Y |  | 11 (SB) |
| 4 | 2 | 0 |  | 16 | **16** | B | B |  |  |
| 5 | 1 | 3 | 0 | 16 | **16** | SW+OD | A |  |  |
| 5 | 2 | 1 | 0 | 24 | **24** | SW+OD+DET | A+HR |  |  |
| 6 | 1 | 4 | 2 | 20 | **19** | I | Y |  | 19 (SB) |
| 6 | 2 | 2 | 0 | 32 | **32** | SW+OD+YW+I+C | A |  |  |
| 6 | 3 | 0 |  | 36 | **36** | B | B |  |  |
| 7 | 1 | 5 | 2 | 24 | 19–24 | PE+EU+P | A |  | 23 (SB+S7) |
| 7 | 2 | 3 | 2 | 40 | 32–40 | SW+PE+P+D | A | 33 | 39 (S7+C3) |
| 7 | 3 | 1 | 0 | 48 | **48** | SW+OD+DET | A+HR |  |  |
| 8 | 1 | 6 | 4 | 28 | 24–27 | YW+I | Y |  | 27 (SB) |
| 8 | 2 | 4 | 4 | 48 | 44–47 | YW+I | Y |  |  |
| 8 | 3 | 2 | 4 | 60 | **56** | YW+I+C | HR |  |  |
| 8 | 4 | 0 |  | 64 | **64** | B | B |  |  |
| 9 | 1 | 7 | 0 | 32 | **32** | SW+OD | A |  |  |
| 9 | 2 | 5 | 2 | 56 | 48–56 | SW | A |  |  |
| 9 | 3 | 3 | 2 | 72 | 64–72 | SW+Z1 | A |  | 71 (C3) |
| 9 | 4 | 1 | 0 | 80 | **80** | SW+OD+DET | A+HR |  |  |
| 10 | 1 | 8 | 2 | 36 | **35** | I | Y |  | 35 (SB) |
| 10 | 2 | 6 | 0 | 64 | **64** | SW+OD+YW+I | A |  |  |
| 10 | 3 | 4 | 2 | 84 | **83** | I | Y |  |  |
| 10 | 4 | 2 | 0 | 96 | **96** | SW+OD+YW+I+C | A |  |  |
| 10 | 5 | 0 |  | 100 | **100** | B | B |  |  |
| 11 | 1 | 9 | 2 | 40 | 35–40 | P | A |  | 39 (SB) |
| 11 | 2 | 7 | 2 | 72 | 64–72 | SW+P | A |  |  |
| 11 | 3 | 5 | 0 | 96 | **96** | SW+OD | A |  |  |
| 11 | 4 | 3 | 0 | 112 | **112** | SW+OD | A |  |  |
| 11 | 5 | 1 | 0 | 120 | **120** | SW+OD+DET | A+HR |  |  |
| 12 | 1 | 10 | 4 | 44 | 40–43 | YW+I | Y |  | 43 (SB) |
| 12 | 2 | 8 | 4 | 80 | 76–79 | YW+I | Y |  |  |
| 12 | 3 | 6 | 4 | 108 | 104–107 | YW+I | Y |  |  |
| 12 | 4 | 4 | 0 | 128 | **128** | SW+OD+YW+I | A |  |  |
| 12 | 5 | 2 | 2 | 140 | **139** | I | X+Y |  | 139 (SB-b) |
| 12 | 6 | 0 |  | 144 | **144** | B | B |  |  |
| 13 | 1 | 11 | 2 | 48 | 40–48 | P | A |  | 47 (SB) |
| 13 | 2 | 9 | 4 | 88 | 76–88 | P | A |  |  |
| 13 | 3 | 7 | 4 | 120 | 104–120 | P | A |  |  |
| 13 | 4 | 5 | 2 | 144 | 129–144 | YW+D+Z1 | A | 131 |  |
| 13 | 5 | 3 | 0 | 160 | **160** | SW+OD | A |  |  |
| 13 | 6 | 1 | 0 | 168 | **168** | SW+OD+DET | A+HR |  |  |
| 14 | 1 | 12 | 4 | 52 | 48–51 | YW+I | Y |  | 51 (SB) |
| 14 | 2 | 10 | 4 | 96 | 92–95 | YW+I | Y |  |  |
| 14 | 3 | 8 | 6 | 132 | 127–131 | I | Y |  |  |
| 14 | 4 | 6 | 4 | 160 | 156–159 | YW+I | Y |  |  |
| 14 | 5 | 4 | 4 | 180 | 176–179 | YW+I | Y |  |  |
| 14 | 6 | 2 | 0 | 192 | **192** | SW+OD+YW+I+C | A |  |  |
| 14 | 7 | 0 |  | 196 | **196** | B | B |  |  |
| 15 | 1 | 13 | 4 | 56 | 48–56 | P | A |  | 55 (SB) |
| 15 | 2 | 11 | 6 | 104 | 92–104 | P | A |  |  |
| 15 | 3 | 9 | 6 | 144 | 127–144 | P | A |  |  |
| 15 | 4 | 7 | 6 | 176 | 156–176 | P+D | A | 157 |  |
| 15 | 5 | 5 | 6 | 200 | 185–200 | YW+D | A |  |  |
| 15 | 6 | 3 | 4 | 216 | 205–216 | YW+D | A+HR |  | 215 (C3) |
| 15 | 7 | 1 | 0 | 224 | **224** | SW+OD+DET | A+HR |  |  |
| 16 | 1 | 14 | 6 | 60 | 55–59 | I | Y |  | 59 (SB) |
| 16 | 2 | 12 | 8 | 112 | 104–111 | YW+I | Y |  |  |
| 16 | 3 | 10 | 10 | 156 | 147–155 | I | Y |  |  |
| 16 | 4 | 8 | 8 | 192 | 184–191 | YW+I | Y |  |  |
| 16 | 5 | 6 | 10 | 220 | 211–219 | I | Y |  |  |
| 16 | 6 | 4 | 8 | 240 | 232–239 | YW+I | Y |  |  |
| 16 | 7 | 2 | 6 | 252 | **247** | I | HR |  |  |
| 16 | 8 | 0 |  | 256 | **256** | B | B |  |  |
| 17 | 1 | 15 | 0 | 64 | **64** | SW+OD | A |  |  |
| 17 | 2 | 13 | 4 | 120 | 104–120 | P | A |  |  |
| 17 | 3 | 11 | 6 | 168 | 147–168 | P | A |  |  |
| 17 | 4 | 9 | 6 | 208 | 185–208 | YW+Z1 | A | 187 |  |
| 17 | 5 | 7 | 6 | 240 | 220–240 | Z1 | A |  |  |
| 17 | 6 | 5 | 6 | 264 | 249–264 | YW+Z1 | A |  |  |
| 17 | 7 | 3 | 4 | 280 | 269–280 | YW+Z1 | A+HR |  | 279 (C3) |
| 17 | 8 | 1 | 0 | 288 | **288** | SW+OD+DET | A+HR |  |  |
| 18 | 1 | 16 | 2 | 68 | **67** | I | Y |  | 67 (SB) |
| 18 | 2 | 14 | 0 | 128 | **128** | SW+OD+YW+I | A |  |  |
| 18 | 3 | 12 | 4 | 180 | 176–179 | YW+I | Y |  |  |
| 18 | 4 | 10 | 4 | 224 | 220–223 | YW+I | Y |  |  |
| 18 | 5 | 8 | 6 | 260 | 255–259 | I | Y |  |  |
| 18 | 6 | 6 | 4 | 288 | 284–287 | YW+I | Y |  |  |
| 18 | 7 | 4 | 4 | 308 | 304–307 | YW+I | Y |  |  |
| 18 | 8 | 2 | 0 | 320 | **320** | SW+OD+YW+I+C | A |  |  |
| 18 | 9 | 0 |  | 324 | **324** | B | B |  |  |
| 19 | 1 | 17 | 2 | 72 | 67–72 | P | A |  | 71 (SB) |
| 19 | 2 | 15 | 2 | 136 | 128–136 | SW+P | A |  |  |
| 19 | 3 | 13 | 0 | 192 | **192** | SW+OD | A |  |  |
| 19 | 4 | 11 | 2 | 240 | 224–240 | SW | A |  |  |
| 19 | 5 | 9 | 4 | 280 | 257–280 | YW+D+Z1 | A | 258 |  |
| 19 | 6 | 7 | 4 | 312 | 293–312 | YW+Z1 | A |  |  |
| 19 | 7 | 5 | 2 | 336 | 321–336 | YW+D+Z1 | A |  |  |
| 19 | 8 | 3 | 0 | 352 | **352** | SW+OD | A |  |  |
| 19 | 9 | 1 | 0 | 360 | **360** | SW+OD+DET | A+HR |  |  |
| 20 | 1 | 18 | 4 | 76 | 72–75 | YW+I | Y |  | 75 (SB) |
| 20 | 2 | 16 | 4 | 144 | 140–143 | YW+I | Y |  |  |
| 20 | 3 | 14 | 4 | 204 | 200–203 | YW+I | Y |  |  |
| 20 | 4 | 12 | 0 | 256 | **256** | SW+OD+YW+I | A |  |  |
| 20 | 5 | 10 | 4 | 300 | 296–299 | YW+I | Y |  |  |
| 20 | 6 | 8 | 4 | 336 | 332–335 | YW+I | Y |  |  |
| 20 | 7 | 6 | 4 | 364 | 360–363 | YW+I | Y |  |  |
| 20 | 8 | 4 | 0 | 384 | **384** | SW+OD+YW+I | A |  |  |
| 20 | 9 | 2 | 2 | 396 | **395** | I | X+Y |  | 395 (SB-b+SB-f) |
| 20 | 10 | 0 |  | 400 | **400** | B | B |  |  |
| 21 | 1 | 19 | 2 | 80 | 72–80 | P | A |  | 79 (SB) |
| 21 | 2 | 17 | 4 | 152 | 140–152 | P | A |  |  |
| 21 | 3 | 15 | 4 | 216 | 200–216 | P | A |  |  |
| 21 | 4 | 13 | 2 | 272 | 256–272 | SW+P | A |  |  |
| 21 | 5 | 11 | 0 | 320 | **320** | SW+OD | A |  |  |
| 21 | 6 | 9 | 2 | 360 | 352–360 | SW | A |  |  |
| 21 | 7 | 7 | 2 | 392 | 384–392 | SW | A |  |  |
| 21 | 8 | 5 | 0 | 416 | **416** | SW+OD | A |  |  |
| 21 | 9 | 3 | 0 | 432 | **432** | SW+OD | A |  |  |
| 21 | 10 | 1 | 0 | 440 | **440** | SW+OD+DET | A+HR |  |  |
| 22 | 1 | 20 | 4 | 84 | 80–83 | YW+I | Y |  | 83 (SB) |
| 22 | 2 | 18 | 4 | 160 | 156–159 | YW+I | Y |  |  |
| 22 | 3 | 16 | 6 | 228 | 223–227 | I | Y |  |  |
| 22 | 4 | 14 | 4 | 288 | 284–287 | YW+I | Y |  |  |
| 22 | 5 | 12 | 4 | 340 | 336–339 | YW+I | Y |  |  |
| 22 | 6 | 10 | 0 | 384 | **384** | SW+OD+YW+I | A |  |  |
| 22 | 7 | 8 | 2 | 420 | **419** | I | Y |  |  |
| 22 | 8 | 6 | 0 | 448 | **448** | SW+OD+YW+I | A |  |  |
| 22 | 9 | 4 | 2 | 468 | **467** | I | Y |  |  |
| 22 | 10 | 2 | 0 | 480 | **480** | SW+OD+YW+I+C | A |  |  |
| 22 | 11 | 0 |  | 484 | **484** | B | B |  |  |
| 23 | 1 | 21 | 4 | 88 | 80–88 | P | A |  | 87 (SB) |
| 23 | 2 | 19 | 6 | 168 | 156–168 | P | A |  |  |
| 23 | 3 | 17 | 6 | 240 | 223–240 | P | A |  |  |
| 23 | 4 | 15 | 6 | 304 | 284–304 | P | A |  |  |
| 23 | 5 | 13 | 6 | 360 | 336–360 | P | A |  |  |
| 23 | 6 | 11 | 4 | 408 | 384–408 | SW+P | A |  |  |
| 23 | 7 | 9 | 0 | 448 | **448** | SW+OD | A |  |  |
| 23 | 8 | 7 | 0 | 480 | **480** | SW+OD | A |  |  |
| 23 | 9 | 5 | 2 | 504 | 496–504 | SW | A |  |  |
| 23 | 10 | 3 | 2 | 520 | 512–520 | SW+D | A |  | 519 (C3) |
| 23 | 11 | 1 | 0 | 528 | **528** | SW+OD+DET | A+HR |  |  |
| 24 | 1 | 22 | 6 | 92 | 87–91 | I | Y |  | 91 (SB) |
| 24 | 2 | 20 | 8 | 176 | 168–175 | YW+I | Y |  |  |
| 24 | 3 | 18 | 10 | 252 | 243–251 | I | Y |  |  |
| 24 | 4 | 16 | 8 | 320 | 312–319 | YW+I | Y |  |  |
| 24 | 5 | 14 | 10 | 380 | 371–379 | I | Y |  |  |
| 24 | 6 | 12 | 8 | 432 | 424–431 | YW+I | Y |  |  |
| 24 | 7 | 10 | 6 | 476 | 471–475 | I | Y |  |  |
| 24 | 8 | 8 | 0 | 512 | **512** | SW+OD+YW+I | A |  |  |
| 24 | 9 | 6 | 4 | 540 | 536–539 | YW+I | Y |  |  |
| 24 | 10 | 4 | 4 | 560 | 556–559 | YW+I | Y |  |  |
| 24 | 11 | 2 | 4 | 572 | **568** | YW+I+C | HR |  |  |
| 24 | 12 | 0 |  | 576 | **576** | B | B |  |  |
| 25 | 1 | 23 | 2 | 96 | 87–96 | P | A |  | 95 (SB) |
| 25 | 2 | 21 | 6 | 184 | 168–184 | P | A |  |  |
| 25 | 3 | 19 | 8 | 264 | 243–264 | P | A |  |  |
| 25 | 4 | 17 | 8 | 336 | 312–336 | P | A |  |  |
| 25 | 5 | 15 | 8 | 400 | 371–400 | P | A |  |  |
| 25 | 6 | 13 | 8 | 456 | 424–456 | P | A |  |  |
| 25 | 7 | 11 | 6 | 504 | 473–504 | YW+D+Z1 | A | 475 |  |
| 25 | 8 | 9 | 2 | 544 | 521–544 | YW+Z1 | A |  |  |
| 25 | 9 | 7 | 0 | 576 | **576** | SW+OD | A |  |  |
| 25 | 10 | 5 | 2 | 600 | 592–600 | SW | A |  |  |
| 25 | 11 | 3 | 2 | 616 | 608–616 | SW+Z1 | A |  | 615 (C3) |
| 25 | 12 | 1 | 0 | 624 | **624** | SW+OD+DET | A+HR |  |  |
| 26 | 1 | 24 | 4 | 100 | 96–99 | YW+I | Y |  | 99 (SB) |
| 26 | 2 | 22 | 4 | 192 | 188–191 | YW+I | Y |  |  |
| 26 | 3 | 20 | 8 | 276 | 268–275 | YW+I | Y |  |  |
| 26 | 4 | 18 | 8 | 352 | 344–351 | YW+I | Y |  |  |
| 26 | 5 | 16 | 10 | 420 | 411–419 | I | Y |  |  |
| 26 | 6 | 14 | 8 | 480 | 472–479 | YW+I | Y |  |  |
| 26 | 7 | 12 | 8 | 532 | 524–531 | YW+I | Y |  |  |
| 26 | 8 | 10 | 4 | 576 | 572–575 | YW+I | Y |  |  |
| 26 | 9 | 8 | 4 | 612 | 608–611 | YW+I | Y |  |  |
| 26 | 10 | 6 | 0 | 640 | **640** | SW+OD+YW+I | A |  |  |
| 26 | 11 | 4 | 2 | 660 | **659** | I | Y |  |  |
| 26 | 12 | 2 | 0 | 672 | **672** | SW+OD+YW+I+C | A |  |  |
| 26 | 13 | 0 |  | 676 | **676** | B | B |  |  |
| 27 | 1 | 25 | 4 | 104 | 96–104 | P | A |  | 103 (SB) |
| 27 | 2 | 23 | 6 | 200 | 188–200 | P | A |  |  |
| 27 | 3 | 21 | 6 | 288 | 268–288 | P | A |  |  |
| 27 | 4 | 19 | 8 | 368 | 344–368 | P | A |  |  |
| 27 | 5 | 17 | 10 | 440 | 411–440 | P | A |  |  |
| 27 | 6 | 15 | 10 | 504 | 472–504 | P | A |  |  |
| 27 | 7 | 13 | 8 | 560 | 525–560 | YW+D | A | 526 |  |
| 27 | 8 | 11 | 6 | 608 | 577–608 | YW+D+Z1 | A |  |  |
| 27 | 9 | 9 | 6 | 648 | 625–648 | YW+D | A |  |  |
| 27 | 10 | 7 | 4 | 680 | 661–680 | YW+D | A |  |  |
| 27 | 11 | 5 | 0 | 704 | **704** | SW+OD | A |  |  |
| 27 | 12 | 3 | 0 | 720 | **720** | SW+OD | A |  |  |
| 27 | 13 | 1 | 0 | 728 | **728** | SW+OD+DET | A+HR |  |  |
| 28 | 1 | 26 | 6 | 108 | 103–107 | I | Y |  | 107 (SB) |
| 28 | 2 | 24 | 8 | 208 | 200–207 | YW+I | Y |  |  |
| 28 | 3 | 22 | 10 | 300 | 291–299 | I | Y |  |  |
| 28 | 4 | 20 | 8 | 384 | 376–383 | YW+I | Y |  |  |
| 28 | 5 | 18 | 12 | 460 | 448–459 | YW+I | Y |  |  |
| 28 | 6 | 16 | 12 | 528 | 516–527 | YW+I | Y |  |  |
| 28 | 7 | 14 | 12 | 588 | 576–587 | YW+I | Y |  |  |
| 28 | 8 | 12 | 8 | 640 | 632–639 | YW+I | Y |  |  |
| 28 | 9 | 10 | 10 | 684 | 675–683 | I | Y |  |  |
| 28 | 10 | 8 | 8 | 720 | 712–719 | YW+I | Y |  |  |
| 28 | 11 | 6 | 6 | 748 | 743–747 | I | Y |  |  |
| 28 | 12 | 4 | 0 | 768 | **768** | SW+OD+YW+I | A |  |  |
| 28 | 13 | 2 | 2 | 780 | **779** | I | X+Y |  | 779 (SB-b+SB-f) |
| 28 | 14 | 0 |  | 784 | **784** | B | B |  |  |
| 29 | 1 | 27 | 4 | 112 | 103–112 | P | A |  | 111 (SB) |
| 29 | 2 | 25 | 8 | 216 | 200–216 | P | A |  |  |
| 29 | 3 | 23 | 10 | 312 | 291–312 | P | A |  |  |
| 29 | 4 | 21 | 10 | 400 | 376–400 | P | A |  |  |
| 29 | 5 | 19 | 10 | 480 | 448–480 | P | A |  |  |
| 29 | 6 | 17 | 12 | 552 | 516–552 | P | A |  |  |
| 29 | 7 | 15 | 12 | 616 | 576–616 | P | A |  |  |
| 29 | 8 | 13 | 10 | 672 | 633–672 | YW+D+Z1 | A | 635 |  |
| 29 | 9 | 11 | 10 | 720 | 689–720 | YW+D | A |  |  |
| 29 | 10 | 9 | 10 | 760 | 732–760 | D | A |  |  |
| 29 | 11 | 7 | 8 | 792 | 769–792 | YW+D | A |  |  |
| 29 | 12 | 5 | 4 | 816 | 800–816 | D | A |  |  |
| 29 | 13 | 3 | 0 | 832 | **832** | SW+OD | A |  |  |
| 29 | 14 | 1 | 0 | 840 | **840** | SW+OD+DET | A+HR |  |  |
| 30 | 1 | 28 | 6 | 116 | 111–115 | I | Y |  | 115 (SB) |
| 30 | 2 | 26 | 8 | 224 | 216–223 | YW+I | Y |  |  |
| 30 | 3 | 24 | 12 | 324 | 312–323 | YW+I | Y |  |  |
| 30 | 4 | 22 | 12 | 416 | 404–415 | YW+I | Y |  |  |
| 30 | 5 | 20 | 14 | 500 | 487–499 | I | Y |  |  |
| 30 | 6 | 18 | 12 | 576 | 564–575 | YW+I | Y |  |  |
| 30 | 7 | 16 | 14 | 644 | 631–643 | I | Y |  |  |
| 30 | 8 | 14 | 12 | 704 | 692–703 | YW+I | Y |  |  |
| 30 | 9 | 12 | 14 | 756 | 743–755 | I | Y |  |  |
| 30 | 10 | 10 | 12 | 800 | 788–799 | YW+I | Y |  |  |
| 30 | 11 | 8 | 12 | 836 | 824–835 | YW+I | Y |  |  |
| 30 | 12 | 6 | 8 | 864 | 856–863 | YW+I | Y |  |  |
| 30 | 13 | 4 | 6 | 884 | 879–883 | I | Y |  |  |
| 30 | 14 | 2 | 0 | 896 | **896** | SW+OD+YW+I+C | A |  |  |
| 30 | 15 | 0 |  | 900 | **900** | B | B |  |  |
| 31 | 1 | 29 | 6 | 120 | 111–120 | P | A |  | 119 (SB) |
| 31 | 2 | 27 | 10 | 232 | 216–232 | P | A |  |  |
| 31 | 3 | 25 | 12 | 336 | 312–336 | P | A |  |  |
| 31 | 4 | 23 | 14 | 432 | 404–432 | P | A |  |  |
| 31 | 5 | 21 | 16 | 520 | 487–520 | P | A |  |  |
| 31 | 6 | 19 | 16 | 600 | 564–600 | P | A |  |  |
| 31 | 7 | 17 | 14 | 672 | 631–672 | P | A |  |  |
| 31 | 8 | 15 | 14 | 736 | 692–736 | P+D | A | 693 |  |
| 31 | 9 | 13 | 16 | 792 | 753–792 | YW+D | A |  |  |
| 31 | 10 | 11 | 16 | 840 | 804–840 | D | A |  |  |
| 31 | 11 | 9 | 14 | 880 | 849–880 | YW+D | A |  |  |
| 31 | 12 | 7 | 12 | 912 | 885–912 | YW+D | A |  |  |
| 31 | 13 | 5 | 10 | 936 | 917–936 | YW+D | A |  |  |
| 31 | 14 | 3 | 6 | 952 | 940–951 | D | HR |  | 951 (C3) |
| 31 | 15 | 1 | 0 | 960 | **960** | SW+OD+DET | A+HR |  |  |
| 32 | 1 | 30 | 8 | 124 | 116–123 | YW+I | Y |  | 123 (SB) |
| 32 | 2 | 28 | 12 | 240 | 228–239 | YW+I | Y |  |  |
| 32 | 3 | 26 | 16 | 348 | 332–347 | YW+I | Y |  |  |
| 32 | 4 | 24 | 16 | 448 | 432–447 | YW+I | Y |  |  |
| 32 | 5 | 22 | 20 | 540 | 520–539 | YW+I | Y |  |  |
| 32 | 6 | 20 | 20 | 624 | 604–623 | YW+I | Y |  |  |
| 32 | 7 | 18 | 20 | 700 | 680–699 | YW+I | Y |  |  |
| 32 | 8 | 16 | 16 | 768 | 752–767 | YW+I | Y |  |  |
| 32 | 9 | 14 | 20 | 828 | 808–827 | YW+I | Y |  |  |
| 32 | 10 | 12 | 20 | 880 | 860–879 | YW+I | Y |  |  |
| 32 | 11 | 10 | 20 | 924 | 904–923 | YW+I | Y |  |  |
| 32 | 12 | 8 | 16 | 960 | 944–959 | YW+I | Y |  |  |
| 32 | 13 | 6 | 16 | 988 | 972–987 | YW+I | Y |  |  |
| 32 | 14 | 4 | 12 | 1008 | 996–1007 | YW+I | Y |  |  |
| 32 | 15 | 2 | 8 | 1020 | 1012–1014 | YW+I+C | HR |  |  |
| 32 | 16 | 0 |  | 1024 | **1024** | B | B |  |  |
