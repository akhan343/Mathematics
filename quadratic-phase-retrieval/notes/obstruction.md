# A sharp obstruction for quotient constructions on cubics

This note describes an elementary proof found during the investigation. The scope is a restricted class of constructions. The proof applies uniformly to every real-linear quotient of the complex multiplication map on cubics and to every real hyperplane in those cubics. It imposes no transversality, genericity, root simplicity or complex-linearity condition on the quotient.

## Statements

Write $P_r=\mathbb C[z]_{\le r}$, viewed as a real space. Let $R:P_6\to\mathbb R^m$ be real-linear and $m\le11$. Let $F:P_3\times P_3\to\mathbb R$ be continuous, symmetric, odd in the first argument and satisfy $F(af,g)=F(f,ag)$ for every complex scalar $a$. Then there exist nonzero $f,g\in P_3$ with $R(fg)=F(f,g)=0$.

* Given any complex-linear $L$ on $P_3$, set $F(f,g)=\operatorname{Im}(L(f)L(g))$. If it vanishes, rescale $f,g$ by reciprocal nonzero complex scalars so that both $L$-values are real. When $L(f)\ne0$ take the first scalar to be $1/L(f)$. Otherwise take $L(g)$ if nonzero and 1 in the remaining case. Thus eleven quotient outputs fail on $H=\ker\operatorname{Im} L$. Every real hyperplane has this form, since for a real functional $h$ the complex-linear functional $L(f)=h(if)+ih(f)$ has imaginary part $h$. The converse transfer is useful. Every successful quotient on $H$ extends to all cubics by the single extra scalar $F$. This gives an upper bound of thirteen in that extended model using [Colbrook’s September 2026 construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/verification/verify_r7.py).
* Let $B$ be an arbitrary real symmetric bilinear form on all cubics. Then $F(f,g)=B(f,g)-B(if,ig)$ satisfies the hypotheses by real bilinearity and checking the scalar $i$. For the resulting pair, $B(f,g)=B(if,ig)$. The function $B(af,\bar a g)$ on the segment from $i$ to 1 has opposite endpoint values, and $a$ never vanishes there. Along this segment $R((af)(\bar a g))=|a|^2R(fg)=0$, so some nonzero pair kills all outputs. Hence even one arbitrary extra form after eleven quotient coordinates fails in real dimension eight.
* These statements establish sharp counts of twelve on real hyperplanes and thirteen on all cubics with at most one arbitrary extra form. In each statement the product quotient must account for the other coordinates. They leave the unrestricted problem open.

## Proof

Choose any real subspace $V\subseteq\ker R$ of dimension at least three, possible by rank-nullity. Work on its unit sphere $S$. Factor each $p\in S$ as $p=c\prod_{i=1}^6 \ell_i$, $\ell_i=a_i z+b_i$, with each pair $(a_i,b_i)$ of unit norm. A constant factor pads a root at infinity. Let $D$ be the full space of ordered such factorizations. It is compact. Represent the scalar by a unit pair $(u,v)$ with $up=v\prod\ell_i$, a closed condition by coefficient comparison. Since the polynomial and all factors are nonzero, $u,v\ne0$, so $c=v/u$ is continuous on this compact space. Every $p$ occurs by complex factorization. Any two choices differ by root permutation and rescaling, with the scalar adjusted accordingly.

Assume that the asserted pair does not exist. For each three-element subset $A\subseteq\{1,\ldots,6\}$, assign
$$
 e_A=\operatorname{sgn} F\left(c\prod_{i\in A}\ell_i,\prod_{j\notin A}\ell_j\right).
$$
The twenty signs are continuous on $D$, invariant under rescaling representatives, and relabel equivariantly. They satisfy $e_{A^c}=e_A$, and replacing $c$ by $-c$ reverses all signs. The sum of signs descends continuously to $S$ because the surjection from $D$ is closed. It vanishes by connectedness and oddness.

Put $d_{ij}=\sum_{A\ni i,j}e_A$ including $i=j$, and $V_i=\sum_jd_{ij}^2$. The value $V_i$ descends continuously from the compact marked space $D\times\{1,\ldots,6\}$ to the incidence of pairs $(p,\ell)$ with $\ell$ a unit linear factor of the binary sextic $p$. Indeed, if two markings specify the same factor, choose the matching permutation taking one marking to the other. Repeated roots cause no ambiguity. The fiber over each unit $\ell=az+b$ consists of the sphere in the real kernel of $p\mapsto p(-b/a)$ when $a\ne0$, or of the top coefficient functional when $a=0$. In either case the kernel has real codimension at most two, so every factor occurs. As the row energy is invariant under $p\mapsto-p$, it is constant on this sphere even in dimension one of the kernel. Compactness makes the resulting function on unit factors continuous, and these form a connected sphere. All six row energies must therefore be equal.

On the other hand,
$$
 \sum_i V_i=\sum_{A,B}e_A e_B |A\cap B|^2.
$$
Symmetrizing the right hand side under $B\leftrightarrow B^c$ and using
$$
 |A\cap B|^2+|A\cap B^c|^2=5+4[A=B]+4[A=B^c]
$$
gives $2\sum_i V_i=5(\sum_A e_A)^2+8\sum_A e_A^2=160$. This would make six equal integers sum to 80, a contradiction.

## Lean status

The compiled proof is in [Obstruction.lean](../lean/FR11/Obstruction.lean) and its four supporting modules. Principal declarations are `FR11.Sextic.split_obstruction`, `hyperplane_obstruction`, `hyperplane_transfer` and `extra_obstruction`. The maps in the Lean statement are defined on all polynomials, with degree constraints on the inputs. Restriction to bounded-degree spaces loses no generality, because an arbitrary map on them extends by truncation. Symmetric bilinear forms are stated on all polynomials and may likewise be extended by truncating both inputs. The proof of the zero theorem uses coefficientwise continuity on cubic families. It neither assumes complex projective topology nor relies on an unverified solver.

## Lower-bound context

[Wang and Xu](https://arxiv.org/abs/1605.08034), Theorems 2.1 and 5.1, supply the symmetric bilinear criterion and $m_{\mathbb R}(6)=10$. Restriction to six dimensions yields ten as a lower bound for dimension seven. A real $m$-output construction induces a smooth embedding of $\mathbb{RP}^{d-1}$ into the sphere $S^{m-1}$ by normalizing $B(x,x)$. Injectivity follows by positive rescaling, and if the differential kills a tangent vector $v$, then $B(x,v)$ is a real multiple of $B(x,x)$, so $v$ is parallel to $x$, hence zero. For $m>d$ the image misses some point and stereographic projection gives the Euclidean version. [Don Davis’s table](https://www.lehigh.edu/~dmd1/immtable), row 6, lists nonembedding into 8-space and embedding into 11-space. Neither entry rules out 10-space. This table alone cannot establish an unrestricted lower bound of twelve.

[Frick’s September 2026 preprint](https://arxiv.org/abs/2609.26723) treats positive definite measurements, including an upper bound $2r-2$ in even dimension $r\ge4$. [González and Landweber](https://doi.org/10.2140/agt.2009.9.473) discuss symmetric topological complexity, embedding dimension and biequivariant maps. None of these external results is a premise of the Lean obstruction above.

## All degrees via finite covers

There is a uniform extension of the obstruction. This argument uses elementary covering space theory. The division by six in the kernel-checked proof above is specific to cubics.

**Theorem.** Fix $n\ge1$ and write $P_j=\mathbb C[z]_{\le j}$. Suppose $R:P_{2n}\to\mathbb R^m$ is real-linear with $m\le4n-1$, and $F:P_n\times P_n\to\mathbb R$ is continuous, symmetric and odd in its first argument, with $F(af,g)=F(f,ag)$ for complex $a$. There are nonzero $f,g\in P_n$ with $R(fg)=F(f,g)=0$. Consequently, on a real hyperplane of $P_n$ pure quotient measurements need at least $4n$ outputs, and on the full real space of $P_n$ a quotient plus one arbitrary real symmetric bilinear scalar needs at least $4n+1$ outputs in total. As before these lower bounds apply only to the indicated structured classes.

**Proof.** Take a real three-plane $V$ in the kernel. View its nonzero elements as binary forms of degree $2n$ by homogenizing, so roots always have total multiplicity $2n$. On the unit sphere $S(V)$ and for each ordering of the roots, color the $n$-subsets of the $2n$ labels by the corresponding sign of $F$, as above. Suppose the conclusion fails. Then all colors are nonzero. They are unchanged by complementary subsets, are reversed by the antipodal map and vary equivariantly under relabeling.

For a coloring $c$ put $i\sim j$ if interchanging $i$ and $j$ preserves every color. This is an equivalence relation since $(i\ k)=(i\ j)(j\ k)(i\ j)$ for distinct labels. Its classes are unchanged if all colors are negated. Any two labels of equal roots are equivalent, as the linear factors are proportional. Thus every geometric root of a point of $\mathbb P_{\mathbb R}(V)=\mathbb{RP}^2$ belongs unambiguously to one class. We regard each class as a nonempty submultiset of the root multiset.

The classes define a finite covering of $\mathbb{RP}^2$. Here are details to handle multiple roots. Around a fixed projective form choose a local continuous lift to $S(V)$. Take disjoint small disks about its distinct roots in $\mathbb{CP}^1$. Every nearby form has the same number of roots in each disk, with multiplicity. This follows from the homeomorphism $\operatorname{Sym}^{2n}(\mathbb{CP}^1)\to\mathbb{CP}^{2n}$ sending a multiset of linear factors to its projective product. It is a continuous bijection by unique factorization and is a homeomorphism by compactness. Label the nearby roots arbitrarily inside each disk, keeping the assigned labels of that disk. All such orderings have exactly the same coloring as the base form if the neighborhood is small enough. Indeed, a sequence violating this would have a subsequence of ordered unit factors converging by compactness to a factorization of the base form in the prescribed order. Unit pairs encoding the complex scale can be included as above. Continuity and nonvanishing of all finitely many signs exclude any color change in this subsequence. Each nearby class is therefore a union of complete disk multisets prescribed by a class at the base form, varying continuously. Distinct classes are disjoint, so these local lists form disjoint local sheets. Equivalently give the class space the subspace topology in $\mathbb{RP}^2\times\coprod_{k=1}^{2n}\operatorname{Sym}^k(\mathbb{CP}^1)$. The disk argument also shows that the class cardinality, counted with multiplicity, is locally constant on the covering space.

The incidence of projective forms with one of their roots is compact and connected. Indeed its projection to the projective line is surjective with connected fibers, since the condition of vanishing at a prescribed point is a real-linear map to a complex line, with kernel in $V$ of dimension at least one. Each fiber is the real projectivization of that kernel. The projection is closed, so a separation of the incidence would give a separation of $\mathbb{CP}^1$. Sending each incident root to its class is a continuous surjection by the local disk description. Hence the covering space is connected, and all classes have the same size.

A connected finite cover of $\mathbb{RP}^2$ has one or two sheets, since its fundamental group has order two. One sheet would make all transpositions color preserving, so all $n$-subsets would have the same color. This common sign would be a continuous odd map on the connected sphere $S(V)$, which is impossible. Two sheets give two classes of size $n$. These constitute a distinguished unordered split, independent of any labeling or ordering of the classes. Since complementary subsets have equal sign, this split again determines a continuous odd sign on $S(V)$. Both cases are impossible. This proves the zero theorem. The two consequences use exactly the reciprocal rescaling and opposite-phase rotation arguments above. $\square$

For the topological step one may also pull the covering back to $S^2$. Every finite covering of the simply connected sphere is trivial. Its sheets must form a single orbit under the deck involution of $S^2\to\mathbb{RP}^2$ by connectedness downstairs, giving at most two sheets. These facts are the standard lifting and connected-cover results in [Hatcher, *Algebraic Topology*, Section 1.3](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). This all-degree argument is separate from the independent elementary count in the Lean proof for $n=3$.

## Implementation of the finite-cover proof

The all-degree result is checked in `FR11.ObstructionProducts`. Run `lake build FR11.ObstructionProducts`. The main statements are `FR11.Products.split_obstruction`, `FR11.Products.real_hyperplane_obstruction`, `FR11.Products.hyperplane_transfer` and `FR11.Products.extra_obstruction`. All four have only `propext`, `Classical.choice` and `Quot.sound` among their axioms. The formal maps use the ambient polynomial ring with explicit degree restrictions on both factors. An arbitrary linear functional or bilinear form on the bounded-degree coefficient space can be extended to the ambient ring by ignoring higher coefficients. The test formulation uses coefficientwise continuity for families of the specified degree.

The checked proof works on the sphere and avoids computing a fundamental group. For each label $i$ in a unit factorization $d$, encode its class by the function
$$
 Q(d,i)(w)=\prod_{j\sim i}|a_j w_2-b_j w_1|
$$
on unit factor pairs $w=(w_1,w_2)$. Distinct class codes are separated by their zero sets, since labels on the same geometric root are twins. The functions vary continuously in the topology of pointwise convergence. For a fixed pair of labels, inequality of the codes is a closed condition on $D$, because it is determined by the locally constant coloring. Put $E=\{(p,Q(d,i)):d\text{ lies over }p\}$ with the subspace topology. This space is compact Hausdorff. Projection to $S(V)$ is open, since the complement of the projection of an open $U$ is the image of the compact set of factorizations for which every label lies outside $U$. Distinct pairs of points of $E$ over a common point form a closed subset of $E^2$, by writing this as a finite union of compact images of the inequality sets just described. Thus each point has a neighborhood of injectivity for the projection, which makes the projection a local homeomorphism. Compactness gives a covering.

The sphere is an interval times its connected equator with the end circles collapsed. Lift this homotopy starting at any one lift of the south pole. The lifted northern circle is constant, since the fiber is discrete. Descend to a continuous section of the covering. The selected class has constant cardinality on the sphere. For each root, membership in the selected class here or at the antipode defines a continuous antipodally invariant Boolean function of the incident form and root. Connectedness of the projective incidence forces it to be constant. It holds somewhere by construction, so the selected class here and at the antipode exhaust all the labels. They coincide or are disjoint, giving exactly the two contradictions in the preceding proof.

## Independent check of the twelve-output example

The files `FR11.ColbrookMargin`, `FR11.ColbrookQuotient` and `FR11.Colbrook` formalize a coefficient elimination and explicit margin for [Colbrook's polynomial construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/verification/verify_r7.py). Put $b=5/12$, $c=9+2i$, $L(f)=c(f_2+f_1/12+f_0/5)$. On $P_6$, the real-linear quotient is given by the real and imaginary parts of
$$
 (p_0,p_1+b\bar p_6,p_2-\bar p_6,p_3,p_4,p_5+bp_6).
$$
Its nonzero kernel elements are exactly $t z(z-b)(z^4+\bar t/t)$ with $t\ne0$. For any factorization $fg$ into cubics the formal proof gives
$$
 |\operatorname{Im}(L(f)L(g))|\ge (385/144)|t|.
$$
Indeed, after swapping the factors if necessary assume the first contains $z$. Divide each by its leading coefficient. The product of the leading coefficients is $t$. Write $L(f)L(g)=c^2tZ$. The following cases give the estimate directly, using $c^2=77+36i$ and $|c^2|=85$.

* If the first monic factor is $z(z-b)(z-u)$ then $u^4=-\bar t/t$, hence $tu^2=\pm i|t|$ and $|u|=1$. Expansion gives $Z=-u^2-(5u/12+283u^3/1728+139u^4/720)$. The main imaginary part has magnitude $77|t|$, and the error is at most $85|t|(5/12+283/1728+139/720)$.
* Otherwise the monic factors are $z(z^2-sz+p)$ and $(z-b)(z^2+sz+q)$ with $p+q=s^2$, $s(p-q)=0$ and $tpq=\bar t$. Then $Z=(-s+p/12)((1-b/12)s-b)$. If $s=0$ then $tp=\pm i|t|$, and $Z=-5p/144$ gives equality in the stated estimate. If $p=q$ then $tp=\pm |t|$ and $s^2=2p$. Now $Z=-283p/144+5s/12+139s^3/3456$. The main imaginary part has magnitude $(283/144)36|t|$, and the error is at most $85|t|((5/12)(3/2)+3(139/3456))$ by $|s|=\sqrt2$.

These estimates are for the exact kernel of this quotient. The coefficient margin alone is not a global stability constant for noisy data. The matrix family used for the separate quantitative estimate in `FR11.Seven` is a restriction of the eight-dimensional construction.

## Chain calculations and the restricted optima

The manuscript section [fan.tex](../sections/fan.tex) contains the derivation. The classical numerical thresholds for $r+1$ and $r+2$ with $r=2^s$, $s\ge1$, agree with [Wang and Xu, Theorem 5.1](https://arxiv.org/abs/1605.08034). The implementation reconstructs the lower bounds directly from finite integer chains. The count is inspired by alternating-label arguments for antipodal maps, but all identities used in the lower bound are proved in Lean. In particular the proof does not posit a nonembedding theorem.

1. Counting only modulo two gives Pascal's recurrence. This loses information when the central coefficient is even. The key step was to retain signs in the product boundary and show that for an even-dimensional chain $h$, every swap-invariant integral cochain on $h\times h$ has even value. In the recursive product the diagonal terms come in pairs *inside* the leading cone. This proves divisibility even with repeated vertices. Once $p_{rr}+q_{rr}$ is two modulo four the parity of $p_{rr}$ then forces $p_{rr}\ne q_{rr}$. The extra filling kills that difference at insufficient output dimension.
2. The extra filling only uses the additional input dimension in one slot. On $V\times U$ with $U\subseteq V$, dimensions at least $r+1,r+2$ respectively, the output span consequently has dimension at least $2r+2$. Projecting out a subspace of codimension at most $2r+1$ forces a nonzero output in that subspace. In particular every output is attained on every such rectangle when $m=2r+2$. For a unit coefficient vector and a global lower stability estimate, solving for that exact output supplies the witness for the compression estimate. Lean states the scale-invariant inequality on a nonzero pair before normalization.
3. Suppose $t$ independent coefficient vectors select bilinear forms killing a common $r$-space $K$. If $t<m_{\mathbb R}(d-r)$, those forms have a collision $(w,z)$ on a complement to $K$. This produces a rectangle of the indicated dimensions on which the selected forms span at most one output dimension. It gives $m\ge2r+1+t$. A common isotropic direction outside the kernel improves this to $2r+2+t$ if $d\ge r+2+t$. A single indefinite form of rank at most $d-r$ gives such a direction. Requiring $K$ to have dimension at least $r+1$ removes all other hypotheses from the stronger estimate except $d\ge r+2$.
4. The formulas yield disjoint tests against a putative improvement in dimension seven. At eleven outputs, two rows of rank one fail, two independent coefficient vectors whose forms share a five-dimensional kernel fail, and three independent coefficient vectors whose forms share a four-dimensional kernel fail. At ten outputs, a single rank-two form or a rank-three indefinite form in the measurement span is already fatal. The tests are also valid if the resulting row matrices have further linear relations. The coefficients used to select those rows must be independent. The upper witnesses for the two-row test use the first complex Colbrook coefficient and the last weighted quintic coefficient. Three-row witnesses in both dimensions $r+3$ and $r+4$ come from the first Hopf block, restricting to a hyperplane respecting its kernel when necessary.
5. A different restriction fixes the sign action on the input. With a one-coordinate reflection on $\mathbb R^{p+1}$, $p\ge3$, the exact constrained count is $m_{\mathbb R}(p)+p$. The projections to the positive and negative eigenspaces separate the restricted product and its cross term. A complementary construction adds all $p$ scalar cross terms, inserting a missing diagonal value of an optimal map as the coefficient of the new scalar square. Existence of a missing value follows by charging the entries of the old map once and choosing sufficiently many jointly algebraically independent targets. For a simultaneous reversal of two coordinates in dimension seven the lower bound is fifteen. The determinant of an odd-dimensional cross map would have to change sign along a path without zeros if only five odd outputs were available. Taking $a+bz+cz^2+dz^4$ with $a,b,c$ complex and $d$ real gives the matching product. Exactly the two coordinates of $b$ reverse sign.
6. Attempts to extend the signed count one degree further gave no forced diagonal discrepancy. In the next odd dimension, the signed swap on the product is antisymmetric and equal diagonal products give zero. This is a limitation of that calculation. The unrestricted eleven-row question does not require any common kernel or sign equivariance, and it remains unresolved by these arguments.

### Formal entry points

All names below are under `FR11.Fan` unless otherwise specified.

| Module | Principal statements |
| --- | --- |
| `FanExact` | `exact_power`, `exact_power_extra`, `seven_lower`, `eight_lower` |
| `FanRank` | `rectangle_rank`, `combinations_bound`, `common_kernel_bound` |
| `FanRange` | `output_hits`, `rectangle_onto`, `compression_lower` |
| `FanRows` | `rank_budget`, `rank_budget_rows`, `rank_one_pair`, `rank_two_single` |
| `FanSingle` | `oneRank_exact` |
| `FanRecursion` | `quotient_collision`, `recursive_bound` |
| `FanInertia` | `isotropic_bound`, `indefinite_bound`, `indefinite_three_seven` |
| `FanSharp` | `seven_sharp`, `eleven_sharp`, `cubic_pair`, `quintic_pair` |
| `FanTriple` | `triple_full`, `triple_hyperplane`, `triple_seven`, `triple_eight` |
| `FanParity` | `parity_general`, `parity_bound` |
| `FanReflect` | `reflection_exact`, `reflection_seven` |
| `FanPairSign` | `odd_cross`, `PairSign.lower`, `PairSign.retrieves`, `PairSign.sharp` |

The one-coordinate example in dimension seven takes the additional scalar first. The six remaining real coordinates are the real and then imaginary coefficients of a complex quadratic. Use the polynomial $z$ as the missing value, since a square with constant coefficient zero cannot have a nonzero linear coefficient. This gives the sixteen explicit matrices formalized via `Reflection.family`, `Reflection.retrieves` and `Reflection.equivariance`. The two-coordinate example uses degree-eight output first, followed by the real and then imaginary coefficient lists in degrees zero through six.

Run `python3 code/signs.py` to check the entries of the two seven-dimensional sign examples against their Gaussian integer formulas. This tests all ordered pairs of basis vectors and both sign actions. Pass `--write` to reproduce `certificates/reflection.json` and `certificates/pair_sign.json`. The Lean proof operates on the defining product formulas directly. The JSON serialization is separately checked in Python.

## Testing finite sign symmetries

The auxiliary formal lemma `FR11.Fan.opposite_edges` tests four pairwise independent input vectors. Write $xy$ for $B(x,y)$. If $xy=a zw$, $xz=b yw$, $xw=c yz$, then all three scalars must be nonzero. The last two equations imply $bc<0$. Indeed, if $b/c\ge0$, set $s=\sqrt{b/c}$. Both inputs $x-cs y$ and $z+s w$ are nonzero, whereas their polar product is zero. Permuting the inputs forces $ac<0$ and $ab<0$ as well. This is impossible. Thus the three pairs of opposite edges cannot all have parallel outputs.

The discrete model below is checked in [SignCube.lean](../lean/FR11/SignCube.lean). The formalization uses the same seven lines and sums their inequalities directly. Label a basis by the seven nonzero elements of $\mathbb F_2^3$ and suppose the output space is a direct sum of spaces $W_i$ indexed by all eight elements, with $B(e_j,e_k)\in W_{j+k}$ for every pair. Write $b_i=\dim W_i$. Nonsingularity forces every $b_i\ge1$. For any two-dimensional binary subspace $H$, its complement is a four-element affine plane. The products on the four corresponding basis vectors take values in $\bigoplus_{i\in H}W_i$, of dimension at least six by the classical real dimension-four threshold. The six edges of this quartet are partitioned into three opposite pairs by the three nonzero sums in $H$. The preceding lemma shows at least one of the three corresponding $b_i$ exceeds one.

If $m\le11$, at most four labels can have $b_i>1$. At least three nonzero labels must have this property since there are seven planes $H$ and each nonzero label is in three planes. If $b_0=1$, summing the seven requirements $\sum_{i\in H} b_i\ge6$ gives $42\le7+3(m-1)\le37$, impossible. If $b_0\ge2$, the count allows only $b_0=2$ and exactly three doubled nonzero labels, all others single. Summing gives $42\le14+3(m-2)\le41$, again impossible. This rules out the indicated grading in the exploratory count. More general finite symmetries, and especially systems without sign symmetry, are outside that argument.
