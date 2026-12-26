# The cone over an independent diagonal and a conditional finiteness criterion

Research note for SP-03, 21 December 2026. [Lean verifies the conditional deformation result](lean/SP03/ConeBalance.lean), including equality of the negative orders with multiplicities, assuming the [projective condition](lean/SP03/ConeCriterion.lean). Sections 1–3 below give a conventional proof of that condition using exact rank computations. They remain outside the kernel.

## Statement and scope

Write $D=\operatorname{diag}(a_1,\ldots,a_4,b_1,\ldots,b_4)$ with entries $d$ algebraically independent over $\mathbb Q$. Let $J=J_4$, $\langle A,B\rangle=\operatorname{tr}(A^\top B)$, and let $F=\mathbb C((s^{\mathbb Q}))$ be the Hahn field with valuation $v$. For a matrix take the minimum of the entry valuations. Set $v(0)=+\infty$ and write $O(s^h)$ for valuation at least $h$. The critical equations, including $X^\top JX=J$, are those in [the manuscript](symplectic.tex).

The argument below proves the following implications using the graded checks in [the exact calculation](code/check_cone_ranks.py) and the project results listed at the end.

1. Every pole of a critical matrix over any Hahn datum with residue $D$ has leading matrix $W$ in one of the eight eigenconic cones. This is a necessary condition on actual poles. The homogeneous direction equations also admit other solutions at the residue prime.
2. Through **each** finite critical point $X$ at $D$ there exists an algebraically independent Hahn datum reducing to $D$ with a critical lift of $X$ and at least 416 escaping critical matrices. The datum may depend on $X$.
3. If $D_4\le 31\,393$, the independent diagonal fiber is finite and reduced, its length is $30\,976$ and its loss is 416. In particular the generic count is then $31\,392$ and the joint character has dimension 750.

The last assertion is conditional. The note supplies no generic degree ceiling.

## 1. The direction equations and two transverse derivatives

For a nonzero $W$ let $Y$ run over $W,W^\top$. The linear equations require zero $2\times2$ blocks on the four paired diagonal positions and
$$
 (DY-Y^\top D)J+J(DY-Y^\top D)=0 .
$$
The quadrics require
$$
 Y^\top JY=0,\qquad (Y^\top Y)J=J(Y^\top Y).
$$
For a leading matrix $W=[s^q]X$, $q=v(X)<0$, these are the direction equations of the project. The leading quadratic terms come from both orientations of the symplectic and critical equations. Variation by orthogonal symplectic motions gives the linear orbit equations. Differentiating in $s$ and in the independent diagonal entries gives $W_{ii}=0$, and the orbit equations then kill the mate entries. See [BoundaryRouteSelection.direction](lean/SP03/BoundaryRouteSelection.lean), [ThreeCritical](lean/SP03/ThreeCritical.lean), and [PlaneMirror](lean/SP03/PlaneMirror.lean). An integral datum with residue $D$ differs from $D$ by $O(s^p)$ for some $p>0$, since the support of each entry is well ordered.

For $e^2=-1$ write
$$
 C_e=\begin{pmatrix}I&I\\eI&-eI\end{pmatrix},
 \qquad W=C_e\begin{pmatrix}A&B\\C&E\end{pmatrix}C_e^\top .
$$
The last factor is an ordinary transpose. Put $P=\operatorname{diag}((a_i+b_i)/2)$, $Q=\operatorname{diag}((a_i-b_i)/2)$, $G=PQ$. Both $C_e^\top C_e$ and $C_e^\top JC_e$ have only off-diagonal blocks, which are scalar multiples of the identity. Since $DC_e=C_e\left(\begin{smallmatrix}P&Q\\ Q&P\end{smallmatrix}\right)$, the two orbit equations become
$$
 PB+QE=A^\top Q+C^\top P,\qquad
 PC^\top+QE^\top=AQ+BP.
$$
Indeed a skew tensor in this basis anticommutes with $J$ exactly when its cross blocks vanish.

If $JW=eW$ then $C=E=0$. The orbit equations give $B=-AQ P^{-1}$ and $H=AP^{-1}$ skew. The paired zeros give diagonal zeros for $H$. The commutation of $WW^\top$ with $J$ forces $WW^\top=0$ because its two products with $J$ are opposite scalar multiples of $WW^\top$. This gives $HGH=0$. Conversely let $H$ be skew and $HGH=0$. Use the following three tensors inside the two factors $C_e,C_e^\top$.
$$
 T=\begin{pmatrix}HP&-HQ\\0&0\end{pmatrix},\qquad
 T_1=\begin{pmatrix}-P^2HP&0\\GHP&0\end{pmatrix},\qquad
 T_2=\begin{pmatrix}0&-Q^2HQ\\0&GHQ\end{pmatrix}.
$$
Write $W,W_1,W_2$ for the corresponding physical matrices. All three satisfy the linear equations by substitution. In both orientations, the ordinary and alternating Gram matrices of $W$ vanish, as do their first derivatives along $W_1,W_2$. For instance the top and bottom block rows of $T+\epsilon T_i$ pair through factors of $HGH$, as do the first and second block columns. More explicitly the mixed row contraction for $T_1$ uses $[HP,-HQ]^\top [GHP,0]$, and the column contraction uses
$$
 \begin{pmatrix}HP-\epsilon P^2HP\\\epsilon GHP\end{pmatrix}
 \begin{pmatrix}-HQ\\0\end{pmatrix}^{\!\top}.
$$
Both vanish modulo $\epsilon^2$. For $T_2$ the bottom row is $[0,\epsilon GHQ]$ and the first column is unchanged, giving the same zero products. The assertions also hold after transposing the entire triple.

Choose a diagonal square root $S^2=G$. For $\sigma=\pm1$, take
$$
 H=S^{-1}
 \begin{pmatrix}
 0&x&y&z\\
 -x&0&\sigma z&-\sigma y\\
 -y&-\sigma z&0&\sigma x\\
 -z&\sigma y&-\sigma x&0
 \end{pmatrix} S^{-1},\qquad
 (x,y,z)=(u^2-v^2,\mathrm i(u^2+v^2),2uv).
$$
These are all nonzero possibilities projectively for $[u:v]\in\mathbb P^1$. In fact $SHS$ is skew and squares to zero. Writing its last independent three entries as $(h_{34},h_{42},h_{23})$, the diagonal equations give their squares equal to $(x^2,y^2,z^2)$ and the off-diagonal equations give proportionality to $(x,y,z)$. The common sign and the displayed parametrization follow. The choices of $e,\sigma$ and transpose give the eight conics of [AlgBridgeAtlas](lean/SP03/AlgBridgeAtlas.lean). Each $W_i$ is homogeneous of degree two in $(u,v)$.

## 2. Exact graded tests

Let $R$ be the homogeneous polynomial algebra in the 64 matrix entries modulo the displayed linear and quadratic equations. Work first over a field of characteristic other than two containing the constants in the formulas. Inside $R_j^*$ take the span $E_j$ of the functionals
$$
 f\longmapsto f(W),\qquad
 f\longmapsto [\epsilon] f(W+\epsilon W_1),\qquad
 f\longmapsto [\epsilon] f(W+\epsilon W_2)
$$
on all eight conics. These descend by Section 1. For each of the 24 families the row is polynomial in $v$ of degree at most $2j$ on $u=1$. Its values at $0,1,\ldots,2j$ span all rows, including the other chart by homogeneity, when these nodes are distinct. Thus $\dim E_j\le 24(2j+1)$. Write $m_L^*$ for the dual of multiplication by a linear form $L$. It preserves each individual conic summand from degree $j$ to degree $j-1$ by the product rule.

The checked residue datum is
$$
 p=1009,\qquad d_0=(1,5,12,70,23,68,83,37).
$$
Use $k_0=\mathbb F_p[z]/(z^2-z+11)$ and $\mathrm i=469$. The auxiliary list $B$ consists of the 96 projective residue lines of [diagonal96.json](code/diagonal96.json), using the two conjugates of each of 48 representatives. Write $B_j$ for the span of their evaluations in degree $j$. The following ranks are outputs of [check_cone_ranks.py](code/check_cone_ranks.py).

| Degree $j$ | $\dim R_j$ | $\dim E_j$ | $\dim(E_j+B_j)$ |
|---:|---:|---:|---:|
| 2 | 205 | | |
| 3 | 573 | 168 | 264 |
| 4 | 326 | 216 | 312 |
| 5 | 360 | 264 | 360 |
| 6 | 408 | 312 | 408 |

Here are details of the verification.

* The linear equations have rank 40. The checker tests 24 independent kernel vectors. It substitutes them in both quadratic equations in each orientation, combining a skew part and a symmetric part by addition. This loses no rows in odd characteristic. Splitting by character is checked against the rank 95 of the original quadratic span.
* If $V=R_1$, the degree $j\ge3$ calculation factors $V\otimes R_{j-1}$ by all
  $x_i\otimes x_l b-x_l\otimes x_i b$ for $b$ ranging over a basis of $R_{j-2}$. This presents $R_j$. Indeed commutations impose symmetry of every tensor and every degree-$j$ multiple of a defining quadric can be written as one variable times a degree-$(j-1)$ multiple. No affine substitution or saturation occurs. Free columns give monomial representatives and pivot rows give multiplication tables. The character grading in degree two propagates because every commutation is homogeneous.
* The code computes the evaluation and derivative rows on those monomials. It independently checks the linear coordinates and the first variations of the four Gram equations. Each element of $k_0$ is replaced by its two-by-two multiplication matrix over $\mathbb F_p$ for the rank tests. This doubles rank. The table remains true over every extension of $k_0$.
* [check_diagonal96.py](code/check_diagonal96.py) is run as part of the check. For every label $A$ in the list it verifies the invertibility of the upper left four-by-four block, $A D_0 A\ne0$, and injectivity in both orientations $Y=A,A^\top$ of the test
  $$
  \Pi Z=Z,\qquad (YZ)^\top=YZ,\qquad (YJZ)^\top=YJZ,\qquad YZJ=JYZ,
  \qquad \Pi=\operatorname{diag}(I_4,0).
  $$
  Injectivity means the only solution is $Z=0$. These are homogeneous projective tests. The list need not contain all the residue directions.

## 3. Transferring the obstruction, without lifting the 96 lines

Use a valuation ring $\mathcal O$ of $\mathbb C$ reducing $d$ to $d_0$ in characteristic 1009. For instance the local domain $\mathbb Z[d]_{(1009,d-d_0)}$ embeds in $\mathbb C$ by independence and admits a dominating valuation ring in this field. Equivalently use [PolarPlace.place](lean/SP03/PolarPlace.lean). This auxiliary valuation is separate from the Hahn order. Its residue field $k$ is algebraically closed since $\mathbb C$ is algebraically closed and monic equations over $k$ lift to monic equations over $\mathcal O$, all of whose roots are integral. Fix an embedding of $k_0$ into $k$. The entries of $P,Q,G$ are units, so square roots of $G$ are units and their signs may be chosen to match the residue formulas. Both choices of $e$ occur. Replacing $\mathrm i$ by its negative in the parametrization preserves the span by reparametrization.

Regard all degree-$j$ rows as functionals on the **ambient** degree-$j$ monomial space, killing the degree-$j$ relations. The ranks of the residue rows in $E_j$ are witnessed by unit minors in these ambient coordinates. For $3\le j\le6$ the same 24 families at the chosen nodes are therefore independent over $\mathbb C$ and span $E_j$ by the degree bound. In particular the eight conic summands are direct. Also, an integral vector in the complex span reduces into the residue span. One can solve for its coefficients using the unit minor. No constancy of the dimension of $R_j$ is assumed.

Let $W$ be a nonzero complex direction. Denote its degree-$j$ evaluation by $v_j$. If $v_5\in E_5$, contraction by a coordinate not vanishing at $W$ gives $v_4\in E_4$ and $v_3\in E_3$. Write $v_{j,c}$ for the summand belonging to conic $c$. By directness, for every linear form $L$,
$$
 m_L^*v_{j,c}=L(W)v_{j-1,c}\quad(j=4,5).
$$
Choose $c$ with $v_{3,c}\ne0$. For every linear form vanishing on the left or transposed eigenspace containing $c$, the square $L^2$ kills its value and all its first derivative rows under contraction. Hence $L(W)^2v_{3,c}=0$. Thus $W$ belongs to that eigenspace and, by Section 1, lies on its two-conic locus.

Suppose instead $v_5\notin E_5$. Then $v_6\notin E_6$. Normalize $W$ by an entry $x_h(W)$ of largest absolute value for the auxiliary valuation, so all entries are integral and $x_h(W)=1$. Write $x_i$ for any coordinate. Subtract from $v_6$ the unique element of $E_6$ matching it in the selected unit-minor columns. The difference is nonzero. Divide by an entry of largest absolute value of this difference. The resulting integral row $w$ still kills the complex relations. Its reduction $\bar w$ kills the residue relations since they are generated by reductions of the same equations and their monomial multiples. It is nonzero, vanishes on the chosen columns, and hence lies outside the residue span $E_6(k)$.

For each $i$ the integral row
$$
 (m_{x_i}^*-x_i(W)m_{x_h}^*)w
$$
belongs to $E_5$ because the operator kills $v_6$. It reduces into $E_5(k)$. In the degree-six residue decomposition write
$$
 \bar w=w_0+\sum_{A\in B}\lambda_A\operatorname{ev}_{A,6},
 \qquad w_0\in E_6(k).
$$
Some $\lambda_A\ne0$. Applying the reduced operators and using independence of the degree-five evaluations modulo $E_5(k)$ gives
$$
 \lambda_A\big(x_i(A)-x_i(\bar W)x_h(A)\big)=0
 \qquad\text{for all }i,A.
$$
For any active $A$, $x_h(A)$ must be nonzero and $[\bar W]=[A]$.

The nonzero minor and the two injectivity conditions in Section 2 now hold over $\mathbb C$ by reduction of nonzero minors. Also $WDW\ne0$. The polar chart criterion in [PolarTest](lean/SP03/PolarTest.lean) and the manuscript's section on the nine-entry specialization excludes such a leading matrix. In detail, both clean charts and centrality at zero imply the full-image, zero-Gram and rigidity conditions of [PolarSpectrum.excluded](lean/SP03/PolarSpectrum.lean). The diagonal $D$ has invertible simple ordinary Gram by independence. These conditions exclude a pole. Equivalently the polar calculation gives $WDW=0$ for such a pole. This proves assertion 1.

## 4. An incidence curve and variation of the higher terms

Fix any finite critical point $X$ at $D$. Let $\mathcal S$ be the subspace of data velocities at $X$ called [speeds](lean/SP03/DiagPhaseSpace.lean). Concretely write $D=X+JXR$ with $R$ skew. Velocities include
$$
 XH+J(XH)R+JXT,\qquad H^\top J+JH=0,\qquad T^\top=-T.
$$
The span in the project also includes the transposed description. By [available](lean/SP03/CaseFlowThrough.lean) all its members have the displayed form. The crucial property [no_base](lean/SP03/DiagPhaseSpace.lean) says that no nonzero point of any of the eight conic cones is orthogonal to all of $\mathcal S$. It holds at singular $X$ as well.

Choose a basis $A_1,\ldots,A_n$ of $\mathcal S$. Let $K_0\subset\mathbb C$ be a countable algebraically closed subfield containing $d,X,R$, the $A_j$, the conic coefficients and the constants of [FreeRay](lean/SP03/FlowRayField.lean). Take $w_1,\ldots,w_n$ algebraically independent over $K_0$, and put $E=\sum_j w_j A_j$. We require a critical pair $(U_*,Y_*)$ with
$$
 U_*=D+sE+O(s^2),\qquad Y_*=X+O(s),
 \qquad \text{the entries of }U_*\text{ algebraically independent over }\mathbb Q .
$$
First realize the displayed velocity by replacing $X$ with $X(I+sH/2)(I-sH/2)^{-1}$ and $R$ with $R+sT$ in the incidence equation. This gives an exact critical pair with the desired first-order terms. Apply [DiagonalLoss.perturb](lean/SP03/DiagLossPerturb.lean) at order 2 to arrange independence. This use of the construction underlying [jet_through](lean/SP03/CaseFlowThrough.lean) preserves the particular $E$ chosen here. The field isomorphism $F\simeq\mathbb C$ used in that lemma fixes the rational prime field, so independence over $\mathbb Q$ holds in $F$ itself.

Let $K$ be the algebraic closure in $\mathbb C$ of the field generated by $K_0$, all $w_j$ and all coefficients of $U_*,Y_*$. This is countable since exponents are rational. Choose a matrix $V$ of 64 independent entries over $K$. For every rational $\rho\ge0$ define
$$
 U_\rho=U_*+s^{1+\rho}V.
$$
In particular the first coefficient of $U_0$ is $E+V$. All these data have independent entries over $\mathbb Q$. In fact independence of the constant entries of $V$ over $K$ implies their independence over $K((s^\mathbb Q))$ by taking coefficients of any putative polynomial relation. Translation by $U_*$ and scaling by $s^{1+\rho}$ are invertible over that field. Each datum therefore has exactly $D_4$ critical matrices in the algebraically closed field $F$.

We first show that for **every** $\rho>0$, the leading matrix $W$ of **every** pole at $U_\rho$ has all entries in $K$. For this argument $Y$ denotes one such critical matrix and $q=v(Y)<0$. For any derivation $\delta$ of $\mathbb C$ fixing $K$, extend it coefficientwise to $F$. For each $j$ choose a derivation $\partial_j$ fixing $K_0$ and the entries of $V$, taking $w_l$ to the Kronecker delta $\delta_{jl}$. This is possible since $w,V$ are jointly independent over $K_0$. Extend the chosen derivation of the rational function field along a transcendence basis and then uniquely over the algebraic extension in characteristic zero. Its values on other coefficients of $U_*$ need not vanish. Coefficientwise derivations preserve each valuation lower bound and satisfy the product rule by the finite convolution at each exponent.

The reciprocity identity [critical_symmetry](lean/SP03/ThreeCritical.lean) gives
$$
 \langle\delta Y,\partial_j U_\rho\rangle
   =\langle\delta U_\rho,\partial_jY\rangle .
$$
It follows by differentiating the critical value and using the commutator of the derivations, so commutation need not be imposed. Here $\delta U_\rho=s^{1+\rho}\delta V$ and $\partial_jU_\rho=sA_j+O(s^2)$. Comparing the coefficient of $s^{q+1}$ yields
$$
 \delta\langle W,A_j\rangle=\langle\delta W,A_j\rangle=0.
$$
An element killed by every $K$-derivation of $\mathbb C$ is algebraic over $K$, since any transcendental element can be included in a transcendence basis and differentiated to 1. Thus all the pairings are in $K$.

By Section 3, $W$ lies on one of the eight conic cones. The restrictions of the forms $\langle\cdot,A_j\rangle$ to its parametrization are binary quadratics over $K$ with no common projective zero by `no_base`. They span at least two dimensions, since a nonzero binary quadratic has a projective zero over an algebraically closed field. Choose one with nonzero value on $W$ and a second linearly independent one. Their ratio at $W$ lies in $K$ and gives a nonzero binary quadratic equation for its projective parameter. Hence that parameter lies in $\mathbb P^1(K)$ and the first pairing fixes the scalar over $K$. This proves the claim, including the scale of the leading matrix.

## 5. Constancy of the negative orders

We compare the finite multiset of pole valuations at $U_0$ and $U_*$. Count all the critical matrices separately. No labeling of branches as $\rho$ varies is needed.

Choose the 64 entries of a linear functional $L$ algebraically independent over the field generated by $K$, the entries of $V$ and every coefficient of every critical matrix at the rational $\rho\ge0$ and at $U_*$. This field is countable. Then $v(L(Y))=v(Y)$ for every such matrix. Also $V$ remains independent over $K(L)$. The entries of $U_*$ stay algebraically independent over $\mathbb Q(L)$ by coefficient comparison, and the same holds at every $U_\rho$.

There is a single monic polynomial
$$
 P(U,T)=\prod_{Y\text{ critical at }U}(T-L(Y))
       =\sum_{i=0}^N c_i(U)T^{N-i},\qquad
 N=D_4,\quad c_0=1,\quad c_i\in\mathbb Q(L)(U)
$$
for all these data. Indeed over the generic rational function field the finite set of geometric solutions is defined over the algebraic closure and is permuted by every automorphism over the base field. All coefficients are therefore in the base field in characteristic zero. Each independent specialization identifies the rational function fields, and an embedding of algebraic closures transports the entire finite geometric solution set. There can be no additional points over the larger algebraically closed field since the generic fiber is zero dimensional. These observations also show that nonzero denominators stay nonzero at $U_*$.

For every nonzero polynomial $g$ in the entries of $U$ over $\mathbb Q(L)$, expand
$$
 g(U_*+s^{1+\rho}V)=\sum_\alpha h_\alpha s^{(1+\rho)|\alpha|} V^\alpha,
 \qquad h_\alpha\in K(L)((s^\mathbb Q)).
$$
Only finitely many multi-indices occur. Because $V$ is independent over $K(L)$, no sum of the distinct minimal monomials can vanish. The valuation is the minimum of the affine functions $v(h_\alpha)+(1+\rho)|\alpha|$ for nonzero coefficients. This includes every tie. Hence each nonzero $c_i(U_\rho)$ has a continuous piecewise-affine valuation as a function of rational $\rho\ge0$, given by a difference of such minima. These functions extend continuously to real $\rho\ge0$ by the same expressions. For large $\rho$ the constant terms in the expansions of both numerator and denominator dominate because the corresponding polynomials do not vanish at $U_*$. The eventual values are $v(c_i(U_*))$. Identically zero coefficients are omitted throughout.

Fix a rational cutoff $t<0$. For each rational $\rho\ge0$ let
$$
 B_t(\rho)=\sum_Y \min(t,v(L(Y)))
          =\min_i\big(v(c_i(U_\rho))+(N-i)t\big).
$$
To see the equality, let $k$ be the number of roots with valuation **strictly less** than $t$. The product of exactly those $k$ roots is the unique term of least valuation in the elementary symmetric coefficient $c_k$, with the empty product allowed. Every other choice of $k$ roots replaces a strictly smaller valuation by one at least $t$. For each $i$, every product of $i$ roots plus the weight $(N-i)t$ has valuation cost at least the displayed sum of minima. This proves the equality, even if some valuations equal $t$ or some scalar values coincide.

The function $B_t$ extends to a continuous piecewise-affine function with finitely many pieces. Refine them at every breakpoint of the numerator and denominator minima for all nonzero coefficients, and at all intersections of the resulting distinct affine cost functions. Take a rational interior point $\rho>0$ of any open piece. The coefficient $c_k$ just selected attains the minimum there. Its affine cost agrees with $B_t$ on the piece, including when other costs are identical throughout it.

The leading coefficient of $c_k(U_\rho)$ is a signed product of $L(W)$ for $k$ pole leads. It belongs to $K(L)^\times$ by Section 4. On this open piece the leading coefficient of its numerator is a nonzero homogeneous polynomial in $V$ whose degree is the slope of the numerator valuation. Indeed affine functions agreeing on a whole interval have the same slope. The same applies to its denominator. Since their ratio is a nonzero element of $K(L)$ and $V$ is independent over that field, their degrees agree. Thus the slope of $B_t$ is zero on the piece. This argument also covers $k=0$ via $c_0=1$.

Continuity now makes $B_t$ constant from $\rho=0$ to the eventual value at $U_*$. In particular one need not extend a chosen root across a tie or control its leading coefficient at $\rho=0$. For each of the two endpoint multisets, the slope as $t$ approaches zero from below is the number of nonnegative valuations, since each finite multiset has only finitely many strictly negative valuations. Equality for all rational $t<0$ proves that the numbers of poles at $U_0$ and $U_*$ agree.

## 6. Consequences and verification boundary

The velocity $E+V$ of $U_0$ is free over the fixed coefficient field since $E\in K^{8\times8}$ and $V$ is independent over $K$. The existing [Jet.all_poles](lean/SP03/JetCount.lean) supplies at least 416 poles on one free straight ray. An automorphism of $\mathbb C$ fixing the coefficient field takes its velocity to $E+V$ by extending the two independent tuples to transcendence bases. Applied coefficientwise it fixes $D$ and preserves Hahn orders. By [Jet.transport](lean/SP03/JetStraighten.lean) the $O(s^2)$ change from this straight ray to $U_0$ also preserves all valuations. Its independence hypothesis holds by [FreeRay.joint](lean/SP03/FlowRayField.lean). Thus $U_*$ has at least 416 poles and the bounded lift $Y_*$ through the prescribed $X$. This is assertion 2, in the form of the project's predicate [Through](lean/SP03/DiagPhaseThrough.lean).

The known [regular bound](lean/SP03/FlowConclusion.lean) gives at least $30\,976$ distinct regular points at $D$. Each has a bounded lift with its own residue over $U_*$. If $X$ were singular, its lift would add a further bounded point. Hence
$$
 X\text{ singular}\quad\Longrightarrow\quad D_4\ge 30\,976+416+1=31\,393.
$$
By evenness this implies $D_4\ge31\,394$. Under the additional bound $D_4\le31\,393$, all points of the independent diagonal fiber must be regular. The regular count is finite, since even the free ray bounds it by $D_4-416$. The Jacobian test gives local lengths one. The same count and evenness force $D_4=31\,392$ and the regular count $30\,976$. The resulting loss is 416. The character formula $30\,976=6976+32b_*$ gives $b_*=750$. These last deductions are also the conclusion of [PolynomialArc.from_through](lean/SP03/FlowConclusion.lean) with the stated ceiling and the through-point input. The proof of [through_every](logs/equation14.txt#L2994) now supplies the deformation under the conic hypothesis. The verified version uses a second derivative and a product of affine forms, as described in [Theorem 24.4](symplectic.pdf#page=177).

## Reproduction

With the dependencies in [requirements.txt](requirements.txt), run from the `symplectic-ed` directory.

```sh
python3 code/check_cone_ranks.py
```

[The recorded run](logs/cone-ranks.txt) used Python 3.15.2 and python-flint 0.9.0 on arm64 macOS. The computation is deterministic, with exact field arithmetic and no random seed. It used about 196.4 MiB peak resident memory and 9.49 seconds of wall time. The only point list is the existing 48 quadratic pairs giving 96 projective directions. There is no search for affine roots or numerical continuation in this calculation.

## Declaration of AI assistance

An OpenAI Codex agent generated this research note, the rank-checking program and the associated computational experiment.

## Project sources

The mathematical conventions and preceding results are in [the manuscript](symplectic.tex). The source links above identify the existing ingredients used here. The graded comparison uses the residue data of [check_diagonal96.py](code/check_diagonal96.py), the linear coordinates and character method of [projective.py](code/projective.py), and the new [graded verification](code/check_cone_ranks.py). The ranks and their characteristic-zero transfer are external. Sections 4 and 5 describe a variant of the [formal proof](lean/SP03/ConeCriterion.lean). Both arguments leave the generic upper bound separate.
