# Exploratory note on quartic multipliers for the weighted product

**Status on 29 December 2026.** The [manuscript](../weighted-products.tex) and the Lean proofs of [local solvability](../FR09/Quartic.lean) and [odd powers](../FR09/QuarticFamily.lean) supersede the subsequence claim below. Under the seed hypotheses they give the ETF conclusion for every sufficiently large odd exponent, using fourth-root signals with alternating conjugations. The separate Hasse–Davenport and recurrence argument here remains informal. The [uniform theorem](../FR09/Threshold.lean) covers the proposed extension at the end of this note for even seed orders $N>2$. These asymptotic arguments contribute no cases to the finite catalogue. The original experiments are in [orbit_search.py](../exact/orbit_search.py) and [weighted.py](weighted.py). No priority claim is made.

## Claim

Fix a positive real $L$. There are infinitely many exponents $f\equiv3\pmod6$ such that, for $q=5^f$, there are commuting Hermitian matrices $A,B$ of order $q$ with zero diagonal, every off-diagonal entry unimodular, and
$$
 L A^2+B^2=(L+1)(q-1)I.
$$
The subsequence below can be chosen independently of $L$, with a starting threshold depending on $L$. Thus for every reversing conference seed of order $N=2m$ one can use $L=N-1$ in the parent tensor construction, obtaining ETFs in dimension $m5^f$. Here the multiplier is $1\pmod4$. It cannot be a skew conference core of odd order $q>1$ since those require $q\equiv3\pmod4$.

## Fourier reduction

Use the additive group of $K=\mathbb F_{5^f}$, with $f$ odd, and let $\psi(x)=\exp(2\pi i\operatorname{Tr}_{K/\mathbb F_5}(x)/5)$. Use the quartic character $\eta$ obtained by lifting $\eta_5(2)=i$ through the field norm. Let $\chi=\eta^2$. The norm is surjective since a generator of $K^*$ maps to a generator of $\mathbb F_5^*$. In particular $\eta$ has order four, and $\eta(-1)=-1$. All multiplicative characters here are extended by zero at zero. Put
$$
 G(\xi)=\sum_{x\in K}\xi(x)\psi(x),\qquad
 g_f=G(\eta)/\sqrt q=\alpha+i\beta.
$$
For these fields $G(\chi)=\sqrt q$ and $|g_f|=1$, as recalled below. Also $G(\bar\eta)=-\overline{G(\eta)}$ by conjugating the sum and replacing $x$ by $-x$.

Write $\tau=q^{-1/4}$ and $\sigma=(1,-1)$. For $u=(u_1,u_2)\in\mathbb R^2$ in the region $|\tau u_j|<1$, define
$$
 x_j=\sigma_j\sqrt{1-\tau^2u_j^2},\qquad
 z_u=(x_1-x_2)/2,\qquad
 s_u=\frac{u_2^2-u_1^2}{2(\sqrt{1-\tau^2u_1^2}+\sqrt{1-\tau^2u_2^2})}.
$$
These are smooth even at $\tau=0$. Rationalizing the sum gives $(x_1+x_2)/2=\tau^2s_u$. Set
$$
 a_u(x)=\tau^2 s_u 1_{x\ne0}+z_u\chi(x)
          +i\tau\big(u_1\Re\eta(x)+u_2\Im\eta(x)\big).
$$
The four nonzero classes of $\eta$ have values $x_1+i\tau u_1$, $x_2+i\tau u_2$ and their conjugates, so $A_{xy}=a_u(y-x)$ has all required entries and is Hermitian. Write $B$ using $v$ in place of $u$. Both are diagonal in the additive character basis.

Use the transform $\widehat a(k)=\sum_x a(x)\psi(kx)$. At $k=0$, the eigenvalue divided by $\sqrt q$ is $(1-\tau^4)s_u$. At $k\ne0$ the transform of $\eta$ is $\bar\eta(k)G(\eta)$ by substitution. The nonzero eigenvalues in the sense of frequency, divided by $\sqrt q$, are therefore
$$
 D_j(u)\pm\tau(Uu)_j,\qquad
 D_j(u)=\sigma_j z_u-\tau^4s_u,\qquad
 U=\begin{pmatrix}-\beta&\alpha\\ \alpha&\beta\end{pmatrix}.
$$
Here $+$ denotes the classes $\eta(k)=1,i$ respectively, and $-$ denotes the opposite classes. In fact the transform of $i\Re\eta$ at $k$ divided by $\sqrt q$ is $-\Im(g_f\bar\eta(k))$, and that of $i\Im\eta$ is $\Re(g_f\bar\eta(k))$. The identities $U^T=U$ and $U^2=I$ follow from $|g_f|=1$.

## Nonsingular limiting system

For a scalar function $h$ write $[h]=Lh(u)+h(v)$. The four smooth real equations in the four unknowns $(u,v)$ are
$$
 \begin{aligned}
 (1-\tau^4)[s^2]-(L+1)&=0,\\
 [D_j(\cdot)(U\cdot)_j]&=0\quad (j=1,2),\\
 [(U\cdot)_1^2-(U\cdot)_2^2-4\tau^2 z s]&=0.
 \end{aligned}
$$
The first fixes the zero-frequency eigenvalue of $LA^2+B^2$. The two middle equations ensure equality between the opposite frequency classes by canceling the odd terms of the square. The last equation equates the class averages, using $D_1^2-D_2^2=-4\tau^4 z s$. The square target then follows from the trace, since $\operatorname{tr}(A^2)=\operatorname{tr}(B^2)=q(q-1)$. This reasoning applies to the actual field values $\tau>0$.

Now regard $\tau,\alpha,\beta$ as independent real parameters. At $\tau=0$ choose a unit $\alpha+i\beta$ with $\alpha\beta\ne0$. Then $z=1$ and $s_u=(u_2^2-u_1^2)/4$. The middle two equations become $\operatorname{diag}(1,-1)U(Lu+v)=0$, so eliminate $v=-Lu$. Writing $w=Uu$, the two remaining equations are
$$
 (L+L^4)s_u^2=L+1,\qquad (L+L^2)(w_1^2-w_2^2)=0.
$$
Take $w=(r,r)$ with $r>0$. Then $s_u=\alpha\beta r^2$, and
$$
 r^4=\frac{L+1}{(L+L^4)(\alpha\beta)^2}.
$$
The Jacobian in $(u,v)$ is invertible. After the invertible linear elimination above, the difference equation has nonzero derivative in the direction $(1,-1)$ in $w$-space and zero derivative along $(1,1)$. The first equation has radial derivative $4(L+1)/r\ne0$. By the real implicit function theorem, solutions persist for all parameter triples close to $(0,\alpha,\beta)$, still in the domain of the square roots. We only use the resulting solutions at triples coming from fields.

## Field subsequence

For $f=1$ direct evaluation gives
$$
 G_5(\chi_5)=\sqrt5,\qquad
 g_1=\big(-2\sin(4\pi/5)+2i\sin(2\pi/5)\big)/\sqrt5,
 \qquad g_1^2=(-1-2i)/\sqrt5.
$$
In particular $|g_1|=1$ and $g_1^6=(11+2i)/(5\sqrt5)$ is nonreal, so $g_1^3$ has both components nonzero. The classical Hasse–Davenport lifting relation gives $g_f=g_1^f$ and $G(\chi)=\sqrt q$ for odd $f$. For a reference and a separate formalization of the lifting law see [Cslib Frontier, HasseDavenport](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/NumberTheory/GaussJacobiAndWeil/HasseDavenport.html), which cites H. Davenport and H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen Fällen*, J. Reine Angew. Math. **172**, 151–182. This project does not import that development.

For completeness, take a nontrivial multiplicative character $\xi$ on $\mathbb F_5$ and the additive character $\psi_5(t)=e^{2\pi i t/5}$. Weight a monic polynomial $P=X^n+c_{n-1}X^{n-1}+\cdots+c_0$ of positive degree by $w(P)=\xi((-1)^nc_0)\psi_5(-c_{n-1})$, and put $w(1)=1$. The weight is multiplicative. For every degree at least two the sum of weights is zero by independence of the two coefficients. The series of weights is consequently $1+G_5(\xi)T$. Factor it as the Euler product over monic irreducibles using unique factorization. The coefficient of $T^f$ in its logarithmic derivative multiplied by $T$ is
$$
 \sum_{\deg P\mid f}\deg(P) w(P)^{f/\deg P},
$$
where $P$ runs over monic irreducibles. This equals the lifted Gauss sum since the $\deg P$ roots in the extension contribute that power of the weight by the norm and trace formulas. The linear series gives the same coefficient as $(-1)^{f-1}G_5(\xi)^f$, proving the needed formula.

By compactness of the circle, choose unbounded positive integers $k$ with $g_1^{6k}\to1$. For example take differences of suitably spaced indices of a convergent subsequence of powers of $g_1^6$. Then $f=3+6k$ gives $g_f\to g_1^3$ while $\tau\to0$. All sufficiently late members of this subsequence therefore satisfy the claim by the nonsingular limiting system.

## A comparison with the elementary parameter filters

Take $m=217=7\cdot31$. The prime $2m-1=433$ gives a reversing Paley seed by the parent construction. The preceding argument supplies infinitely many dimensions $d=217\cdot5^f$. They satisfy $d\equiv1\pmod4$, $3\nmid d$, $7\parallel d$ and $3\parallel(2d-1)$ since $5^f\equiv-1\pmod9$. In particular neither $d$ nor $2d-1$ is a prime power or a sum of two squares, and $2d-1$ is not a nontrivial perfect power. Moreover the only prime-power divisors of $d$ congruent to $3\pmod4$ are 7 and 31. Neither can exceed twice its cofactor. This avoids the direct skew prime-power multiplier criterion of the parent project. These comparisons do not exclude constructions outside the stated tests.

GPT-6, used through OpenAI Codex, developed and wrote this supplementary argument. It concerns an infinite subsequence and does not settle FR-09.

## Elementary alternative by a Turyn power

The support pattern is the one in R. J. Turyn, *On C-matrices of arbitrary powers*, Canadian J. Math. **23** (1971), 531–535, and [Glazyrin, §4, Theorem 5](https://arxiv.org/html/2608.16116v1#S4). The extra choices below control a fourth-root signal and its pointwise square simultaneously. See [Fallon and Iverson on conference signals](https://arxiv.org/abs/2610.09169) for background.

Let $G$ be a finite abelian group of order $q$ with normalized Fourier operator $\mathcal F$ using positive characters and the factor $1/\sqrt q$. Suppose $f$ on $G$ and $h$ on the dual vanish at zero, have fourth-root values elsewhere, and are odd under negation. Assume
$$
 \mathcal F f=g h,\qquad \mathcal F(f^2)=h^2,\qquad |g|=1,\quad \Re(g)\Im(g)\ne0.
$$
Powers of functions are pointwise. On $G=\mathbb F_5$ take $f=\eta_5$, $h=\bar\eta_5$, $g=g_1$ as above. We have $\mathcal F\bar f=-\bar g\bar h$ since $h$ is odd. Write $I$ for the indicator of zero and $J$ for the constant one. Then $\mathcal F I=J/\sqrt q$ and $\mathcal F J=\sqrt q I$.

On $G^3$ take
$$
 f'=-f\otimes f\otimes\bar f+f\otimes I\otimes J+I\otimes J\otimes f+J\otimes f\otimes I.
$$
The supports partition the nonzero triples. All coordinates nonzero activate the first term. Otherwise a nonzero triple has exactly one cyclic transition from a nonzero coordinate to a zero coordinate, activating exactly one other term. The transform of the first term has coefficient $-g^2(-\bar g)=g$. Thus
$$
 \mathcal F f'=g h',\qquad
 h'=h\otimes h\otimes\bar h+h\otimes J\otimes I+J\otimes I\otimes h+I\otimes h\otimes J.
$$
The dual supports partition the nonzero triples by the opposite transition. Both signals are odd, and have fourth-root values off zero. Squaring $f'$ eliminates signs and replaces both $f$ and $\bar f$ by $f^2$ because their pointwise squares agree. Disjointness eliminates all cross terms. Transforming gives exactly $(h')^2$ by dual disjointness and cancellation of paired factors $\sqrt q$ and $1/\sqrt q$. Iteration gives orders $5^{3^k}$ with the same $g_1$.

In fact every odd exponent $r$ works. Take all length-$r$ cyclic words in $W,I,J$ in which every $I$ is immediately followed by $J$ and every $J$ immediately preceded by $I$. Each word has $k$ occurrences of $W$ with $k$ odd. In their natural index order replace the first $(k+1)/2$ by $f$ and the remainder by $\bar f$. Multiply the tensor by $(-1)^{(k-1)/2}$ and sum over words to define $f_r$. For a nonzero tuple each maximal run of zero coordinates requires alternating letters $I,J$ starting with $I$, since the preceding nonzero coordinate cannot carry $I$. A run of odd length consumes the next nonzero coordinate as a $J$. Every other nonzero coordinate must use $W$. Thus exactly one word contributes. The all-zero tuple admits none because an odd cycle cannot be tiled by pairs $IJ$.

On transformation the $I,J$ letters interchange. Reversal of cyclic order converts the swapped words back to the original rule, proving disjointness in frequency. For each word the coefficient becomes
$$
 (-1)^{(k-1)/2}g^{(k+1)/2}(-\bar g)^{(k-1)/2}=g.
$$
Consequently $\mathcal F f_r=g h_r$ where $h_r$ uses the swapped letters and the same choices of $h,\bar h$ without signs. Both signals are odd, and squaring the disjoint sums as above proves $\mathcal F(f_r^2)=h_r^2$.

The Fourier reduction uses only these identities, vanishing at zero, oddness and the fourth-root alphabet. Substitute $f_r$ for $\eta$ and $h_r$ for the dual values $\bar\eta(k)$. The nonzero dual classes have equal sizes since the sums of $h_r$ and $h_r^2$ vanish by evaluating the inverse transforms at zero. Thus the same regular limiting system applies as $q=5^r$ tends to infinity through odd exponents. This proves the claim for **every sufficiently large odd exponent**, with $g=g_1$ throughout. In the arithmetic comparison choose $r=3^k$ for $k\ge1$ or any $r\equiv3\pmod6$.

## Future direction for arbitrary quartic fields

The following proposed extension remains outside the claims of this note. For each fixed $L>1$ one might handle every sufficiently large prime power $q\equiv5\pmod8$. Keep $G(\chi)=\epsilon\sqrt q$ with $\epsilon=\pm1$. Set $p=|\alpha\beta|$, $h=q^{-1/2}$, $\delta=h/p$ and $e=\operatorname{sgn}(\alpha\beta)$. The classical identity $G(\eta)^2=G(\chi)J(\eta,\eta)$ gives $2p\sqrt q=|\Im J(\eta,\eta)|\ge1$, since the Jacobi sum is a Gaussian integer of norm $q$, a nonsquare. Hence $\delta\le2$.

For the case $p\to0$, try the variables
$$
 a=U(r+pb,r-pb)^T,\quad u=a/\sqrt p,\quad
 z=\tfrac12\sum_j\sqrt{1-\delta a_j^2},\quad
 s=((\alpha^2-\beta^2)rb+e(r^2-p^2b^2))/z.
$$
Use capital letters $(R,B)$ for the second pair. In this notation the proposed regularized equations, with the bracket convention above, are
$$
 (1-p^2\delta^2)[s^2]=L+1,\quad
 [zr-\epsilon p^3\delta^2 s b]=0,\quad
 [zb-\epsilon p\delta^2 s r]=0,\quad
 [rb-\epsilon p\delta z s]=0.
$$
At $p=0$ take $b=B=0$, $r>0>R$. Then $z=\sqrt{1-\delta r^2}$, $Z=\sqrt{1-\delta R^2}$. The last two equations have determinant $L(zR-Zr)\ne0$ in $b,B$. For $\delta>0$ the other equations become, with $x=\delta r^2$, $y=\delta R^2$, $F(t)=t^2/(1-t)$,
$$
 L^2x(1-x)=y(1-y),\qquad L F(x)+F(y)=\delta^2(L+1).
$$
The smaller root $x=x(y)$ satisfies $x\le y$ and $|x'|\le1/L^2$. Hence the last left side increases strictly from zero to infinity with derivative at least $(1-1/L)F'(y)>0$. At $\delta=0$ the two equations in $r,R$ become $R=-Lr$ and $(L+L^4)r^4=L+1$. These calculations suggest a compactness argument using regular limiting solutions. This proposal needs a separate audit of the simultaneous limiting equations before use.
