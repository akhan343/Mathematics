# Quartic multipliers for every sufficiently large prime power congruent to 5 modulo 8

**Status on 29 December 2026.** The [manuscript](../weighted-products.tex) and [Lean uniform theorem](../FR09/Threshold.lean) now establish a single threshold for even seed orders $N>2$ with $L=N-1$, including limits on the coordinate axes and unbounded weights. The stronger extension below to every real $L>0$, including its planar necessity argument without commutation, remains informal. This note contributes no cases to the finite catalogue and does not resolve FR-09.

## Statement

There exists an absolute $Q$ such that for every prime power $q>Q$ congruent to $5$ modulo $8$, and for every real $L>0$, the following are equivalent.

1. $1/(q-2)\le L\le q-2$.
2. There are commuting Hermitian matrices $A,B$ of order $q$, with zero diagonal and entries of modulus one off the diagonal, such that
$$
 LA^2+B^2=(L+1)(q-1)I.
$$
The constructed matrices are convolution matrices on the additive group of $\mathbb F_q$. The proof does not give an explicit $Q$. The necessity of the weight interval holds for every odd order $q\ge3$, even without commutation. We first prove sufficiency for bounded weights by the four real equations of [the proposal](quartic.md). A second rescaling then treats unbounded weights, including the upper endpoint by a direct formula.

It suffices to treat $L\ge1$. For $0<L<1$, use the result for $1/L$, multiply the identity by $L$ and interchange the two matrices.

## Character identities and the discrete parameter

Choose a multiplicative character $\eta$ of order four on the cyclic group $\mathbb F_q^*$ and put $\chi=\eta^2$. Extend both by zero. Then $\eta(-1)=-1$ and $\chi(-1)=1$, since $(q-1)/2\equiv 2\pmod4$. Fix any nontrivial additive character $\psi$. Write
$$
 G(\rho)=\sum_x\rho(x)\psi(x),\qquad
 J=\sum_x\eta(x)\eta(1-x).
$$
The following classical identities are recalled with their proofs to fix conventions. For nontrivial $\rho$, substitute $x=ty$ in the double sum for $|G(\rho)|^2$. The inner sum $\sum_{y\ne0}\psi((t-1)y)$ is $q-1$ at $t=1$ and $-1$ otherwise, so $|G(\rho)|^2=q$. Here the sum of a nontrivial character over its group vanishes by translation. Conjugation gives $G(\bar\rho)=\rho(-1)\overline{G(\rho)}$. Thus
$$
 G(\chi)=\epsilon\sqrt q,\quad \epsilon\in\{1,-1\},\qquad
 g=G(\eta)/\sqrt q=\alpha+i\beta,\quad \alpha^2+\beta^2=1.
$$
In $G(\eta)^2$ group the summands by $s=x+y$. The $s=0$ terms sum to $\eta(-1)\sum_x\chi(x)=0$. For $s\ne0$ use $x=st$ and $y=s(1-t)$ to obtain $G(\eta)^2=G(\chi)J$. It follows that $J\in\mathbb Z[i]$ has norm $q$. Since an odd square is $1$ modulo $8$, $J$ cannot be real.

Define real parameters
$$
 h=q^{-1/2},\qquad p=|\alpha\beta|,\qquad e=\operatorname{sgn}(\alpha\beta),\qquad
 \delta=h/p.
$$
Taking imaginary parts of $g^2=\epsilon J/\sqrt q$ gives
$$
 0<p\le\tfrac12,\qquad \delta=\frac{2}{|\Im J|}\in\{2/n:n\in\mathbb N,\ n\ge1\}.
$$
The discreteness away from zero will be useful for $L=1$.

## Four equations with a regular limit

Write
$$
 U=\begin{pmatrix}-\beta&\alpha\\ \alpha&\beta\end{pmatrix},\qquad
 a=U\binom{r+pb}{r-pb},\qquad
 z=\frac{\sqrt{1-\delta a_1^2}+\sqrt{1-\delta a_2^2}}2,\qquad
 s=\frac{(\alpha^2-\beta^2)rb+e(r^2-p^2b^2)}{z}.
$$
Here $r,b$ are real unknowns and both radicands are required to be strictly positive. Define $Z,S$ and a second vector by the same formulas with $R,B_0$ in place of $r,b$. For any expression $H$ in one pair of unknowns, use $[H]=L H(r,b)+H(R,B_0)$.

For actual field parameters, $U^2=I$ and
$$
 a_2^2-a_1^2=4p\big((\alpha^2-\beta^2)rb+e(r^2-p^2b^2)\big).
$$
Consequently half the difference of the two square roots in $z$ is $\delta(a_2^2-a_1^2)/(4z)=hs$. Define the signal
$$
 c(x)=hs\,1_{x\ne0}+z\chi(x)+i\sqrt\delta\big(a_1\Re\eta(x)+a_2\Im\eta(x)\big).
$$
At $\eta(x)=1,i$ its real parts are $hs+z,hs-z$, respectively the first square root and the negative of the second. Its imaginary parts there are $\sqrt\delta a_1,\sqrt\delta a_2$. The opposite classes give the conjugates. Hence $A_{xy}=c(y-x)$ has the desired entry conditions and is Hermitian. Make $B$ from the second pair in the same way.

The characters $x\mapsto\psi(kx)$ form an orthogonal basis by the character sum identity, simultaneously diagonalizing the two matrices. The eigenvalue of $A$ at $k$, divided by $\sqrt q$, is $h\sum_x c(x)\psi(kx)$. At $k=0$ this is $(1-h^2)s$. For $k\ne0$, the transform of $\eta$ divided by $\sqrt q$ equals $g\bar\eta(k)$ by substitution, and that of $\bar\eta$ equals $-\bar g\eta(k)$. Thus the transforms of $i\Re\eta,i\Im\eta$ are $-\Im(g\bar\eta(k)),\Re(g\bar\eta(k))$ in that normalization. The four nonzero-frequency levels, in pairs indexed by $\eta(k)=\pm1,\pm i$, are
$$
 D_1\pm\sqrt\delta(r+pb),\qquad D_2\pm\sqrt\delta(r-pb),
 \qquad D_1=\epsilon z-h^2s,\qquad D_2=-\epsilon z-h^2s.
$$

Consider the system
$$
 \begin{aligned}
 (1-p^2\delta^2)[s^2]&=L+1,\\
 [zr-\epsilon p^3\delta^2 s b]&=0,\\
 [zb-\epsilon p\delta^2 s r]&=0,\\
 [rb-\epsilon p\delta z s]&=0.
 \end{aligned} \tag{1}
$$
The first equation sets the weighted squared level at zero to $(L+1)(1-h^2)$. Equality within each other pair requires $[D_1(r+pb)]=[D_2(r-pb)]=0$. Subtracting and adding these expressions, dividing respectively by $2\epsilon$ and $2\epsilon p$, gives the second and third equations of (1). The difference of the weighted pair averages of the squared levels is
$$
 [-4\epsilon h^2zs+4\delta p rb]=4h[rb-\epsilon p\delta zs].
$$
Thus all nonzero frequencies have the same weighted squared level. Since each matrix has squared Frobenius norm $\operatorname{tr}(A^2)=\operatorname{tr}(B^2)=q(q-1)$, the trace forces that common normalized value to be $(L+1)(1-h^2)$ as well. This proves the desired identity whenever (1) has a solution in the strict domain. All divisions by $p,\delta,h$ above concern actual fields only.

## Regular solutions for bounded weights

Suppose a sequence of counterexamples exists with $q\to\infty$ and bounded $L\ge1$. Pass to a subsequence with $\epsilon,e$ constant and $L,\alpha,\beta,p,\delta$ converging. At the limit, denoted by the same symbols, $p\delta=0$, $\alpha^2+\beta^2=1$ and $p=|\alpha\beta|$. The sign $e$ is retained even if $p=0$. Treat the real parameters as independent for the implicit function theorem. The expressions in (1) extend smoothly to an open neighborhood of any point with positive radicands, even if $p=0$ or $\delta=0$.

Seek a limiting solution with $b=B_0=0$ and $r>0>R$. At any such parameter limit,
$$
 z=\sqrt{1-\delta r^2},\qquad Z=\sqrt{1-\delta R^2}.
$$
Indeed, if $\delta>0$ then $p=0$, so $\alpha\beta=0$ and both components of $a$ have square $r^2$. For $\delta=0$ the formula holds identically. The last two equations become $[zb]=[rb]=0$. Their derivative with respect to $r,R$ vanishes at $b=B_0=0$, and their derivative with respect to $b,B_0$ has determinant $L(zR-Zr)\ne0$. It therefore suffices to find a regular solution in $r,R$ of
$$
 L\frac{r^4}{z^2}+\frac{R^4}{Z^2}=L+1,\qquad Lzr+ZR=0. \tag{2}
$$
This block argument allows the first two equations to have nonzero derivatives with respect to $b,B_0$.

**Case $\delta=0$.** Set $R=-Lr$ and choose $r>0$ from $(L+L^4)r^4=L+1$. The second equation eliminates $R$ with derivative one, and the derivative of the reduced first equation is $4(L+L^4)r^3>0$.

**Case $\delta>0$ and $L>1$.** Set $x=\delta r^2$, $y=\delta R^2$ and $F(t)=t^2/(1-t)$. On $0<x,y<1$ take $r=\sqrt{x/\delta}$, $R=-\sqrt{y/\delta}$. Then (2) is equivalent to
$$
 L^2x(1-x)=y(1-y),\qquad LF(x)+F(y)=\delta^2(L+1). \tag{3}
$$
This change preserves regularity. The coordinate derivatives are nonzero, and squaring the equality of the positive quantities $Lzr$ and $-ZR$ multiplies its residual by their positive sum. The other residual is scaled by $\delta^2$.

Take
$$
 x(y)=\frac{1-\sqrt{1-4y(1-y)/L^2}}2.
$$
It lies in $(0,1/2)$, with $x(y)\le\min(y,1-y)$. The first equation in (3) eliminates $x$ with nonzero derivative $L^2(1-2x)$. Since $1-4y(1-y)/L^2\ge (1-2y)^2$, we have $|x'(y)|\le1/L^2$. Now $F'(t)=(1-t)^{-2}-1$ is positive and increasing on $(0,1)$. Consequently
$$
 \frac{d}{dy}\big(LF(x(y))+F(y)\big)\ge (1-1/L)F'(y)>0.
$$
This function increases from zero to infinity as $y$ increases from zero to one. The required solution exists and is regular.

**Case $\delta>0$ and $L=1$.** Take $x=y$ with $F(y)=\delta^2$, which has exactly one solution in $(0,1)$. The first equation of (3) has nonzero derivative in $x$ unless $y=1/2$. This exceptional value would imply $\delta=1/\sqrt2$. Every positive subsequential limit of $2/n$ for positive integers $n$ is itself $2/n$, which excludes that value. Thus the branch $x=y$ locally eliminates the first equation, and the remaining derivative is $2F'(y)>0$.

In all cases the full Jacobian in $(r,R,b,B_0)$ is invertible. The implicit function theorem gives a solution of (1) in the strict domain for all sufficiently close parameters. In particular it gives solutions for all sufficiently late terms of the purported sequence of counterexamples. This is a contradiction.

## Unbounded weights up to the endpoint

We now exclude counterexamples with $q,L\to\infty$ and $1\le L\le q-2$. At $L=q-2$ take the signals $\chi$ and $1_{x\ne0}$. Their matrices have squares $qI-\mathbf J$ and $(q-2)\mathbf J+I$, respectively, where $\mathbf J$ denotes the all-ones matrix. The first identity follows from the quadratic Gauss sum above. Hence assume $L<q-2$.

For this argument let $z,s$ be **independent unknowns** and replace the square-root formulas by
$$
 \begin{aligned}
 z^2+h^2 s^2+\delta(r^2+p^2b^2)&=1,\\
 zs&=D rb+e(r^2-p^2 b^2),\qquad D=\alpha^2-\beta^2.
 \end{aligned} \tag{4}
$$
Use the corresponding two equations for $Z,S,R,B_0$. These are sufficient: the two squared moduli $(hs+z)^2+\delta a_1^2$ and $(hs-z)^2+\delta a_2^2$ average to one by orthogonality of $U$ and the first equation. Their difference is $4hzs-\delta(a_2^2-a_1^2)=0$ by the second. Thus (4) allows either sign of each real part, and (1) is still sufficient with these independent unknowns.

Introduce parameters
$$
 T=L^{-1/2},\quad \lambda=\sqrt{L/q},\quad
 P=p+\lambda,\quad n=p/P,\quad m=\lambda/P=1-n,
 \qquad K=1-\frac{L+1}{q-1}.
$$
In particular $0<K<1$, $0<P<3/2$, $h=T\lambda$, $\delta=Tm/n$, and
$$
 1-K=\lambda^2\frac{1+T^2}{1-T^2\lambda^2}. \tag{5}
$$
Set $u=\sqrt T$, $v=\sqrt n$, $w=\sqrt K$. The new eight real unknowns are $a,b',c,d,z,W,f,F$ (here $a$ is a scalar, replacing the earlier use of that letter for a vector). Make the substitution
$$
 \begin{array}{llll}
 r=u^3 v^3 w a,& b=u^5 P w b'/v,& s=T^3 n K f,& z=z,\\
 R=v w c/u,& B_0=u v P w d,& S=F/T,& Z=n K W .
 \end{array} \tag{6}
$$
In what follows use $b'$ only for the rescaled coordinate. A polynomial system sufficient for (1) and (4) is
$$
\begin{aligned}
 z^2+T^8\lambda^2 n^2 K^2 f^2+T^4 m K(n^2 a^2+T^2 P^4 {b'}^2)&=1,\\
 z f&=DTP a b'+e(n^2a^2-T^2P^4{b'}^2),\\
 n^2 K W^2-\lambda^2 T^6 n^2 K f^2+m(c^2+T^2P^4n^2d^2)&=1,\\
 W F&=DTP c d+e(c^2-T^2P^4n^2d^2),\\
 (1-T^2\lambda^2)(T^6n^2K^2 f^2+F^2)&=1+T^2,\\
 z a+K W c&=\epsilon P^2\lambda^2(T^6 K f b'+T^2 F d),\\
 z b'+n^2 K W d&=\epsilon m^2(T^4 n^2 K f a+F c),\\
 T^2 a b'+c d&=\epsilon m(T^2 z f+W F).
\end{aligned} \tag{7}
$$
Here is a direct way to check the substitution. Order the original residuals as (4), its capital-letter copy, then (1), always subtracting the right side from the left. After (6), the first, second, fourth, fifth, sixth, seventh and eighth residuals are the corresponding residuals of (7) multiplied by
$$
 1,\quad T^3 n K,\quad nK/T,\quad L,\quad v^3 w/u,\quad uPw/v,\quad nPK,
$$
respectively. The third original residual is $K$ times the third residual of (7) plus
$$
 \lambda^2(F^2+T^6n^2K^2 f^2)-(1-K),
$$
which vanishes by the fifth equation and (5). In particular the rescaling is valid even for arbitrarily small positive $K$.

Pass to a subsequence with $\epsilon,e$ constant and all the bounded parameters converging. At the limit $T=0$, $K=1-\lambda^2$, $n+m=1$ and $\lambda=mP$. Either $m>0$ or $n=K=1$. At these limiting parameters (7) has the solution
$$
 \begin{gathered}
 z=1,\qquad F=e,\qquad W=c^2,\qquad
 n^2K c^4+m c^2=1,\quad c>0,\\
 a=-K W c,\qquad d=\epsilon m W F/c,\qquad
 b'=\epsilon m^2 F c-n^2 K W d,\qquad f=e n^2 a^2 .
 \end{gathered}
$$
This solution is regular. The first and fifth equations eliminate $z,F$ with derivatives $2$ and $2e$. The fourth eliminates $W$ with derivative $F=e$. After this elimination the third has derivative $4n^2 K c^3+2m c>0$ for $c>0$, and its left side runs from zero to infinity. Finally equations six, eight, seven and two eliminate $a,d,b',f$ in that order, with derivatives $1,c,1,1$. These statements apply also at $K=0$ or $n=0$.

The implicit function theorem for the polynomial system (7) therefore supplies real solutions at all sufficiently late terms of the sequence. The unit equations (4) need no sign restrictions. The constructed matrices again contradict the counterexamples. Since any unbounded sequence of weights admits a subsequence tending to infinity, the two arguments together prove a threshold independent of the admissible weight.

## A sharp necessary weight bound

Here is an elementary geometric bound. If $q\ge3$ is odd and $(x_i,y_i)$ are $q$ real unit vectors in the plane summing to zero, then
$$
 \sum_i y_i^2\ge\frac{q}{q-1}. \tag{8}
$$
For $q=3$ the vectors have pairwise inner products $-1/2$ by squaring $v_i+v_j=-v_k$. Their Gram matrix has nonzero eigenvalues $3/2,3/2$, giving (8).

For $q\ge5$ put $N=q-1$ and suppose $E=\sum_i y_i^2\le 1+1/N$. Index the vectors from $0$ to $N$ and take $X=|x_0|=\min_i|x_i|$. Choose signs $\sigma_i\in\{-1,1\}$ with $x_i=\sigma_i|x_i|$. The sign sum is odd, so
$$
 1\le\left|\sum_i\sigma_i\right|
 =\left|\sum_i\sigma_i(1-|x_i|)\right|
 \le\sum_i\frac{y_i^2}{1+|x_i|}\le\frac{E}{1+X}.
$$
Thus $X\le1/N$. It follows that $\sum_{i>0}y_i^2\le1/N+X^2\le5/16$, and
$$
 \left|\sum_{i>0}\sigma_i\right|\le X+\sum_{i>0}y_i^2<1.
$$
These remaining signs balance. Set $\mu=-y_0/N$, the mean of the remaining ordinates. Then
$$
 \sum_{i>0}(y_i-\mu)^2=E-(1+1/N)y_0^2\le(1+1/N)X^2,\qquad
 \sum_{i>0}(y_i+\mu)^2=\sum_{i>0}y_i^2+3N\mu^2\le17/16.
$$
Using the balanced signs, subtract the same square root $\sqrt{1-\mu^2}$ from every $|x_i|$ for $i>0$. Rationalizing these differences and applying Cauchy–Schwarz gives
$$
 X=\left|\sum_{i>0}\sigma_i\big(\sqrt{1-y_i^2}-\sqrt{1-\mu^2}\big)\right|,
 \qquad
 X^2\le \frac{(5/4)(17/16)}{4(11/16)}X^2.
$$
Indeed each denominator is at least $2\sqrt{11/16}$. The factor is strictly below one, so $X=0$. The variance formula now forces $E=1+1/N$, proving (8). Interchanging the axes gives the corresponding bound on the other energy.

For Hermitian matrices as in the statement even without commutation, put $M=(L+1)(q-1)$. Every eigenspace of $A^2$ is invariant under $A$ and $B$ since $A^2=(MI-B^2)/L$. On each such space pair the real eigenvalues $a_i$ of $A$ and $b_i$ of $B$ in any order with multiplicity. Their squares are constant on that space, so $L a_i^2+b_i^2=M$. Consequently
$$
 (x_i,y_i)=(\sqrt L\,a_i,b_i)/\sqrt M
$$
are unit vectors with zero sum by the vanishing traces. The two energies are $qL/(L+1)$ and $q/(L+1)$ by the entry conditions. Applying (8) to both gives $1/(q-2)\le L\le q-2$. This bound applies to the weighted matrix construction. It does not obstruct arbitrary Hermitian conference matrices.

## Scope

The character identities used here are the classical Gauss and Jacobi sum identities, proved above. The matrix construction applies the Fourier and weighted tensor strategy in [the companion note](quartic.md). A reversing conference seed of order $2m$ gives, by the parent project's tensor identity with $L=2m-1$, ETFs in dimension $mq$ whenever $q$ is a prime power congruent to $5$ modulo $8$ with $q>Q$ and $2m<q$. The threshold is independent of $m$. This result does not cover arbitrary integer multipliers.

GPT-6, used through OpenAI Codex, generated this supplementary proof and reviewed the proposed limiting equations.
