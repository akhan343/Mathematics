# An octic multiplier for a positive-density subset of primes congruent to 1 modulo 8

**Exploratory note, 29 December 2026.** The argument below uses the support of the Turyn power and the weighted product in this project. It has not been checked in Lean and contributes no inputs to the formal theorems or the finite dimension catalogue. It does not settle FR-09 or cover all primes congruent to $1\bmod8$. No numerical estimate is an input to the argument.

## Statement

Let $\mathcal P$ consist of primes $\ell\equiv9\bmod16$ for which $2$ is a fourth power modulo $\ell$. Examples are $73,89,233$. Let $L>0$ be fixed. Call $q$ admissible if there are commuting Hermitian matrices $A,B$ of order $q$ with zero diagonals, all other entries unimodular, and
$$
 LA^2+B^2=(L+1)(q-1)I.
$$

1. For each $\ell\in\mathcal P$, all sufficiently large **odd** exponents $k$ give admissible $q=\ell^k$.
2. More precisely, an absolute exponent suffices once $q$ is large enough depending on $L$. All $\ell\in\mathcal P$ and odd $k\ge3$ work for $q$ above that threshold.
3. For each $\varepsilon>0$, among $\ell\le X$ in $\mathcal P$, at most $O_{L,\varepsilon}(X^{3/4+\varepsilon})$ primes can fail to be admissible themselves. The set $\mathcal P$ has Dirichlet density $1/16$ among all primes.

The estimates are uniform for $L$ in a compact subinterval of $(0,\infty)$. No explicit threshold is claimed. Given any reversing seed of order $2m$, use $L=2m-1$ to obtain ETFs in dimension $mq$ by the weighted product.

## Fourier data and the arithmetic parameter

Put $\omega=\exp(i\pi/4)$ and take a character $\eta$ of order eight on $\mathbb F_\ell^*$, extended by zero. Then $\eta(-1)=-1$, $\chi=\eta^4$ is quadratic, and $\eta(4)=1$ since $2$ is a fourth power. Write $g_j=G(\eta^j)/\sqrt\ell$, $1\le j\le7$, for normalized Gauss sums with a nontrivial additive character. As in [the field calculation](degenerate.md), $|g_j|=1$ and $g_{8-j}=(-1)^j\bar g_j$. Choose the additive character to have $g_4=1$ by scaling by a nonsquare if necessary. Write $T=g_2$. One has
$$
 g_1g_5=T.
$$
Indeed $J(\eta,\eta)=\eta(4)^{-1}J(\chi,\eta)$ by putting $y=2x-1$ in the Jacobi sum and counting square roots of $y^2$. Apply the usual Gauss–Jacobi identity to both sides and cancel the nonzero common factors.

Take $f$ of modulus one with $f^2=-T$. Write
$$
 i g_1=f(c+i s),\qquad i g_5=f(c-i s),\qquad
 C=c^2-s^2,\qquad S=2cs
$$
where $c,s$ are real and $c^2+s^2=1$. In particular $C+iS=g_1/g_5$. Crucially
$$
 \sqrt\ell\,(C+iS)=J(\eta,\chi)=a+i\sqrt2\,b,\qquad a,b\in\mathbb Z,\quad b\ne0.
 \tag{1}
$$
The Galois automorphism $\omega\mapsto\omega^3$ takes the Jacobi sum to $J(\eta^3,\chi)$, which equals it since $g_3/g_7=g_1/g_5$. Writing the sum in the integral basis $1,\omega,\omega^2,\omega^3$ gives the asserted form because $\omega+\omega^3=i\sqrt2$. Its norm is $\ell$, a nonsquare.

### Lifting without changing the seven phases

For $q=\ell^k$ with $k$ odd, work on the direct product of $k$ copies of the additive group. Let $\mathcal F$ be the product Fourier transform with normalization $q^{-1/2}$. There are functions $F,H$, vanishing at zero and taking eighth-root values elsewhere, both odd under negation, such that
$$
 \mathcal F(F^j)=g_j H^j,\qquad 1\le j\le7.
 \tag{2}
$$
Here the powers are pointwise. For $k=1$ take $F=\eta$, $H=\bar\eta$. For general odd $k$, use the cyclic words in $W,I,J$ from [the Turyn power argument](quartic.md), with $I$ the impulse and $J$ the constant one. The letters $I,J$ occur only in directed adjacent pairs $IJ$, possibly crossing the cut. Read the odd number of $W$ letters in order from the right and alternate $\eta,-\bar\eta$, starting with $\eta$. Sum the corresponding tensors to get $F$. For $H$, exchange $I,J$ and alternate $\bar\eta,\eta$ without signs.

For clarity, the nonzero supports are disjoint and exhaustive on every nonzero tuple. A maximal run of zero coordinates starts with $I$ since it cannot start with $J$ immediately after a nonzero coordinate. It continues by forced alternation, consuming the next nonzero coordinate as a $J$ if the run has odd length. Unconsumed nonzero coordinates are $W$. An all-zero tuple is excluded by odd length, and reversing the order proves the same partition for the dual words. Thus powers can be taken termwise. Each paired contribution from two successive $W$ letters has Fourier scalar $g_j(-1)^jg_{8-j}=1$, leaving one factor $g_j$. Paired $IJ$ contributions have scalar one. This proves (2). Evaluating (2) at zero shows $\sum F^j=0$, and summing the transformed identity gives $\sum H^j=0$. Hence each of the eight classes has equal size away from zero in each domain.

## The operators on the four real classes

Index time classes by $F=\omega^j$ and frequency classes by $H=\omega^{-j}$. Extend a real vector of length four to eight classes either periodically as an even vector, or antiperiodically as an odd vector. Its extension by zero at the group origin will be implicit. Use $\langle v\rangle=\tfrac14\sum_{j=0}^3 v_j$, let $\xi_j=(-1)^j$, and put $P v=v-\langle v\rangle\mathbf 1$.

On nonzero frequencies, the transform of an even vector $v$ is $E v-q^{-1/2}\langle v\rangle\mathbf 1$. Here $E$ kills constants, fixes $\xi$ and acts on the remaining two-dimensional space by
$$
 d(Ev)=T\overline{d(v)},\qquad d(v)=(v_0-v_2)+i(v_1-v_3).
$$
Indeed (2) for $j=2$ gives the reflection on the cosine and sine components. Thus $Wv=\xi E(\xi v)$ preserves the mean, kills $\xi$, and satisfies $d(Wv)=\bar T\overline{d(v)}$.

On nonzero frequencies the transform of $i v$ for odd $v$ is $Uv$ for a real orthogonal involution $U$. In complex coordinates $X=(v_0+i v_2,v_1+i v_3)$ it is
$$
 X\longmapsto f
 \begin{pmatrix}c&\omega s\\\omega s&-i c\end{pmatrix}\bar X .
 \tag{3}
$$
To check this, complexify the real coordinates and extend the formula complex-linearly. On the two modes $(\omega^j)_j,(\omega^{5j})_j$ the input coordinates $X$ vanish and the corresponding complexification of $\bar X$ is $(2,\pm 2\omega)$. Formula (3) gives $2 i g_1(1,\bar\omega)$ and $2 i g_5(1,-\bar\omega)$ respectively, as required by (2). The conjugate modes give the rest. Orthogonality and involutivity also follow immediately from the symmetric unitary matrix in (3).

## Exact equations and their limit

Write $t=q^{-1/4}$. Use a positive scale $\rho$ chosen below and $\tau=t\rho$. For real vectors $u,v$ of length four, define the two Hermitian signals by the same formula, once with $u$ and once with $v$,
$$
 a(u)=\xi\sqrt{1-\tau^2 u^2}+i\tau u,\qquad
 b(u)=-\frac{\xi u^2}{1+\sqrt{1-\tau^2u^2}} .
$$
All vector operations in these formulas are pointwise. The even part is $\xi+\tau^2 b(u)$. Use zero at the group origin. The signals have modulus one elsewhere for $\tau$ small and the variables bounded. Their convolution matrices commute. The Fourier levels of the first, normalized as before, are
$$
 \rho^2(1-t^4)\langle b(u)\rangle,\qquad
 \xi+\tau^2 M(u)+\tau Uu,\qquad
 M(u)=E b(u)-t^2\langle b(u)\rangle\mathbf1 ,
$$
at zero and on nonzero classes respectively. For any expression write $[R]=L R(u)+R(v)$. Use eight real equations
$$
 \begin{aligned}
 [(\xi+\tau^2 M(u))Uu]&=0,\\
 P[(Uu)^2+2\xi M(u)+\tau^2 M(u)^2]&=0,\\
 (1-t^4)[\langle b(u)\rangle^2]-(L+1)\rho^{-4}&=0 .
 \end{aligned}
 \tag{4}
$$
The first row is four equations. The second is three equations in the mean-zero space, which we identify with the $\xi$ component and the two coordinates of $d$. The first row equates weighted squared levels within opposite pairs, the second equates the pair averages and the last gives the correct zero-frequency value $(L+1)(1-t^4)$. Parseval and flatness then give this value on all other classes too. Undoing the normalization proves the required matrix identity.

At $t=\tau=0$ the first row eliminates $v=-Lu$ with invertible derivative in $v$. Write $x=Uu$, $y=u=Ux$. Since $U$ is orthogonal and $W$ preserves means, the other equations reduce, after dropping a positive factor in the first one, to
$$
 R=x^2-W(y^2)=0,\qquad
 \tfrac14(L+L^4)\langle\xi y^2\rangle^2=(L+1)\rho^{-4}.
 \tag{5}
$$

## A regular root of the limiting equations

Put $X_0=x_0+i x_2$, $X_1=x_1+i x_3$, and define $Y_0,Y_1$ similarly from $y$. The $\xi$ component of $R$ vanishes exactly when $|X_0|=|X_1|$. Set these radii equal to one for now and write
$$
 X_0=e^{i(u_0+v_0)/2},\quad X_1=e^{i(u_0-v_0)/2},\quad
 w=\cos(v_0-\pi/4),\quad j=\cos(v_0+\pi/4).
$$
Thus $w^2+j^2=1$. The remaining two scalar equations have a short complex form
$$
 \frac{d(R)}{\omega e^{iu_0}}
   = 2j e^{-2iu_0}+w(1+C\bar T^2)-iS\bar T^2=0.
 \tag{6}
$$
To check it, $d(x^2)=\omega e^{iu_0}(w+j e^{-2iu_0})$. Squaring (3) componentwise gives
$$
 Y_0^2-iY_1^2=2 f^2 e^{-iu_0}\omega j,\qquad
 Y_0^2+iY_1^2=2 f^2 e^{-iu_0}(\bar\omega Cw+\omega S).
$$
Now $d(y^2)=\Re(Y_0^2)+i\Re(Y_1^2)$ and $f^2=-T$, giving (6). Taking absolute squares in (3) also gives
$$
 \langle\xi y^2\rangle=(|Y_0|^2-|Y_1|^2)/4=Sj/2.
 \tag{7}
$$

The modulus equation for (6) is
$$
 Q(w)=|w(T^2+C)-iS|^2-4(1-w^2)=0 .
$$
This convex quadratic has $Q(0)=S^2-4\le-3$. At least one of $Q(1),Q(-1)$ is at least $S^2$. Choose that endpoint and the root $w$ strictly between it and zero. Then $|Q'(w)|\ge3$ by convexity. Since $|Q'|\le20$ on the interval, $1-|w|\ge S^2/20$. Choose $v_0$ with that $w$ and $j>0$. In particular $j\ge |S|/\sqrt{20}$. Equation (6) now fixes the unit number $e^{-2iu_0}$. Finally choose
$$
 \rho^{-4}=\frac{L+L^4}{16(L+1)}S^2 j^2 .
$$
By (7) this solves (5).

For regularity the angular derivative in (6), viewed as two real output coordinates against $u_0,v_0$, has absolute determinant $|Q'(w)|j$. Indeed at a root, if $B=w(1+C\bar T^2)-iS\bar T^2$, the $u_0$ derivative is $2iB$ and twice the real part of the product of $\bar B$ and the $v_0$ derivative is $Q'(w)j$. The $\xi$ component has a nonzero derivative in the difference of the two radii. Changing their common radius scales $R$ quadratically and the left side of the second equation of (5) quartically. At the root, this last derivative is therefore a positive multiple of $S^2j^2$. Together with the first four eliminations, this proves regularity. The implicit function theorem already proves the first assertion.

## A first uniform estimate

Here are details making the possible deterioration of the limiting inverse harmless for most primes. Take $L$ in a fixed compact subinterval of $(0,\infty)$, and write $\sigma=|S|$. In the eight real coordinates $u,v$, the limiting Jacobian $J$ of (4) has determinant bounded below in absolute value by $c_0\sigma^5$ with $c_0>0$ depending only on the interval. In fact the angular determinant contributes at least $3j$, the radial derivative contributes a constant times $\sigma^2 j^2$, and $j\ge\sigma/\sqrt{20}$. All other factors above are bounded away from zero. These include the change from polar coordinates at unit radii, the change $u\mapsto Uu$, the derivative in $v$ of the first row, and the factor $L+L^2$ in the mean-zero equation. All Jacobian entries are uniformly bounded. Hence $\|J^{-1}\|\le C_0\sigma^{-5}$ by the adjugate formula.

Call the left side of (4) $\Phi_{t,\tau}$ and the limiting root $z_*$. The root stays in a bounded ball since $x$ has norm $\sqrt2$ and $v=-Lu$. On a fixed neighborhood of that ball the expressions are smooth with uniformly bounded derivatives through order two for $t^2,\tau^2$ near zero, treating these squares as independent variables. This follows directly from the positive radicands at the limit, bounded coefficients and compactness. Consequently
$$
 \|\Phi_{t,\tau}(z_*)\|\le C_1(t^2+\tau^2),\qquad
 \|D\Phi_{t,\tau}(z)-J\|\le C_1(t^2+\tau^2+\|z-z_*\|).
$$
Because $\rho\le C_2/\sigma$, the parameter error is at most $C_3 q^{-1/2}\sigma^{-2}$. Thus for some $c_1>0$ the sufficient inequality
$$
 q^{-1/2}\le c_1\sigma^{12}
 \tag{8}
$$
ensures a root. Explicitly choose a small constant $a_0>0$ so $C_0 C_1 a_0\le1/4$, with radius $a_0\sigma^5$ inside the neighborhood. Then choose $c_1$ sufficiently small that $C_0 C_1 C_3 c_1\le\min(1/4,a_0/2)$ and the parameters stay in the asserted domain. On this ball $z\mapsto z-J^{-1}\Phi_{t,\tau}(z)$ has derivative norm at most $1/2$ and displaces the center by at most half the radius. Its fixed point is an exact zero.

For odd $k\ge13$, (1) gives $\sigma\ge\sqrt{2/\ell}$. The ratio of the left side of (8) to $\sigma^{12}$ is at most $\ell^{6-k/2}/64$, tending to zero uniformly as $q=\ell^k$ tends to infinity since $6/k-1/2\le-1/26$. For $k=1$, any exceptional prime $\ell\le X$ satisfies $\sigma<c_1^{-1/12}\ell^{-1/24}$. Thus in (1), $|a|\le\sqrt X$ and $|b|=O_L(X^{11/24})$. Counting integer pairs gives a first $O_L(X^{23/24})$ bound.

## A stronger bound from a free radial variable

The previous estimate loses powers of $\sigma$ by imposing the last equation of (4) inside the contraction. The following variant gives every odd exponent $k\ge3$ for sufficiently large $q$ uniformly in $\ell$, and reduces the prime exceptional set to $O_{L,\varepsilon}(X^{3/4+\varepsilon})$ for every fixed $\varepsilon>0$.

Fix $0<\kappa<1/12$. A sufficient condition for all sufficiently large $q$ is
$
 \frac{q^{-1/2}}{\sigma j^3}\le q^{-\kappa}.
 \tag{9}
$
As above, $j>0$ is taken at the endpoint with larger $Q$ value. We now choose the scale in (4) as $\rho=R/\sqrt{\sigma j}$ with a free $R>0$. Solve the **first seven** equations of (4) together with the normalization $\|Uu\|_2^2=2$. These eight equations involve $R$ only through the two parameters
$
 d_0=t^2=q^{-1/2},\qquad a_0=\tau^2=\frac{q^{-1/2} R^2}{\sigma j}.
$
Write the system as $\Psi(z,d_0,a_0)=0$, with $z=(u,v)$. At the earlier limiting root $z_*$, the Jacobian $J_0$ in $z$ for $d_0=a_0=0$ has inverse norm at most $C_4/j$. Indeed the normalization has constant nonzero derivative in the common radius, replacing the small derivative of the last equation in (5), and the other determinant factors are unchanged.

We give the parameter dependence precisely. There are constants $c_2,c_3>0$, uniform in the phases, and a smooth branch
$
 z=z_*+j\,y(d_0/j^2,a_0/j^2)
$
whenever $|d_0|/j^2,|a_0|/j^2\le c_2$, with $y(0,0)=0$, $\|y\|\le c_3$ and uniformly bounded derivatives up to any fixed finite order. To see this, consider
$
 H(y,D,A)=j^{-1}J_0^{-1}\Psi(z_*+jy,j^2D,j^2 A).
$
It vanishes at the origin and $D_yH=I$ there. Its second and higher derivatives are uniformly bounded on a fixed small box, since each differentiation supplies a factor $j$ or $j^2$ and $\|j^{-1}J_0^{-1}\|\le C_4/j^2$. Its first derivatives at zero are bounded by the identity and the factors $j^2$ for the parameters. The radicands in (4) stay positive on this box. Thus $y\mapsto y-H(y,D,A)$ contracts with constant at most $1/2$ on a small fixed ball, mapping it into itself for sufficiently small parameters. The smooth implicit function theorem applies there since $\|(D_yH)^{-1}\|\le2$. Repeated differentiation gives the uniform derivative bounds by induction, as the highest derivative of $y$ always has coefficient $D_yH$.

Set $D=d_0/j^2$ and $A=a_0/j^2$ just in this paragraph. Condition (9) implies $D\le\sigma j q^{-\kappa}$ and $A\le R^2 q^{-\kappa}$. On the above branch the first signal's mean $m(A)=\langle b(u)\rangle$ is smooth with uniformly bounded derivatives of any fixed order. At $D=A=0$ this mean is $-Sj/4$ by (7). Changing $D$ to $d_0/j^2$ with $A=0$ changes it by at most $O(D)$, so for large $q$ one has $|m(0)|\ge\sigma j/5$.

We need a large enough mean at **some** positive bounded radius. Let $K$ be a fixed positive integer with $\kappa K>1/2$, and sample $R_i=i R_*$ for $1\le i\le K$ with a constant $R_*>0$ to be chosen. The corresponding $A_i$ are proportional to $i^2$. Lagrange interpolation at these points evaluated at zero gives
$
 m(0)=\sum_{i=1}^K \lambda_i m(A_i)+O_{K,R_*}(q^{-\kappa K}),\qquad
 \lambda_i=\prod_{l\ne i}\frac{-l^2}{i^2-l^2}.
$
The error follows by Taylor expansion through degree $K-1$ with the uniform derivative bound, and the weights do not depend on $R_*$. Since (9) implies $\sigma j\ge q^{-1/2+\kappa}$, the error is $o(\sigma j)$. Thus some $i$ has $|m(A_i)|\ge c_4\sigma j$, where $c_4=1/(6\sum|\lambda_i|)>0$.

Multiply the last equation of (4) by $\rho^4$ and put all terms on the left. Its residual extends continuously to $R=0$ with value $-(L+1)$, since the other seven equations with normalization were solved continuously. At the selected sample radius it is at least
$
 (1-t^4) L c_4^2 R_*^4-(L+1),
$
which is positive by first fixing $R_*$ sufficiently large and then taking $q$ sufficiently large. The branch exists on this full interval by (9). An intermediate radius therefore solves all the equations, proving the criterion.

To apply (9), use also $\sqrt\ell\,T^2=J(\eta^2,\eta^2)=a'+ib'$ with $a',b'\in\mathbb Z$, by the same Gauss–Jacobi identity and $g_4=1$. Put $M=\max(|b|,|b'|)$. Using the larger endpoint above gives
$
 20j^2\ge \max\{Q(1),Q(-1)\}\ge |T^2+C|^2+S^2\ge M^2/\ell .
$
The integer $b'^2-2b^2=a^2-a'^2$ is nonzero by (1). Hence $M\gg\ell^{1/4}$. Indeed if $M<\sqrt\ell/2$, then $|a|+|a'|\gg\sqrt\ell$ and $||a|-|a'||\ge1$, while $|b'^2-2b^2|\le 2M^2$. It follows that
$
 \sigma j^3\gg |b|M^3/\ell^2 \gg \ell^{-5/4}.
$
For $q=\ell^k$, $k\ge3$, the left hand side of (9) is therefore $O(q^{-1/12})$, as needed.

Finally take $q=\ell\le X$. Failure of (9) implies $|b|M^3\ll X^{3/2+\kappa}=Y$. Summing $O((Y/|b|)^{1/3})$ choices of $b'$ over $1\le |b|\ll Y^{1/4}$ gives $O(Y^{1/2})$ pairs. For each, the integer factorization
$
 (a-a')(a+a')=b'^2-2b^2\ne0
$
gives $O_\nu(X^\nu)$ possibilities for every $\nu>0$ by the divisor bound, since $|b'^2-2b^2|\le2X$. This bound follows by bounding each prime-power factor $r+1$ in the divisor function by $p^{\nu r}$ for large primes $p$, and by a constant depending on $p,\nu$ times $p^{\nu r}$ for the finitely many small primes. Choose $\kappa/2+\nu<\varepsilon$. Including the finitely many small $q$ gives $O_{L,\varepsilon}(X^{3/4+\varepsilon})$ exceptional primes, as claimed.

## Density and comparison

Apply [Chebotarev's theorem, Theorem 28.9](https://live.ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec28.pdf) to $K=\mathbb Q(\zeta_{16},\sqrt[4]2)$. The degree is 16 because $\sqrt2$ belongs to the cyclotomic field while $\sqrt[4]2$ cannot belong to any abelian extension of $\mathbb Q$, as it generates a nonnormal quartic field. The automorphism $\zeta_{16}\mapsto\zeta_{16}^9$ fixes $\sqrt2$, and has a unique extension fixing $\sqrt[4]2$. This extension fixes all four roots of $x^4-2$ and forms a singleton conjugacy class. For an unramified odd prime, this Frobenius condition is exactly $\ell\in\mathcal P$ since $i$ already lies in the residue field when $\ell\equiv9\bmod16$. The resulting density is $1/16$. A set with counting function $O(X^{23/24})$ has convergent reciprocal sum and hence zero Dirichlet density.

For a comparison with the elementary filters of the project, one may further impose $\ell\equiv8\bmod9$. The density is then $1/96$ by the same argument since $K$ is unramified away from 2, while the prime 3 is totally ramified in $\mathbb Q(\zeta_9)$. With $m=217=7\cdot31$, the Paley prime $2m-1=433$ supplies the seed. For $d=217\ell$, one has $d\equiv1\bmod4$, $3\nmid d$, $7\parallel d$ and $3\parallel(2d-1)$. In particular neither $d$ nor $2d-1$ is a prime power or a sum of two squares, and $2d-1$ is not a higher perfect power. The prime factor $\ell$ is $1\bmod8$, and neither 7 nor 31 exceeds twice its cofactor. These observations compare stated tests only and make no global novelty claim.

## Credit and status

The cyclic support construction is from R. J. Turyn, *On C-matrices of arbitrary powers*, Canadian Journal of Mathematics **23** (1971), 531–535, and [Glazyrin, §4](https://arxiv.org/html/2608.16116v1#S4). The Gauss and Jacobi identities are classical. The proposed contributions here are the phase-preserving use of that support for seven character powers, the regular octic reduction and the exceptional-set estimate for weighted pairs. The linked project formalizes related fourth-root arguments only. This note has not been verified in Lean or independently refereed.

GPT-6, used through OpenAI Codex, developed and wrote this supplementary argument.
