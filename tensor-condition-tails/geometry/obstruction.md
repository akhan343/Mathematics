# A Hessian obstruction at a first failure of the tangent test

Research note, 29 December 2026. This is a conventional argument with no claim of Lean verification or priority. The tangent test is Pullagurla's. The dimension argument uses generic smoothness and the fiber dimension theorem over the complex numbers, as in the main paper. The obstruction concerns a sufficient test for TR-05. Failure of that test alone would have no implication for finiteness.

Let $X$ be the projective Segre of dimension $m$ in $\mathbf P(V)$, where $\dim V=N$. Write $f_j=f(x_j)$ in local affine product charts, $U_j$ for the chart coordinate space, and $T_j=\langle f_j,Df_j(U_j)\rangle$ for the affine tangent. Assume ordinary tangent independence at rank $r$, which follows under the hypotheses of the paper. Suppose $r$ is the **first** rank at which the weak test fails, so $r\ge3$. For $r-1$ general points and a general nonzero velocity $v\in U_1$ put
$$
T=\sum_{j=1}^{r-1}T_j,\qquad
W=T+D^2f_1(v,U_1),\qquad
\delta=r(m+1)-1-\dim W>0.
$$
Take a general projective hyperplane $H$ containing $W$. At each $x_j$ write $h_j$ for the dimension of the kernel of the Hessian of $Hf$. Let $c_j$ be the local dimension at $x_j$ of the **reduced locally closed stratum** of singular points of $Hf$ with Hessian corank exactly $h_j$.

Then
$$
\delta\le c_j\le h_j,\qquad
c_1<h_1,\qquad
h_j=c_j\quad(2\le j\le r-1).
$$
The ordinary points in this statement have a smooth reduced singular locus of the indicated dimension locally at the general incidence. The distinguished point has extra infinitesimal directions relative to its constant-corank stratum. We do not assert that this stratum is a whole component of the singular locus.

## Moving the sites

Use the map in affine coordinates
$$
(a,v,x_1,b_2,x_2,\ldots,b_{r-1},x_{r-1})
\longmapsto a f_1+Df_1(v)+\sum_{j=2}^{r-1} b_j f_j.
$$
At general parameters its differential has image $W$ and kernel of dimension $\delta$. Projection of this kernel onto the motions of **each** $x_j$ is injective. For the first point this follows immediately by ordinary independence. For $j\ge2$ delete its entire summand, apply the weak test at $r-1$, then restore the value column $f_j$ alone. The general value is outside that smaller fixed proper span by nondegeneracy of $X$.

Along the general smooth fiber the tangent image $W$ is fixed, being the tangent of the image closure at the output. Thus all these moving sites remain singular points of $Hf$ for each fixed $H$ annihilating $W$. At a general joint choice of parameters and $H$ the Hessian ranks are maximal for this incidence, so they remain constant on a neighborhood in the fiber. This proves $c_j\ge\delta$. The linearization of the critical equations gives $c_j\le h_j$.

A related explicit test uses $B_j=D^2f_j\bmod T$. If $B_1(v,w)=0$, write uniquely
$$
D^2f_1(v,w)=\sum_{j=1}^{r-1}(\lambda_j f_j+Df_j(a_j)).
$$
For nonzero $w$ every $a_j$ with $j\ge2$ is nonzero by the preceding injectivity. Write $I=B_1(v,U_1)$. Then
$$
 B_j(a_j,U_j)\subset I\quad(j\ge2),\qquad B_1(w,U_1)\subset I.
$$
Indeed extend $w$ by a local section of the constant-rank kernel bundle and differentiate the displayed equality before passing to the quotient. Variation in $x_j$ gives the first inclusion and variation in $v$ gives the second. In particular the Hessian at $x_1$ kills $v$ and the whole $\delta$-dimensional kernel of $B_1(v,-)$.

## The incidence and its tangent equations

Use the incidence $I$ of the [automatic cubic proof](automatic.tex). Its dimension is $N-r-1+\delta$. At a general point the fiber over $H$ is smooth by generic smoothness in characteristic zero. Its tangent space is computed by linearizing exactly the listed equations, since these cut out a projective kernel bundle on a constant rank open set. For each ordinary site every vector in the Hessian kernel gives a tangent to the fiber, holding all other sites and $[v]$ fixed. The corresponding motions integrate within the smooth fiber. Since the Hessian ranks remain constant locally, this gives $c_j=h_j$ for $j\ge2$. Indeed the projection of the smooth fiber to this site has differential of rank $h_j$, so the reduced singular locus itself is smooth here by the implicit function theorem applied to independent gradient equations.

At the distinguished site write $K=\ker HD^2f_1$ and $C=HD^3f_1$ on $K^3$. The automatic cubic proof gives $C(v,v,v)\ne 0$. Any tangent $u$ to the reduced constant-corank stratum satisfies $C(u,K,K)=0$ by differentiating along this stratum the kernel equations for a local frame of the Hessian kernel. Equivalently this follows directly from the linearized constant-rank minors, using a basis starting with $K$ and an invertible complementary block. Thus $v$ lies outside that tangent, proving $c_1<h_1$.

In fact that stratum's tangent is exactly $\ker C(v,-,-)$ inside $K$. Every $u$ in the indicated kernel lifts to a tangent to the smooth fiber of $I$ over $H$, by solving $HD^2f_1(\dot v,-)=-HD^3f_1(u,v,-)$ as in the paper. Consequently this kernel is the full radical of $C$. As for ordinary sites, the dimension of the tangent image shows smoothness of the reduced stratum. The cubic on the quotient by this radical has invertible Hessian at the class of $v$.

## An obstruction to swapping the distinguished label

At general data, **for every ordinary site $j$ and every nonzero relation $w$ as above** one has
$$
 B_j(a_j,U_j)\subsetneq B_1(v,U_1).
$$
In fact no velocity at $j$ gives equality. To see this, consider the map of the smooth maximal-rank open of $(x_1,\dots,x_{r-1},[v])$ to the Grassmannian via $W$. Its image closure is independent of which label is distinguished, by relabeling the points. By generic smoothness in characteristic zero, over a nonempty open of this image closure the entire morphism is smooth. This statement includes special preimages of a general $W$ provided they belong to the maximal-rank open.

If the displayed images were equal, the configuration with distinguished label $j$ and velocity $a_j$ would belong to that open, mapping to the same general $W$. In this second configuration vary only the now ordinary $x_1$ in direction $v$. The differential of the Grassmannian map vanishes, since the derivatives of the moving columns $f_1,Df_1$ lie in $W$ by its original definition. Thus this displacement integrates along the smooth fiber through the second configuration. It gives a germ of possible new sites with tangent direction $v$ at $x_1$ and affine tangent spaces contained in the original $W$. At fixed general first $r-1$ points these germs would occur for general $v$ if the equality were generically possible, by constructibility of the condition. As in the tangent-cone argument of the paper, the possible new sites are then dense. But $W$ contains all the original $T_i$ and has dimension strictly below $r(m+1)$. Adding a general new site contradicts ordinary independence.

## An obstruction from affine quadratic fibers

For fixed general sites consider the quadratic map $Q(u)=B_1(u,u)$. On a general fiber over the image, $v$ and $-v$ are in distinct connected components. In particular a first failure of the weak test would require **positive-dimensional disconnected** general affine fibers.

Indeed generic smoothness applied to the morphism from $U_1$ to the image closure makes the entire general fiber smooth, with $I_0=B_1(v,U_1)$ equal to the fixed tangent to the image. The class of $D^3f_1(v,v,v)$ in $V/W$ is thus a regular function of $v$ with values in a fixed vector space on that fiber. Its derivative is zero there at general $v$. To see this let $w$ be a velocity in $\ker B_1(v,-)$, hence a tangent to the fiber. As in the fixed-sum argument, $w$ lifts to a motion of the parameters of the sum with $W$ fixed. For a general $H$ annihilating $W$, the motion of $x_1$ stays in the constant-corank singular stratum. Consequently $HD^3f_1(w,v,v)=0$, since $v$ belongs to the Hessian kernel. Varying $H$ proves that $D^3f_1(w,v,v)$ belongs to $W$. This derivative identity, linear in $w$, holds on a dense open of the constant-rank source and hence throughout it, by writing a local kernel frame.

The class is constant on each connected component by characteristic zero and smoothness. Its opposite values at $v$ and $-v$ are nonzero by the automatic cubic theorem. This argument addresses affine fibers. After projectivizing, $[v]=[-v]$.

## Remaining obstruction

The argument does not exclude the indicated incidence. Failure of the weak rank test remains hypothetical, and no finite-mean example has been obtained.

Attempting to iterate the strict rank drop has a concrete difficulty. For a velocity $a_j$ at a second label with smaller image, its contraction kernel is larger. But when differentiating a new dependence involving $B_j(a_j,u)=0$ with respect to a third site, one must differentiate $a_j$ itself. The extra term belongs to the image of $B_j(u,-)$ and need not lie in the smaller image of $B_j(a_j,-)$. Thus a descending sequence of images has not been established.
