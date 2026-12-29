# Two restrictions on a first defective tangential join

Supplement to the [obstruction note](obstruction.md), 29 December 2026. These are conventional arguments. They have no Lean verification or claim of priority. The notation, assumptions and earlier incidence calculations are those of the note. We work over the complex numbers. In particular $s=r-1$, $T$ is the sum of the affine tangents at $s$ fixed general sites, $m=\dim X$ and $\delta>0$ is the first deficiency of the weak test. Ordinary independence holds through rank $r$.

## A degree obstruction

In the conormal space $P=\mathbf P(T^\perp)$ let $D_i$ be the closure of the image in $P$ of the general velocity incidence with site $i$ distinguished. Thus for $i=1$ we require a direction $[v]$ at the first site with $H D^2 f_1(v,-)=0$ and $W$ of maximal rank. Let $h_0$ be the generic Hessian corank at a fixed site for $H$ general in $P$. This number is the same at each site by symmetry. If $D_1$ is a divisor, then
$$
             m-h_0\ \ge\ 4(\delta-h_0)(r-1)+2.
$$
In particular if the general Hessians in $P$ are invertible, a divisorial failure requires $m\ge 4r-2$.

**Proof.** Write $K_j=\ker H D^2 f_j$, $h_j=\dim K_j$ for $H$ general on $D_1$. For fixed sites, the incidence is an open set in a projective bundle over the velocity space of dimension $m-1$. Each velocity imposes $m-\delta$ independent conditions on $P$. The general fiber after forgetting velocity has dimension $h_1-1$, since maximal rank is open in the projective kernel. Consequently $D_1$ is irreducible of codimension $h_1-\delta$. The $D_i$ are pairwise distinct. At a general such hyperplane precisely the distinguished site satisfies $c_i<h_i$, by the obstruction note. These general-incidence properties hold for fixed general sites by dominance and constructibility.

If the codimension is one, $h_1=\delta+1$ and $c_1=\delta$. We have $h_0<h_1$. Otherwise the general points of $D_1$ would meet the open set of $P$ with minimal corank. On that open, the projective kernel bundle projects openly, and the nonempty open subset with $W$ maximal would have dense image in $P$.

Allow the sites to move again. Let $L$ annihilate the tangent to the affine cone over the hyperplane image of the full incidence at $H$. Its dimension is
$$
      s+\sum_j h_j + c_1 - \delta.
$$
Indeed the incidence with projective hyperplanes has dimension $N-r-1+\delta$. Its general fiber over $H$ has dimension $c_1+h_1-1+\sum_{j\ne1}h_j$ by the tangent equations and smoothness in the obstruction note. On passing to the affine cone the image dimension increases by one. Differentiating the incidence equations shows $f_j,Df_j(K_j)\subset L$, where for $f_j$ we mean its span. By ordinary independence and $c_1=\delta$ these spaces span all of $L$, so $L\subset T$.

Now fix $H$. Along the smooth incidence fiber $L$ stays fixed. At an ordinary site every $u\in K_j$ integrates to a motion, and the kernel spaces have locally constant dimension. Differentiate $Df_j(k)$ for a local section of these kernels taking the value $k$ at the site. The term involving the derivative of $k$ belongs to $T$ at the original point. We obtain
$$
        D^2 f_j(K_j,K_j)\subset T \quad(j\ne1).
$$
At site one the same argument uses the $c_1$-dimensional space of possible first-site motions $R\subset K_1$, yielding $D^2 f_1(R,K_1)\subset T$. Thus for any $H'\in T^\perp$ the restriction of $H'D^2f_j$ to $K_j$ is zero at ordinary sites and has rank at most one at the distinguished site.

At one fixed label choose a nonzero principal minor of size $p=m-h_0$ in the Hessian linear system on $P$. Such a minor exists because a basis of the quotient by the radical of a general symmetric form can be selected from the coordinate vectors. At a general point of $D_i$ the coordinate space of the minor meets the full kernel in dimension $k\ge h_j-h_0$, where $j$ denotes this fixed label. In a basis beginning with that intersection, the corresponding rows and columns of the minor vanish at $H$. Along $H+tH'$ the upper $k$ by $k$ block has linear coefficient of rank at most $b$, with $b=0$ at an ordinary site and $b=1$ at the distinguished site. A congruence within that block makes all but at most $b$ rows of its coefficient zero. Expansion of the determinant therefore costs at least $2k-b$ powers of $t$. At a general smooth point with a transverse general line this bounds the multiplicity of the irreducible factor defining $D_i$.

This first gives $p\ge 2(\delta-h_0)s+1$ by summing the multiplicities over the distinct divisors. We claim that $m-\delta>1$. When $\delta>h_0$ it follows from this bound and $s\ge2$. Otherwise $m-\delta=p>0$ and the zero diagonal of a Segre Hessian forces its nonzero rank to be at least two.

Finally, none of the divisors can be linear. At fixed sites the general tangent to $D_i$ lifts to a velocity-incidence tangent by generic smoothness. Differentiating $HD^2f_i(v,v)=0$ shows that its hyperplane variation kills $D^2 f_i(v,v)$. If $D_i$ were linear, $B_i(v,v)$ would lie in a fixed line of $V/T$ for general $v$. This contradicts differential rank $m-\delta>1$ of the quadratic map. Each factor thus costs degree at least two, giving the stated inequality. $\square$

This argument has no degree conclusion when $D_i$ has codimension greater than one. In particular a bound on the degree of a hypersurface cannot be used to count its positive-codimension subvarieties in this way.

## A single binary or ternary mode cannot support the kernel

At general data no nonzero $w\in\ker B_1(v,-)$ is supported on just one mode of size two or three. Other modes can have arbitrary sizes. This is a statement about the projected second derivative, with the other sites still present.

**Proof.** Write the singled-out factor as $E$ of dimension $n$, let $Y$ be the remaining Segre of dimension $t=m-(n-1)>0$ in $\mathbf P(V')$, and write the sites as $\theta_j\otimes y_j$. Write $T'_j$ for the affine tangent at $y_j$. Let $C_j=E\otimes T'_j$ and denote its image modulo $T$ by $e_j$. The ordinary tangent at $j$ is
$$
          E\otimes y_j + \theta_j\otimes T'_j.
$$
The mixed second derivative modulo $T$ is exactly the quotient map
$$
    (E/\langle\theta_j\rangle)\otimes(T'_j/\langle y_j\rangle)\to e_j .
$$
The pure-mode hypothesis means that for general $z\in T'_1/\langle y_1\rangle$ the map $w\mapsto w\otimes z\bmod T$ has nontrivial kernel.

First quotient by $E\otimes\sum_{j\ne1}T'_j$, then by the first ordinary tangent. A nonzero $w$ forces a general $z$ to lie in $\sum_{j\ne1}T'_j+\langle y_1\rangle$ before these quotients. Project the cone over $Y$ away from $\sum_{j\ne1}T'_j$ with the other sites fixed. Its general differential has rank at most one. In characteristic zero its image closure is therefore an irreducible cone of dimension at most one. It spans the quotient of $V'$ since $Y$ is nondegenerate. An irreducible cone of dimension at most one over the complex numbers is a line or a point. Hence $\sum_{j=1}^s T'_j=V'$. In particular the $e_j$ together span $V/T$, whose dimension is at least $m+1=n+t$ by ordinary independence at rank $r$.

For $n=2$ the mixed map must vanish by linearity and generality of $z$. By label symmetry all $e_j$ vanish, a contradiction.

For $n=3$ the contractions form a linear space of matrices of rank at most one with a two-dimensional domain. Such a space either has a common kernel line or a common image line. Indeed, a sum of two simple matrices whose two pairs of factors are both independent has rank two. Starting from one nonzero matrix, if some second matrix changes one factor line, every matrix must share the other factor line with both. Thus $\dim e_j\le t$ in the kernel case and $\dim e_j\le1$ in the image case. At general data the dimensions are positive and equal for all labels by symmetry and spanning. Moreover $e_i\ne e_j$ for every $i\ne j$, since otherwise general ordered-pair symmetry would force all images to coincide.

Set $M_j$ equal to the restriction of $T^\perp$ to $C_j$. This is a nonzero space of forms on the displayed tensor product. For each $i\ne j$ the restriction to $C_j$ of $T^\perp\cap C_i^\perp$ is nonzero because $e_j\not\subseteq e_i$. Importantly, this latter space of restrictions is independent of $\theta_i$, since adding $C_i$ to $T$ absorbs all dependence on $\theta_i$.

If $\dim e_j=1$, these restrictions all equal the line $M_j$. Otherwise we are in the common kernel case and all forms in $M_j$ have their first factor in a unique covector line in $(E/\langle\theta_j\rangle)^*$. Every nonzero restricted space still determines that same line. In either case the resulting line is independent of each $\theta_i$, $i\ne j$, separately. These line assignments are rational on an open set by constant-rank elimination. Replacing the coordinates one at a time by independent general choices shows joint independence of the other $\theta_i$.

Now use the subgroup of $\operatorname{GL}(E)$ fixing $\theta_j$. The line would have to be invariant, by equivariance and the independence just proved. The group induces the full general linear group of a two-dimensional quotient. Its dual has no invariant line, and neither does a direct sum of copies of that dual, since a nonzero coordinate projection of such a line would be invariant. This is the required contradiction. $\square$

This reasoning does not rule out mixed-mode kernel directions or a vector supported on one larger mode. It does not establish the weak test.
