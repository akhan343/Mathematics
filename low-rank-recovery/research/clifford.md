# Orthogonal designs, signed measurements and sums of minors

This is a semantic audit of the [Clifford development](../lean/RA17/Clifford.lean). On 2026-12-29 the command below rebuilt it under the project pins. A transitive axiom check of all 217 declarations in these five modules found only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build RA17.Clifford
```

The results are constructive upper bounds and transport rules. The orthogonal designs are classical Hurwitz–Radon constructions. The neighboring-size argument is also known, for example in [Yang and Wang, Theorem 1.2 and Proposition 7.1](https://hexagonmath.org/pdf/2612.01101v1). See the [literature audit](literature.md) for the distinction between the classical theorem about nonsingular spaces due to Adams, Lax and Phillips and the harder question of a bound on spaces permitting some singular matrices. No priority claim is made for these constructions.

## The input and algebraic certificate

In [Design.lean](../lean/RA17/Clifford/Design.lean), `RA17.Clifford.Design k d` packages a real linear pencil $A$ on $k$ independent parameter positions and the universal identity

$$
  A(x)^T A(x)=q(x)I_d,\qquad q(x)=\sum_{i=1}^k x_i^2.
$$

For $d>0$ the identity implies injectivity of the pencil. The file proves the reverse product identity, full rank at every nonzero parameter, and $\det(A(x))^2=q(x)^d$. The rank argument applies rank submultiplicativity to the Gram matrix. It does not evaluate the determinant numerically.

The scalar seed is $A(x)=[x]$. The two-dimensional seed is the join of two scalar seeds. The four- and eight-dimensional arrays are given in full by `quaternionTable` and `octonionTable`. These are signed coordinate linear forms. Their Gram identities are checked by polynomial identities after splitting each of the finitely many entries. In particular, the proof does not require any associativity of octonion multiplication. For designs $A(x)$ and $B(y)$ of orders $d,e$, the operation `Design.join` forms

$$
  C(x,y)=
  \begin{pmatrix}
  A(x)\otimes I_e&I_d\otimes B(y)\\
  -I_d\otimes B(y)^T&A(x)^T\otimes I_e
  \end{pmatrix}.
$$

The two factors act on different indices, so the cross terms in $C^T C$ vanish. The two diagonal blocks are $(q(x)+q(y))I_{de}$. A fixed relabeling by product and sum equivalences identifies the output with a matrix on $2de$ indices. Thus joining with the octonion seed adds eight parameters and multiplies order by sixteen. Inflation by $s$ uses $A\otimes I_s$.

## Explicit measurement matrices

[Pattern.lean](../lean/RA17/Clifford/Pattern.lean) tracks additional data for the signed designs. The procedure below describes the exact measurements in `Pattern.tests` up to a permutation of the rows.

1. Mark one occurrence of each coordinate $x_i$ with coefficient $+1$. For the scalar, quaternion and octonion arrays these are the first column. For a join, move the two lists of marks to the top left and top right blocks respectively, choosing the first diagonal entry in the unused identity factor. For inflation choose the first diagonal entry of the new identity factor.
2. Denote the marked position of $x_i$ by $p_i$. Any two equal positions would give the same coordinate on every vector, so these positions are distinct. For an arbitrary input matrix $X$ read $z_i=X_{p_i}$.
3. At each unmarked position $u$, measure $X_u-A(z)_u$. If the array entry is zero, the measurement matrix is the matrix unit $E_u$. If it is $\sigma x_i$ with $\sigma=\pm1$, use $E_u-\sigma E_{p_i}$. The measurement vanishes everywhere on the pencil. Conversely all such residuals vanishing imply $X=A(z)$, since the marked positions already agree.

`Pattern.collect_ker` verifies that equality of kernels for every enumeration. `Pattern.tests_signed` verifies that the entries of the trace-pairing matrices belong to $\{0,1,-1\}$. The definition chooses a finite index equivalence noncomputably to fix an order. This has no effect on the kernel.

For $a,b,s$ natural, $0\le b<4$ and $s>0$, write $D=2^b16^as$ and $K=2^b+8a$. The [main file](../lean/RA17/Clifford.lean) implements the indicated seed, $a$ joins with the octonion seed, then inflation by $s$. If $s$ is odd then $K=\rho(D)$. The construction also works when $s$ is even. The Lean theorem `family_uniform` states uniform recovery in dimension $D$ at every $2r<D$ using exactly $D^2-K$ signed measurement matrices. The result `hurwitz_radon_le_M` gives $K\le M(D,c)$ for every $c\ge1$. The original problem only uses $c\le D$.

## Transport and examples

[Transport.lean](../lean/RA17/Clifford/Transport.lean) establishes the following facts independently of the special orthogonal designs.

* `Transport.le_M_iff` equates $k\le M(d,c)$ with existence of a $k$-parameter pencil of rank at least $d-c+1$ at every nonzero parameter. It uses an injection into a maximizing space and, in reverse, the range of the pencil.
* `Transport.nearby` gives $M(d,c)\le M(e,b)$ if $c+|d-e|\le b\le e$. Padding by zero rows and columns preserves rank. Cropping to the first $e$ rows and columns loses at most $2(d-e)$ rank when $d\ge e$, by Sylvester's inequality applied twice. The indicated bound on $b$ keeps nonzero parameters from mapping to zero.
* `Transport.synchronize` gives $\min(M(d,c),M(e,b))\le M(d+e,c+b-1)$ for $c,b\ge1$. Both pencils are restricted to the same parameter count. A block diagonal matrix has a nonzero minor obtained as the product of maximal nonzero minors in the two blocks.

Combining these statements, `Clifford.nearby_improvement` shows $\mu(d,r)<d^2-(d-2r)^2$ whenever $|D-d|<d-2r$ and $(d-2r)^2<K$. It covers fixed positive admissible coranks along unbounded sequences by taking $a$ large. The following are standalone Lean upper bounds.

| Theorem | Result | Certificate |
| --- | --- | --- |
| `mu_8_3` | $\mu(8,3)\le56$ | Eight-parameter order-eight pencil |
| `mu_16_7` | $\mu(16,7)\le247$ | Octonion and scalar join |
| `mu_24_11` | $\mu(24,11)\le568$ | Three repeated order-eight blocks |
| `mu_255_126` | $\mu(255,126)\le65008$ | Seventeen-parameter order-256 design cropped by one |

These inequalities alone supply no matching topological obstruction. In particular `mu_16_7` proves only the construction side of the prior exact count.

## Unordered minors and rational coercivity

[Minors.lean](../lean/RA17/Clifford/Minors.lean) defines `RA17.Minors.F p X` by summing the squares of the order-$p$ minors with both subsets enumerated increasingly. This is the user's polynomial evaluated at the matrix argument. The theorem `multiplicity` proves

$$
 \operatorname{minorPower}(p,X)=(p!)^2 F_p(X).
$$

Indeed the indexing type of embeddings is equivalent to a permutation paired with a size-$p$ subset. Each reordering changes the determinant only by a sign. Theorem `pos` gives $F_{p+1}(X)>0$ exactly when $\operatorname{rank}X>p$. Theorem `pencil` shows that positivity away from zero is equivalent to injectivity of the parameter map together with the rank condition on every nonzero member of its range.

Theorem `rational_margin` applies to any prescribed real linear pencil $P$ with finitely many parameters. Positivity off zero is equivalent to existence of $\varepsilon\in\mathbb Q_{>0}$ with $F_{p+1}(P(x))\ge\varepsilon q(x)^{p+1}$ for every $x$. This uses compactness on the unit sphere, density of rational numbers and homogeneity. The proof allows an empty unit sphere.

For an orthogonal design, the theorem `radial` strengthens this to the identity
$$
 F_p(A(x))=\binom dp q(x)^p.
$$
The $p$th compound matrix has Gram matrix $q(x)^p I$ by Cauchy–Binet, formally supplied by `Matrix.compound_mul` in the pinned Tau Ceti library. Summing the column norms gives the identity. At $p=2r+1\le d$ this supplies a positive integer coefficient, and subtracting that multiple of $q(x)^p$ leaves zero. All statements concern unrestricted real input matrices.
