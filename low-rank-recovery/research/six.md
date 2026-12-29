# Nineteen explicit size-six measurements and reflection of pencils

Proof map and semantic audit, 2026-12-29. All paths below are relative to
the RA-17 project. The mathematical arguments are in
[the integer pencils section](../code/examples/explicit.tex) and
[the reflection section](../code/examples/reflection.tex).

## Reproduce the checks

~~~sh
python3 code/examples/emit_six.py | diff - lean/RA17/Six/Rows.lean
python3 -B code/examples/verify.py code/examples/six.json
lake build RA17.Six
~~~

The Python tools use only the standard library. The generator translates
the sparse list of rows to expressions in matrix entries. The proof does
not rely on correctness of the generator, supplied inverse or verifier.
The first command establishes the connection between the JSON rows and
the Lean source by direct text comparison. Lean proves theorems about
the resulting expressions. Each principal theorem has a #print axioms
command in its defining module. Only propext, Classical.choice and
Quot.sound appear in the build.

## Precise conclusions

Write $M(d,c)$ for the largest dimension of a linear subspace of real
square matrices of size $d$ with every nonzero matrix of corank below $c$.
The general recovery definitions are audited [here](recovery.md).

* RA17.Six.min_rank proves rank at least three over the reals for **every**
  nonzero $u\in\mathbb R^{17}$ in the displayed pencil.
* RA17.Six.dim_range, highRank and seventeen_le prove linear dimension
  exactly 17 for its image and $M(6,4)\ge17$. RA17.Six.mu_six and
  exists_nineteen give $\mu_{\mathbb R}(6,1)\le19$ and existence at 19.
* RA17.Six.nineteen is an actual list indexed by Fin 19 of unrestricted
  real matrices of size six. RA17.Six.measure_nineteen identifies the
  trace pairing with the explicit coordinate formulas. RA17.Six.ker_nineteen
  identifies the entire kernel with the range above. RA17.Six.uniform_nineteen
  proves equality of **any two** real matrices of rank at most one with
  equal measurements. The zero matrix belongs to this quantifier.
* The matching lower bound for 19 is external to this formal argument.
  See the [source audit](literature.md) on Holden and on Yang and Wang.
  No claim of first discovery of the integer 19 is made.

## From the pencil to uniform injectivity

All module names in this paragraph are under RA17.Six. Pencil defines
the input ordering. In zero-based coordinates $u_0,u_1$ are diagonal
entries of $H$, and the third diagonal is their negative sum. The three
upper-triangular entries $H_{01},H_{02},H_{12}$ use successive
real and imaginary pairs from $u_2$ through $u_7$. Coordinate $u_8$
is $a$. The last eight coordinates are successive real and imaginary
pairs for $x,y,z,t$. With $b=(x,y,z)^T$, the linear and antilinear
parts are $A=H+iaI$ and $B=[b]+2i(S(b)-tG)$ as in the paper.
The real matrix in Factor is explicitly
$$
\begin{pmatrix}
\Re(A+B)&\Im(B-A)\\
\Im(A+B)&\Re(A-B)
\end{pmatrix}.
$$
This is the real map $v\mapsto Av+B\overline v$ in real-then-imaginary order.

1. RA17.Six.factor in Factor takes a real rank bound of two and produces simultaneous complex
   factorizations $A=UV^*, B=UV^T$ with $U,V$ both $3\times2$.
   Real rank zero and one are included by the padded rank factorization.
   The lemma shift_zero uses a complex kernel vector for $A$ and the
   Hermitian identity to force $a=0$. The lemma common_kernel uses the
   zero product $[U\ V][V\ {-U}]^*=0$ to give a common nonzero vector for
   the kernels of $B,B^T$.
2. Binary uses the skew part to prove $Bb=0$, then $b_j\in\{0,t\}$.
   When $b=0$, scalar_zero forces $t=0$. The principal block deleting
   coordinate $j$ has determinant zero when $b_j=0$ and otherwise
   $-D_s b_j^2$ with $D_s=31,15,11$ for support size $s=1,2,3$.
   The Python checker uses the restricted determinant on the real
   plane normal to the binary vector, extended to complex scalars,
   with $t=1$. It equals the sum of the principal minors, $-sD_s$.
3. Minor proves the skew-determinant identity for arbitrary two-row
   restrictions, including singular factors. For a corresponding
   principal pair $A', B'$ and $\sigma=B'_{12}-B'_{21}$ it gives
   $\sigma\overline{\det B'}+\overline\sigma\det A'=0$.
   Thus $\det A'=D_s |b_j|^2$ when $b_j\ne0$. When $b_j=0$,
   both determinants vanish by multiplicativity. Every principal
   minor of order two of $H=A$ has nonnegative real part.
4. RA17.Six.herm_zero_params in Pencil proves by real coordinate
   inequalities that this forces all eight parameters of $H$ to vanish.
   The invariant behind the calculation is that these minors sum to
   $-\operatorname{tr}(H^2)/2$. Kernel then eliminates every remaining
   parameter. In particular the pencil is injective.
5. Rows checks the explicit right inverse of the sensing map as well as
   its vanishing on every pencil value. The top-level Six module uses
   rank-nullity and the general kernel criterion to prove uniformity.
   The file Rows is generated. None of the other modules need generation.

## Reflection and sign symmetry

The general lemmas below live in RA17.Reflection. They are included via
RA17.Six. The variable $k$ here denotes the number of pencil parameters.
A design of order $N$ is a **linear** map $D$ satisfying
$D(x)^TD(x)=\|x\|^2I$. No nonlinear section is used.

* RA17.Reflection.maximum_image in Compression proves a maximal-rank perturbation lemma for
  finite real matrices. If the rank of $A+tB$ never exceeds that of $A$,
  then $B\ker A\subseteq\operatorname{im}A$. For $Ax=0$ one appends
  $Bx$ to $A+tB$ and uses closedness of the rank bound at $t=0$.
  The imported theorem Matrix.isClosed_setOfPred_rank_le is from
  TauCeti.LinearAlgebra.Matrix.Rank.Closed.
* Theorem compression realizes every linear pencil $P$ of size $d$ in
  $k\ge1$ variables as $Q D(x)G$, with $G$ injective, whenever $dk\le N$.
  A table with columns $D(e_i)g_j$ has full column rank for some
  $g_1,\dots,g_d$. Otherwise a maximal-rank table would be onto by the
  perturbation lemma applied to a nonzero kernel vector. A table with at
  most $N$ columns cannot be both onto and noninjective. The argument
  that there exists a table of full rank needs only nonsingularity of
  $D(x)$ for $x\ne0$.
* Theorem reflected_pencil gives a single linear pencil $F$ of size
  $N-d$ satisfying $\dim\ker F(x)\le\dim\ker P(x)$ for **all**
  $x\ne0$. Specifically, use $F(x)=RD(x)^TZ$ with $Z$ an injection
  into $\ker Q$ and $\ker R=\operatorname{im}G$. If $F(x)y=0$,
  then $D(x)^TZy=Gv$ for a unique $v$ with $P(x)v=0$.
  This defines an injection on kernels. The theorem is existential.
  For rational $D,P$, a reproducible conventional procedure is to
  enumerate integer frames by increasing height until the table has
  full column rank, then perform the remaining choices by rational
  elimination. A nonzero maximal minor is a nonzero polynomial, so the
  frame search terminates. This algorithmic observation is separate
  from the Lean statement.
* Theorem reflection transfers $k\le M(d,c)$ into $k\le M(N-d,c)$
  when $dk\le N$ and $c\le N-d$. The latter condition guarantees the
  reflected pencil remains injective. Theorem reflect_mod uses repeated
  diagonal copies of $D$ and gives the transfer $a\to b$ when
  $N\mid a+b$, $ak\le a+b$ and $c\le b$.
* Theorem eventual_symmetry proves that for fixed $c,k$ and any such
  design of positive order $N$, there exists $B$ such that $a,b\ge B$
  and $a\equiv\pm b\pmod N$ imply $k\le M(a,c)$ iff $k\le M(b,c)$.
  The cutoff is existential and depends on first occurrences.
  [Yang and Wang, Theorem 1.5(b) and Section 7.3](https://hexagonmath.org/pdf/2612.01101v1#page=29)
  establish eventual dependence on a residue modulo a power of two
  by direct extension. The argument here adds invariance under negation
  and a finite transfer rule. The theorem alone does not identify which
  residue classes occur. No priority claim is made.
* Theorems minus_six and plus_six give $17\le M(256s\pm6,4)$ for
  positive $s$ on the negative side and nonnegative $s$ on the positive
  side. Theorems mu_minus_six and mu_plus_six translate these into
  $\mu_{\mathbb R}(d,(d-4)/2)\le d^2-17$. The negative class uses
  reflection since $6\cdot17\le256s$. The positive class uses ordinary
  extension. These are upper bounds and are also covered by the
  existence theorem of Yang and Wang.

## Development record

On 2026-12-29 the first proof used a moving plane and a determinant sign
on each of seven supports. This is the route behind the independent
exact checker. For formalization, the simultaneous two-column
factorization suggested in the project review eliminated the need to
develop a library for planes in complex three-space. The adjugate
identity then gave a coordinate proof on all principal blocks. While
studying propagation, compressing a large design followed by applying
its transposed pencil gave the sign reflection. The maximal-rank
argument replaced a generic-dimension argument in the choice of frame.
