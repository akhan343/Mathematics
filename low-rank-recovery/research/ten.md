# Explicit integer measurements at all even sizes for rank one

**Conventional proof, 2026-12-29.** The construction gives $4d-5$ trace measurements for unrestricted real rank-one recovery whenever $d=2n$ and $n\ge2$. It gives a 65-dimensional kernel in size ten. Combined with the prior lower bound in [Holden, §5](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra17-continuation-2026-09-13/writeup/main.tex), these counts are optimal when $d=2^j+2$ for $j\ge1$. [Yang and Wang, §5](https://hexagonmath.org/pdf/2612.01101v1) already prove existence by exploiting a circle action. Here we replace general position in that argument by specified integer coefficients. This provides an explicit specialization independent of the universal arithmetic formula. The entries are far too large to print in decimal. The numerical counts, diagonal interpolation method, monomial separation by base substitution and general position argument are prior mathematics. No priority claim is made for the variant below.

This supplement is outside the Lean proof. The small integer systems for $d=4,6$ in the main article have their own Lean proofs. This note does not rely on any numerical experiments.

## Real and complex coordinates

Identify $\mathbb R^{2n}$ with $\mathbb C^n$ by listing all the real parts and then all the imaginary parts. Every real matrix $X=\left(\begin{smallmatrix}P&Q\\ R&S\end{smallmatrix}\right)$ acts uniquely as $z\mapsto Az+B\bar z$, where

$$
2A=P+S+i(R-Q),\qquad 2B=P-S+i(R+Q).
$$

The matrix $X$ has the same rank over the reals as
$M=\left(\begin{smallmatrix}A&B\\ \bar B&\bar A\end{smallmatrix}\right)$ has over the complex numbers. Indeed this is the complex change of basis from $(x,y)$ to $(x+iy,x-iy)$. Use

* $m=4n-3$ separate real tests on $A$, of the form $\sum (a_{ij}\Re A_{ij}+b_{ij}\Im A_{ij})$,
* $s=2n-1$ separate complex linear tests $\sum (u_{ij}+iv_{ij})B_{ij}$, taking both real and imaginary parts.

There are $R_0=m+2s=8n-5$ real tests and $p=2n^2(m+s)$ free real coefficients. Each coefficient belongs to precisely one of the $m+s$ tests. In particular the two real outputs of a complex test share their coefficients.

### The unperturbed tests

Write $E_c(X)$ for the diagonal extension of the top left $c$ by $c$ square. For offset $h=j-i$ fit the first $\ell=\max(c-|h|,0)$ consecutive values by the polynomial of degree less than $\ell$ and evaluate it at all $n-|h|$ positions. Use zero when $\ell=0$. This is [the interpolation rule](recovery.md), also meaningful for complex entries. Its coefficients are integers by the binomial formula there and their absolute values are at most $n^n$ by the product formula for Lagrange interpolation. The extension commutes with adjoint.

Write $A=H+iK$ with $H=(A+A^*)/2$ and $K=(A-A^*)/(2i)$ Hermitian. The unperturbed real tests are $\operatorname{tr}H$ and the independent entries of $2(K-E_{n-2}(K))$ outside the leading square. Use the real diagonal and both real and imaginary parts above it. Their number is $1+n^2-(n-2)^2=m$. The unperturbed complex tests are the $s=n^2-(n-1)^2$ entries of $B-E_{n-1}(B)$ outside the leading square. In the coordinates just described the coefficient vector $x^0\in\mathbb Z^p$ has entries bounded by $2n^n$.

### The integer prescription

Define
$$
 D=(p+1)5^{p-1},\qquad L=\binom{5D+p-1}{p-1},\qquad W=n^{n+4},
$$
$$
 T=2+L!\,W^{DL}+2^{20n^2\,3^{2n}},\qquad E=(D+1)^{p-1}.
$$

Number the coefficients starting at zero. Use $x_j=x^0_j+T^{-(D+1)^j}$ for $0\le j<p$. Multiply all tests by $2T^E$. Their trace-pairing matrices now have integer entries. In the three row types these matrices are respectively

$$
 T^E\begin{pmatrix}a&-b\\ b&a\end{pmatrix},\qquad
 T^E\begin{pmatrix}u&-v\\ -v&-u\end{pmatrix},\qquad
 T^E\begin{pmatrix}v&u\\ u&-v\end{pmatrix}.
$$

They are linearly independent as real tests. Before perturbation the trace test has right inverse the matrix unit in the first position of $H$. Each independent $K$ test has a right inverse with one independent coordinate of $K$ outside the leading square set to $1/2$, all others zero. For $B$ take the real and imaginary matrix units outside its square. These choices give an identity matrix after evaluating the unscaled original tests. Perturbation changes each entry of that identity by at most $2/T$, because each chosen input has sum of absolute coordinate values at most two. Thus the resulting square matrix is strictly diagonally dominant since $T>2R_0$. In particular the common kernel has dimension $d^2-R_0$. For $d=10$ the numbers are $m=17$, $s=9$, $R_0=35$, $p=1300$ and $d^2-R_0=65$.

## Pure inputs survive the perturbation

Suppose a nonzero real matrix of rank at most two passes all tests with output zero. First consider $A=0$ or $B=0$. The other block has complex rank at most one because the two conjugate blocks each contribute their rank. Normalize the nonzero block to Frobenius norm one. The change in each real or complex test has modulus at most $\epsilon=2n^2/T$ by the triangle inequality.

We use the following estimate. Let $Y$ have complex rank at most $k$ for $k=1$ or $2$, all entries of modulus at most one, and
$$
 \max_{ij}|(Y-E_{n-k}(Y))_{ij}|\le \epsilon .
$$
Then every entry of $Y$ has modulus less than $n^{-4}$. Process the $2n-1$ diagonals in descending offset, starting with a bound $t=\epsilon$ on all previously processed entries. At any step $\epsilon\le t\le1$. If $\ell=0$, the new entries already have modulus at most $\epsilon$. Otherwise any $k+1$ entries of the current diagonal form the diagonal of a singular submatrix of order $k+1$. In the determinant expansion every term other than the diagonal product uses some entry at a higher offset. Thus the diagonal product has modulus at most $5t$. At most $k$ entries can exceed $(5t)^{1/(k+1)}$, so at least $\ell$ are bounded by $3t^{1/3}$. At these nodes the polynomial for the diagonal of $E_{n-k}(Y)$ takes values of modulus at most $4t^{1/3}$. Any Lagrange coefficient on any $\ell$ distinct integer nodes from this diagonal is bounded by $n^{\ell-1}$ at any remaining node. Every entry of $Y$ on the diagonal therefore has modulus at most $8n^n t^{1/3}$. Use this as the next bound. Throughout, the bounds are at most

$$
 (8n^n)^{3/2}\epsilon^{1/3^{2n-1}} < n^{-4}.
$$

Indeed $\epsilon\le 2^{-19n^2 3^{2n}}$ by the choice of $T$, and $\log_2 n\le n$. This also justifies inductively that $t\le1$ at each step.

For $A=0$ the estimate with $Y=B$ and $k=1$ contradicts normalization. For $B=0$, take $Y=K$ and $k=2$, since $\operatorname{rank} K\le 2\operatorname{rank} A$. The independent real tests on twice the residual give the required complex bound, and $\|K\|_F\le1$ by $\|H\|_F^2+\|K\|_F^2=1$. We have $|\operatorname{tr}H|\le\epsilon$. Rank at most one implies $\operatorname{tr}(A^2)=(\operatorname{tr} A)^2$. Taking real parts now gives

$$
 1-2n^{-6}\le 1-2\|K\|_F^2=\Re\operatorname{tr}(A^2)
 \le(\operatorname{tr}H)^2\le\epsilon^2,
$$

a contradiction.

## Covering the mixed failures by rational maps

Suppose now $A,B\ne0$. We give an upper cover of the coefficient vectors which could admit such a bad input. Allowing *more* bad inputs in this step preserves the implication needed to prove success.

Write a complex matrix as $\left(\begin{smallmatrix}A&B\\ C&F\end{smallmatrix}\right)$, with the four blocks independent for this argument. Pass from $(a,b)$ to the complex variables $(a-ib,a+ib)$, and from $(u,v)$ to $(u+iv,u-iv)$. Call these pairs $(J,J')$ and $(U,U')$. A real failure would give, using the entrywise bilinear pairing,

$$
 J\cdot A+J'\cdot F=0,\qquad U\cdot B=0,\qquad U'\cdot C=0
$$

for each corresponding test. Initially $F=\bar A$, $C=\bar B$ and the primed coefficients are conjugates. We drop the conjugacy restrictions. The only implications used below are that each of $A,B,C$ is nonzero, the full matrix has rank at most two, and the displayed equations hold.

Choose two distinct rows spanning all rows, with at least one nonzero $A$ entry and one nonzero $B$ entry among the chosen rows. This is possible by first choosing a basis from the top $n$ rows and then extending if necessary. In rank one use any additional row. Multiply the entire matrix by $\lambda\ne0$ and conjugate by $\operatorname{diag}(zI_n,I_n)$ with $z\ne0$. The three groups of equations scale respectively by $\lambda,\lambda z,\lambda/z$. Choose $\lambda,z$ so the two selected entries of $A,B$ become one. The selected rows still span all rows because this conjugation only rescales individual rows and applies an invertible map on the right.

For fixed choices of rows and positions this normalized matrix is parametrized by

* $4n-2$ free entries in the selected rows,
* $2(2n-2)$ coefficients expressing the other rows as linear combinations.

Thus $8n-6$ variables suffice. Each entry is a polynomial of degree at most two with coefficient absolute sum at most two. Choose also a position of $C$ with nonzero entry $q$. Solve each of the $m$ equations for the coefficient of $J$ at the pivot of $A$, each of the $s$ equations for the coefficient of $U$ at the pivot of $B$, and each of the $s$ equations for the coefficient of $U'$ at the chosen position of $C$, the last by dividing by $q$. They use disjoint coefficient variables. Together with the $p-R_0$ free coefficients this gives exactly $p-1$ parameters.

Reverting to $(a,b,u,v)$ and subtracting $x^0$ gives a rational map into the $p$ perturbation coordinates with common denominator $2q$. Each numerator and the denominator are Gaussian integer polynomials of degree at most five and coefficient absolute sum at most $W$. Indeed, before reverting the variables each solved coefficient has numerator of degree at most three with at most $4n^2$ units of coefficient mass and denominator either one or $q$. Multiplying each by $q$ where needed and then adding or subtracting a pair costs at most $16n^2$ units. The translation by the base point adds at most $8n^n$. The sharper estimate for an $A$ test uses at most $4n^2-2$ units for the one solved coefficient and one unit for its free partner, hence at most $8n^2$ after multiplying by $q$. For a $B$ test each numerator uses at most $2n^2$ units, hence at most $6n^2$ after clearing the denominator in the pair. Consequently $8n^2+8n^n\le W$ for all $n\ge2$.

## Avoiding every chart at once

For each such rational map substitute the $p$ output coordinates into all monomials of degree at most $D$ and clear the denominators by $(2q)^D$. There are more columns than rows in the resulting coefficient matrix, since

$$
 \frac{\binom{D+p}{p}}{\binom{5D+p-1}{p-1}}
 =\frac{D+p}{p}\prod_{j=1}^{p-1}\frac{D+j}{5D+j}
 \ \ge\ \frac{D+p}{p}\,5^{-(p-1)}>1.
$$

Here the number of rows is at most $L$, counting all monomials of degree at most $5D$ in $p-1$ variables. Each coefficient is a Gaussian integer of modulus at most $W^D$ by submultiplicativity of the coefficient absolute sum. Select a maximal independent set of columns and one further column. Solving the dependence on independent rows and multiplying by the pivot determinant gives a nonzero Gaussian integer relation with coefficients bounded in modulus by $L!\,W^{DL}$. This follows by the determinant expansion. The relation holds on all rows because the chosen columns span. It gives a nonzero polynomial of degree at most $D$ in the perturbation vector, vanishing everywhere on the chart with $q\ne0$.

At the prescribed perturbation, distinct monomials have distinct powers of $1/T$ by base-$(D+1)$ expansion. The first nonzero term after dividing out its power of $1/T$ has modulus at least one. All later terms together have modulus at most $L!\,W^{DL}/(T-1)<1$. Thus no chart contains the chosen perturbation, completing the proof. In particular no phase choice or assertion about almost-everywhere injectivity substitutes for a uniform test.

## Reproduction

From the project root use Python 3.10 or later with the standard library.

~~~sh
python3 -B code/ten.py 10 > /tmp/ra17-ten.json
python3 -B code/ten.py --test
~~~

The generator outputs the actual integer measurement matrices in symbolic form using the common $D,L,W,T,E$ above. An entry $[b,h]$ represents $bT^E+\operatorname{sgn}(h)T^{E-(D+1)^{|h|-1}}$. The nonzero signed label $h$ records the perturbation index plus one and its sign. Both indices of every real output matrix are zero-based. The tests check dimensions, the unperturbed row formulas and the signs and multiplicities in the conversion to trace matrices. Their scope is the transcription of the formulas. The mathematical guarantee is the argument above.

The [literature audit](literature.md) records the distinction between conventional lower bounds and machine-checked results, with the prior sources and precise rank-one family.

