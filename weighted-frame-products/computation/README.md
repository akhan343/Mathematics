# Compact certificates for two-circulant conference matrices

The main check uses **integer arithmetic only**. Each witness stores $m=d-1+\lfloor(d-1)/2\rfloor$ small integers. These specify a point on a product of circles. They need not specify a root. A deterministic verifier constructs and checks a lower bound for the least row singular value of the entire Jacobian. This allows a short existence proof on a Euclidean ball, including many free phases. No matrix inverse is part of the input.

## Reproduce the results

Run commands in this directory. Use C++17 with the signed 128-bit integer extension supported by GCC and Clang. The complete check takes substantial CPU time, especially for the largest cases. Memory is quadratic in the largest selected dimension. One direct check, a small batch and the complete archive can be run as follows.

```sh
c++ -std=c++17 -O3 -Wall -Wextra verify.cpp -o /tmp/fr09-check
grep '^221 ' data/low.txt | /tmp/fr09-check 221 221
python3 replay.py /tmp/fr09-check base low
python3 replay.py /tmp/fr09-check
```

An exit status of zero is required. The last command selects each required integer independently, checks every witness, compares against the archived diagnostics, verifies the order-eight exceptional example and checks the arithmetic partition below. Python 3.10 or newer suffices without additional packages. A slower, independent Python implementation forms the exact shifted Gram matrix and recomputes the residual independently of the triangular recursion. It differentiates the two factors of every summand literally, without combining the paired columns. The default tests include dimensions 166, 209, 221, 245 and 256.

```sh
python3 reference.py
python3 reference.py 93 105 133
python3 algebra.py
```

The last program constructs small prime and extension-field Paley matrices and their Fallon–Iverson doubles. It tests each conference equation over the exact ring $\mathbb Z[X]/(X^4+1)$.

## Existence implication

Let $n=d-1$, $h=\lfloor n/2\rfloor$, $m=n+h$. In cyclic coordinates take $a_0=0$, $b_0=1$, $a_{-j}=\bar a_j$ and $a_{d/2}=1$ when $d$ is even. In order, the free entries are $a_1,\ldots,a_h,b_1,\ldots,b_{d-1}$. A stored integer $r=2p+e$ with $e\in\{0,1\}$, $|p|\le D=2^{22}$ represents the anchor
$$
 z=(-1)^e q(p/D),\qquad q(t)=\frac{1+it}{1-it}.
$$
The negative sign gives a second chart. Vary each free entry as $z_k q(t_k)$ with $t\in\mathbb R^m$ and fill the conjugated entries afterwards. The two factors of the fraction defining $q$ are conjugate with nonzero denominator, so $|q(t)|=1$.

Set
$$
 R_s=\sum_{v\in\{a,b\}}\sum_{j=0}^{d-1}v_j\bar v_{j+s}.
$$
Use, in order, the real parts for shifts $1,\ldots,\lfloor d/2\rfloor$ followed by the imaginary parts for shifts $1,\ldots,h$, giving $F:\mathbb R^m\to\mathbb R^n$. The other shifts are conjugates and the half-period correlation is real. The fixed zero shift is $2d-1$. With $A_{ij}=a_{j-i}$ and $B_{ij}=b_{j-i}$, the entries of $AA^*+BB^*$ are $R_{i-j}$. The circulants commute with one another and their adjoints by cyclic convolution. As $A=A^*$, $F=0$ is exactly the square condition for
$$
 H=\begin{pmatrix}A&B\\ B^*&-A\end{pmatrix}.
$$
Every such root proves ETF existence by the Gram reduction.

### Derivative bounds

For $J=DF(0)$, the complex correlation derivative for the positive index $j$ is
$$
 c i\big(v_j\bar v_{j+s}-v_{j-s}\bar v_j\big),
 \qquad c=4\ (v=a),\quad c=2\ (v=b).
$$
Indeed differentiating the two occurrences of a single entry gives $2i$ times the difference. For $a$, the derivative of the conjugate partner has the opposite sign and the difference with $-j$ in place of $j$ is also negated. The contributions therefore add, including when both factors depend on one phase.

Write $u_{v,j}$ for the absolute value of a direction coordinate acting at position $(v,j)$ and use zero for fixed entries. Each coordinate occurs at most twice. Since $|q'|\le2$, $|q''|\le4$, each summand's second differential in directions $u,w$ is bounded in modulus by
$$
 4(u_{v,j}+u_{v,j+s})(w_{v,j}+w_{v,j+s}).
$$
The sum of squares of the first parentheses over the two sequences and all positions is at most $4\sum u_{v,j}^2\le8\|u\|_2^2$. By Cauchy–Schwarz one complex shift costs at most $32\|u\|_2\|w\|_2$. Combining the complex shifts in Euclidean norm gives
$$
 \|D^2F(t)[u,w]\|_2\le 32\sqrt{\lfloor d/2\rfloor}\|u\|_2\|w\|_2
 \le 32\sqrt d\|u\|_2\|w\|_2.
$$
In particular $N(t)=F(t)-F(0)-Jt$ satisfies
$$
 \|N(t)\|_2\le16\sqrt d\|t\|_2^2,\qquad
 \|N(t)-N(u)\|_2\le16\sqrt d(\|t\|_2+\|u\|_2)\|t-u\|_2
$$
by integration along line segments.

There is also a direct proof of the latter inequalities. Use
$$
 q(t)-q(u)=2i(t-u)(1-it)^{-1}(1-iu)^{-1},
$$
where the inverse factors have modulus at most one and their distances from one are at most $|t|,|u|$. Thus the first-order difference error is at most $2|t-u|(|t|+|u|)$. For the product of two entries use
$$
 ab-cd=\tfrac12(a-c)(b+d)+\tfrac12(a+c)(b-d).
$$
Each difference is at most twice its coordinate difference and the corresponding averaged factor differs from its value at the anchor by at most the sum of its two absolute parameters. The product error is bounded by twice the sum of the two coordinate differences in absolute value times the sum of the four absolute parameters. The same Cauchy–Schwarz argument now yields the stated two-point inequality. Taking one argument zero gives the quadratic bound.

### Uniform quantitative implication and free parameters

The two required tests are
$$
 \|F(0)\|_\infty\le1/1024,\qquad
 \|J^T y\|_2\ge\tfrac12\sqrt d\,\|y\|_2\quad(y\in\mathbb R^n).
$$
The second test gives $P=J^T(JJ^T)^{-1}$, $JP=I$, $\|P\|_{2\to2}\le2/\sqrt d$, with range orthogonal to $\ker J$. Fix any $z\in\ker J$ of norm at most $1/256$, including zero. On the closed Euclidean ball of radius $\rho=\sqrt d/512$ in $\mathbb R^n$ use the map
$$
 T_z(x)=x-F(z+Px)=-F(0)-N(z+Px).
$$
All its arguments $z+Px$ have norm at most $1/128$, hence
$$
 \|T_z(x)\|_2\le\sqrt d/1024+16\sqrt d/128^2=\rho,
 \qquad \operatorname{Lip}(T_z)\le (32\sqrt d/128)(2/\sqrt d)=1/2.
$$
Completeness and contraction give one fixed point $x_z$ in this ball. The fixed-point equation is exactly $F(z+Px_z)=0$. This proves existence without any invertibility assertion about a square selection of phase coordinates.

The roots form a quantitative local family. The same bound on $N$ gives
$\|x_z-x_w\|_2\le(\sqrt d/2)\|z-w\|_2$.
Orthogonality then puts the distortion of $z\mapsto z+Px_z$ between 1 and $\sqrt2$. A sharper estimate follows by writing $u=z+Px_z$ and $v=w+Px_w$. The secant bound gives $\|P(x_z-x_w)\|\le\frac12\|u-v\|$. Pythagoras thus yields $\frac34\|u-v\|^2\le\|z-w\|^2$, the bound used in the [formal argument](../analytic.md). Also $\|DF(z+Px_z)P-I\|\le1/2$, so the implicit function theorem gives a smooth graph locally. For every interior $z$ the strict inequality in the argument norm makes $x_z$ interior too. Since $\dim\ker J=h$, this gives an $h$-dimensional patch in the normalized sequence variables. Only local uniqueness in the chosen slice is asserted.

To compare with [Iverson–Jasper–Mixon, Conjecture 34](https://arxiv.org/html/2410.17379v1#S6), restore one common phase on $b$, recoverable from $b_0$. In the Fourier basis $I+H/\sqrt{2d-1}$ consists of $d$ positive semidefinite rank-one blocks of trace two. At each frequency take a smooth local row factor by choosing a strictly positive diagonal entry, its positive square root, and the corresponding off-diagonal entry divided by that root. Multiply each row by its independent phase, then transform the two columns of frequency values back to two circulants. The local inverse recovers $a,b$ from the Gram matrix, each frequency phase from its chosen nonvanishing component, and the graph parameter by inverse Cayley coordinates followed by projection onto $\ker J$. This gives a smooth embedded patch of generating pairs of dimension $h+1+d=\lceil3d/2\rceil$ for each passing certificate. The count concerns generating pairs before quotienting by equivalence.

## Why the integer check is rigorous

The checker truncates the two Cartesian components of each anchor toward zero on the grid $Q=2^{36}$. Each component error is at most $1/Q$, with both inputs and outputs in $[-1,1]$. A component of a product has error at most $4/Q$. The correlation calculation uses integer products without further rounding, so the error per real output is bounded by $8d/Q$. The first integer reported is an upward bound on $Q\|F(0)\|_\infty$.

The derivative formula above gives entry errors at most $32/Q$. The integer matrix $C$ stores these approximations after scaling by $S=2^{16}$ and rounding to nearest. Thus
$$
 \max_{ij}|J_{ij}-C_{ij}/S|\le 32/Q+1/(2S)\le 1/S.
$$
The checked inequality $4096nm\le dS^2$ ensures $\|J-C/S\|_2\le\|J-C/S\|_F\le\sqrt d/64$.

The lower triangle $L$ is computed deterministically by integer rounded Cholesky elimination on $CC^T-(5d/16)S^2 I$. At column $j$ of row $i\ge j$, subtract the dot product in columns $k<j$ of the two rows of $L$ from the target entry. On the diagonal take the integer square root after testing positivity. Off the diagonal round the quotient by $L_{jj}$ to nearest. In both cases subtract $L_{ij}L_{jj}$ to obtain the **exact** residual entry. Add its absolute value to each affected row once. No quality guarantee for the algorithm is assumed. The second integer reported is the maximum absolute row sum, which must satisfy
$$
 \|CC^T-(5d/16)S^2 I-LL^T\|_\infty < d S^2/32 .
$$
Symmetry bounds the spectral norm by this same row sum. Since $LL^T$ is positive semidefinite, $\|(C/S)^T y\|_2^2\ge (9d/32)\|y\|_2^2$. The previous approximation error gives the required bound for $J$, since $\sqrt{9/32}-1/64>1/2$.

### Fixed-width audit

The checker restricts $2\le d\le 2^{14}$, $m<3d/2$. Anchor conversion uses signed 128-bit integers, with numerator at most $2QD^2=2^{81}$ in magnitude. Products of truncated components and sums across all positions stay below $4dQ^2\le2^{88}$, and the smaller derivative expressions and shifts also fit. The scaled Jacobian entries are checked to have magnitude at most $8S$. Their squared row norms are at most $U=64mS^2<2^{53}$. The same bound is checked incrementally on each row of $L$ after testing every new entry is smaller than $2^{28}$ in magnitude. Consequently every partial dot product is bounded in absolute value by $U$ by Cauchy–Schwarz, regardless of vectorization or summation order. Shifted remainders are below $3U$. The square root search requires squares below $2^{56}$, and every divisor is positive. No residual is added to a running error sum already at or above $d S^2/32$, so these additions, too, fit signed 64-bit range. Row offsets fit signed 32-bit range since $n(m+n+15)<2^{30}$. The four-row implementation processes already completed earlier columns before proceeding inside each diagonal block.

## Coverage and division of labor

The full list is organized as follows. A direct certificate also proves the smooth-patch claim above. The algebraic completions are used only for basic ETF existence.

| Files under `data/` | Dimensions | Direct certificates |
| --- | --- | ---: |
| `base` | 2, 3 | 2 |
| `low` | 5 through 512 | 508 |
| `mid`, `high`, `top` | three consecutive batches of 512 through 2048 | 1536 |
| `s1`, `s2`, `s3` | selected odd dimensions from 2049 through 4095 | 562 |
| `x4077`, `x4096`, `x8189`, `x8192` | one additional record per file | 4 |

Every `.txt` record starts with the dimension followed by $m$ signed integers. Each corresponding `.csv` gives the two independently recomputable bounds described above. Search-variable diagnostics in `.search.csv` are not used by either verifier. In particular, they are not the evidence for existence. The input partition and its independent integer checks are in `ranges.py` and `replay.py`. A complete archive has 2612 direct certificates. Of these, 2610 concern dimensions through 4096. The other 1485 cases in $[2,4096]$ follow as below.

* For $d=4$, with $w=e^{i\pi/4}$ take $a=(0,w,1,\bar w)$, $b=(1,\bar w,i,-w)$. Shift one gives $2w-2w=0$, shift two gives zero and shift three follows by conjugation. This is a familiar eighth-root example. Forty starts in the numerical search failed the row-rank test here. That failure indicates no nonexistence conclusion.
* For 1023 even dimensions use [Fallon–Iverson doubling](https://arxiv.org/abs/2312.09975). Given a conference matrix $C$ of order $d$, use blocks $A=C,B=C+iI$. The commuting blocks and $A^2+BB^*=2C^2+I=(2d-1)I$ suffice. These cases use a smaller dimension already treated.
* For 241 odd dimensions use Paley with $q=2d-1$ an odd prime power. On $\mathbb F_q$, let $W_{xy}=\chi(x-y)$, multiplied by $i$ for $q\equiv3\pmod4$, with $\chi$ the quadratic character extended by zero. Then $W=W^*$, $WJ_0=J_0W=0$, $W^2=qI-J_0$ with $J_0$ the all-ones matrix. Indeed, for distinct rows $x,y$, the quotient $(x-t)/(y-t)$ as $t\ne y$ varies visits every field element except 1 exactly once. Hence each off-diagonal row inner product is $-1$. Bordering by ones with corner zero gives the desired Hermitian conference matrix.
* For 220 further odd dimensions take $q=d$ an odd prime power. Use $A=W$ and the following forms of the character constructions in [Iverson–Jasper–Mixon, Example 7 and Theorem 8](https://arxiv.org/html/2410.17379v1#S3). For $q\equiv1\pmod4$ set $B=(1-x)I+xJ_0+iyW$ with $x=(\sqrt{2q-1}-1)/(q-1)$ and $y=\sqrt{1-x^2}$. Then $(q-1)x^2+2x=2$, so
  $$
  BB^*=((1-x)^2+qy^2)I+(2x(1-x)+qx^2-y^2)J_0=(q-1)I+J_0.
  $$
  For $q\equiv3\pmod4$ set $B=xJ_0+yW+iyI$ where $x=\sqrt{2/(q+1)}$, $y=\sqrt{1-x^2}$. Then
  $$
  BB^*=(q+1)y^2 I+(qx^2-y^2)J_0=(q-1)I+J_0.
  $$
  In either case $B$ is unimodular, normal and commutes with $W$. Thus the same block square identity applies. Extension-field indices here need not form a cyclic group.

These counts partition a proof by cases. They do not count previously unknown dimensions or assert that no other method applies. The all-dimension conjecture is not implied by any finite endpoint.

## Independent replay of Colbrook's square certificates

The four public inputs are Matthew J. Colbrook's [11 September 2026 submissions](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11/verification/certificates). Their SHA-256 values are taken from the [independent review](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/verification/reviews/FR-09-review.md). The following optional check uses Python and NumPy. None of the four files is needed for the main archive. Unmodified copies for offline comparison are in [previous](previous/README.md). Run `python3 colbrook.py previous` from this directory. To fetch fresh copies from the pinned public revision, use the following commands.

```sh
mkdir -p /tmp/fr09-colbrook
url=https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/verification/certificates
for d in 166 209 256 1505; do
  name=conference_certificate_d${d}.json
  curl -fL "$url/$name" -o "/tmp/fr09-colbrook/$name"
done
python3 colbrook.py /tmp/fr09-colbrook > /tmp/fr09-replay.json
cmp /tmp/fr09-replay.json data/colbrook.json
```

The model and the square conditions are credited to the [reviewer's exposition of Colbrook's certificate method](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/conference-proof.md). The independent program uses the interleaved shift order of those files. It floors anchor components on the finer grid $Q=2^{80}$ and rounds the Jacobian on $S=2^{22}$. With the stored square matrix $M=N/D_M$, $K=\|M\|_\infty$, the integer residual $f$ on scale $Q^2$ and Jacobian centre $C$ on scale $S$, the product estimates used above give
$$
 a=\|Mf\|_\infty/Q^2+8dK/Q,\qquad
 b=\|I-M C/S\|_\infty+K n/S.
$$
All expressions are rational. The only fixed-width matrix product $NC$ is checked beforehand to obey $\max_i\sum_j|N_{ij}|\max_{kl}|C_{kl}|+D_M S<2^{63}$. Thus all partial sums, individual products and final identity subtractions fit. Every absolute row sum is then accumulated in Python integers.

For each summand, the product rule and $|q|=1,|q'|\le2,|q''|\le4$ give second directional derivative bounded by $16\|u\|_\infty\|v\|_\infty$. This covers coincident coordinates as well as fixed entries. The componentwise total is at most $32d\|u\|_\infty\|v\|_\infty$, yielding the Taylor remainder bound $16d\|u\|_\infty^2$ and Jacobian variation bound $32d\|u\|_\infty$. For $t\mapsto t-MF(t)$, the exact comparisons
$$
 a+br+16dKr^2<r,\qquad b+32dKr<1
$$
therefore give a contraction of the closed radius-$r$ box into itself. Since $b<1$, $MJ$ is invertible by the convergent Neumann series. Both factors are square in this test, so $M$ is invertible and a fixed point solves $F=0$. The archived bounds differ from those in the original review because the grids and enclosures differ.

## Discovery and diagnostics

Exploratory programs used Python 3.15, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0 and mpmath 1.3.0. The integer program was compiled with Apple Clang 21.0.0. Set BLAS thread counts to 1 for discovery. Optional dependencies are listed in `requirements.txt`.

```sh
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 discover.py 5 512 /tmp/fr09-check /tmp/fr09-low
python3 discover.py 2049 3072 /tmp/fr09-check /tmp/fr09-s1 --sparse
python3 probe.py --check
python3 probe.py 2 3 5 6 7 8 11 16 32 64 77 93 105 128 133 165 166 173 209 221 245 256 300 384 512 640 768 896 1024 1280 1505 1536 1792 2048
```

The batch endpoints are in `replay.GROUPS`. Use `--sparse` only for s1, s2, s3. The generator starts from independent random phases with seed $d+100000\cdot\text{attempt}$, minimizing
$$
 \tfrac12\sum_k \left((|\widehat a_k|^2+|\widehat b_k|^2+1)/d-2\right)^2.
$$
This is the frequency form of the complementary equations, also used for Colbrook's discovery. The FFT adjoint computes the gradient without materializing a dense Jacobian at every optimization step. Each attempted witness must then pass the separate integer checker. Different numerical libraries may produce different witnesses.

The optional `probe.py` prints singular values, condition numbers, pseudoinverse norms and inverse diagnostics for a pivoted square subsystem. The `--check` option generates symbolic Jacobians and Hessians in dimensions 5 and 6, then uses a 75-digit Newton corrector along a free phase in dimension 11. These experiments appear in `data/diagnostics.csv` and `data/validation.log`. They are excluded from all pass/fail decisions about existence.

## A restriction on the weighted product

The exploratory script `python3 weighted.py` and its table `data/weighted.csv` concern a separate calculation. Here both circulants are Hermitian, each has zero diagonal and unimodular entries away from it, and the target is
$$
 L A^2+B^2=(L+1)(q-1)I_q.
$$
The program uses direct differentiation of the Fourier eigenvalues and real least squares. It tries 20 starts per pair or stops early at a small residual. Residuals and numerical ranks establish no mathematical conclusions. A failure to reach a small residual even occurs for known feasible pairs.

There is a simple reason to stop trying some parameters. Suppose $q$ is odd and $L=N-1>0$ with $N$ even. Every eigenvalue of $A$ has absolute value at most $M=\sqrt{(L+1)(q-1)/L}$ by positivity of $B^2$. At least one of the positive and negative eigenvalue lists has length at most $(q-1)/2$. The trace vanishes, so the sums of absolute values on the two lists agree and the total is at most $(q-1)M$. Therefore
$$
 q(q-1)=\operatorname{tr}(A^2)\le(q-1)M^2,
$$
which forces $L\le q-1$. Parity improves this to $L\le q-2$, equivalently $N<q$. Thus the size restriction on the weighted product is necessary even without imposing commutation or circulant structure. It has no force as an obstruction for unrestricted FR-09.

At the last possible value $N=q-1$, any conference matrix of order $q+1$ suffices for the pair. Apply a diagonal unitary conjugation to make all off-diagonal entries of its first row equal to one. Its principal core $A$ satisfies $AJ_0=J_0A=0$, $A^2=qI-J_0$. Put $B=J_0-I$. Direct substitution gives
$$
 (q-2)(qI-J_0)+I+(q-2)J_0=(q-1)^2 I.
$$
In particular a reversing conference seed of order $2m$ and any conference matrix of order $2m+2$ are inputs for a product in dimension $m(2m+1)$. This observation uses the separate tensor identity in the parent project.

## Precedents and scope

The two-circulant characterization, smooth families and Newton-type proofs are documented in [Iverson, Jasper and Mixon](https://arxiv.org/abs/2410.17379). The Cayley anchor representation and square-certificate strategy are credited to Colbrook above. Verified positivity and singular-value bounds by approximate factorization are established methods. See S. M. Rump, [Verification of positive definiteness](https://www.tuhh.de/ti3/paper/rump/Ru06c.pdf) and [Verified bounds for singular values](https://www.tuhh.de/ti3/paper/rump/Ru10a.pdf). These programs and the estimates here are an independent implementation for the present problem. The archive is a computer-assisted result with a written mathematical argument. The exact C++ checks and the finite range they certify are **outside the Lean kernel**.

The [quartic multiplier note](quartic.md) records a separate exploratory argument outside the finite checks.
