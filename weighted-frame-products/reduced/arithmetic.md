# Exact replay for cyclic pairs with multiplier symmetry

The verifier reads one line per witness on standard input. Run from the project root with a GCC or Clang compiler supporting signed 128-bit integers.

~~~sh
c++ -O3 -Wall -Wextra -std=c++17 reduced/verify.cpp -o /tmp/fr09-reduced
cat reduced/candidates/4103.txt reduced/candidates/4113.txt | /tmp/fr09-reduced
~~~

A record consists of $d,k$ and $m=3k/2$ signed integers in decimal separated by spaces. The checker accepts odd $4097\le d\le8191$ and even $2\le k\le8192$, subject to the orbit count below. The output gives $d,k,\mathrm{up},r,E$ as CSV with no header. Each verified line concerns its own dimension. A batch requires exit status zero and a separate comparison of the list of dimensions with the intended set. All bounds are recomputed from the anchors. The verifier has no numerical library or search-program dependency.

## Reduction to orbits

Write $H$ for the subgroup of units $u$ modulo $d$ such that
$$
u^{f_p}=1\bmod p^a,\qquad f_p=\operatorname{oddpart}(p-1),
\qquad p^a\parallel d.
$$
These conditions select the odd-order Teichmüller units at every factor. For squarefree $d$, this gives exactly the image of powering by the 2-part of $\varphi(d)$, since this power kills the 2-primary component of the units and acts bijectively on the odd component. In the repeated-prime case the exclusion of principal units is deliberate. If $p^2\mid d$, invariance under $1+d/p$ forces $v_{j+d/p}=v_j$ whenever $p\nmid j$. Indeed its $t$-th power is $1+td/p$ modulo $d$, and one can take $tj=1\bmod p$. The real part of the two-sequence correlation at $d/p$ is then at least $2(d-d/p)-2d/p>0$. The full odd-order subgroup would contain this obstructing unit. This argument rules out that symmetry only.

Give $0$ label $0$. Repeatedly take the least unlabelled residue $s$ and give $Hs$ and $-Hs$ the next two labels, in that order. The verifier enumerates the units by trial division and modular exponentiation, checks that assignments are consistent, checks the prescribed number $k$ of nonzero labels and the negative pairing, and checks label invariance under every enumerated multiplier. In particular every nonzero shift has the form $\pm us$ with verified multiplier $u$ and one of the $k/2$ representatives $s$.

Put $D=2^{50}$ and $q(t)=(1+it)/(1-it)$. Decode a signed integer as $2p+e$ with $e\in\{0,1\}$, $|p|\le D$. The corresponding anchor is $z=(-1)^e q(p/D)$. The first $k/2$ anchors describe $a$ at the odd labels in ascending order. The remaining $k$ anchors describe $b$ at all nonzero labels in ascending order. Multiply each free anchor by its own $q(t_j)$, for $t\in\mathbb R^m$. Use the conjugate of the preceding odd-label value for $a$ at each positive even label. Set $a_0=0$, $b_0=1$. This preserves the required moduli because the denominator of $q$ is the nonzero conjugate of its numerator.

For each representative $s$ take the real and imaginary components, in that order, of
$$
R_s(t)=\sum_{v\in\{a,b\}}\sum_{j\bmod d} v_j\overline{v_{j+s}}.
$$
This gives $F:\mathbb R^m\to\mathbb R^k$. Changing indices by the checked permutation $j\mapsto uj$ gives $R_{us}=R_s$, and $R_{-s}=\overline{R_s}$. Thus $F=0$ kills all nonzero shifts. The zero shift equals $2d-1$. The circulant matrices $A_{ij}=a_{j-i}$ and $B_{ij}=b_{j-i}$ commute with each other and their adjoints by cyclic convolution. Also $A=A^*$ and $(AA^*+BB^*)_{ij}=R_{i-j}$. Hence at a root the block matrix with rows $(A,B)$ and $(B^*,-A)$ is Hermitian, has zero diagonal and unit off-diagonal moduli, and squares to $(2d-1)I$. This gives a redundancy-two ETF by the Gram equivalence.

## Exact integer tests

Let $U=2^{53}$ and $S=2^{30}$. Each component of an anchor is a signed ratio with numerator $D^2-p^2$ or $2Dp$ up to sign and denominator $D^2+p^2$. Truncating toward zero after scaling by $U$ gives a component error at most $1/U$ after rescaling. The checker divides magnitudes by long division, retaining the integer part and 53 binary fractional bits before restoring the sign. Both true and truncated components lie in $[-1,1]$. Hence one real component of a complex product has error at most $4/U$. Let $M$ be the maximum absolute integer correlation component computed with these truncated inputs scaled by $U$. Products and sums use the full scale $U^2$. Consequently
$$
\mathrm{up}=\lceil M/U\rceil+8d,\qquad
\|F(0)\|_\infty\le\mathrm{up}/U.
$$

For the Jacobian $J=DF(0)$ the contribution of the free entry at position $j$ to the complex row for $s$ is
$$
ci\left(v_j\overline{v_{j+s}}-v_{j-s}\overline{v_j}\right).
$$
For $b$ sum over all positions with the given nonzero label using $c=2$, by $q'(0)=2i$. For $a$ sum over just the odd label in the pair using $c=4$. Indeed the expression in parentheses changes sign at $-j$ by Hermitian symmetry, and the conjugate parameter has the opposite derivative. This differentiation counts each occurrence, also when both factors depend on the same parameter.

Each reduced entry sums at most $d$ such contributions. Round the sum to nearest on the $1/S$ grid, with ties away from zero, and denote the resulting integer numerator matrix by $C$. The entry and operator errors satisfy
$$
\max_{ij}|J_{ij}-C_{ij}/S|\le32d/U+1/(2S)\le 1/S,\qquad
\|J-C/S\|_2\le \sqrt{km}/S
$$
by the Frobenius bound. Choose $h=2^r$ with the smallest integer $-4\le r\le10$ satisfying the first inequality below and check the second. Failure of either test rejects the record.
$$
1024dk\,\mathrm{up}\le Uh^2,\qquad 4096km\le h^2 S^2.
$$

Set $T=h^2 S^2$. Construct an integer lower triangular matrix $L$ one entry at a time. At $i\ge j$ compute
$$
x=(CC^T)_{ij}-(5T/16)\delta_{ij}-\sum_{t<j}L_{it}L_{jt}.
$$
On the diagonal require $x>0$ and take $L_{jj}=\lfloor\sqrt{x}\rfloor$. Otherwise divide $x$ by $L_{jj}$ and round to nearest as above. Subtracting $L_{ij}L_{jj}$ from $x$ now yields the exact entry of the symmetric residual. Accumulate its absolute value once in each affected row. The four-row optimization applies only when the required earlier rows are complete. The diagonal block proceeds in row order. The last output integer is the maximum absolute row sum
$$
E=\|CC^T-(5T/16)I-LL^T\|_\infty\le T/32.
$$
This test is independent of any approximation guarantee for triangular factorization. The residual has spectral norm at most $E$ by symmetry. Since $LL^T$ is positive semidefinite,
$$
\|(C/S)^T y\|_2^2\ge(9/32)h^2\|y\|_2^2.
$$
The second grid test bounds the Jacobian perturbation by $h/64$. Thus $\|J^T y\|_2\ge(h/2)\|y\|_2$ since $\sqrt{9/32}-1/64>1/2$.

## Why the tests imply a root

Use Euclidean norms throughout this argument. The lower bound makes $JJ^T$ invertible and gives $P=J^T(JJ^T)^{-1}$ with $JP=I$, $\|P\|\le2/h$, as $P^TP=(JJ^T)^{-1}$. For any real $t$ the derivatives satisfy $|q'(t)|\le2$, $|q''(t)|\le4$. In directions $u,w$, one product of two entries therefore contributes a second differential of modulus at most $16\|u\|\|w\|$, including coincident indices. There are $2d$ terms per shift. Combining the $k/2$ complex shifts gives the conservative estimate
$$
\|D^2F(t)[u,w]\|\le32B\|u\|\|w\|,\qquad B=d\sqrt{k}.
$$
For $N(t)=F(t)-F(0)-Jt$, integration on segments gives $\|DN(t)\|\le32B\|t\|$ and $\|N(t)\|\le16B\|t\|^2$.

Fix any $z\in\ker J$ with $\|z\|\le h/(256B)$, including zero. On the closed ball $\|x\|\le h^2/(512B)$ in $\mathbb R^k$, set
$$
T_z(x)=x-F(z+Px)=-F(0)-N(z+Px).
$$
Since $\|z+Px\|\le h/(128B)$ and $\|F(0)\|\le\sqrt{k}\,\mathrm{up}/U\le h^2/(1024B)$, we have
$$
\|T_z(x)\|\le h^2/(1024B)+16B(h/(128B))^2=h^2/(512B),\qquad
\operatorname{Lip}(T_z)\le32B(h/(128B))(2/h)=1/2.
$$
Completeness gives a fixed point $x_z$ with $F(z+Px_z)=0$. In particular a successful check proves existence without interpreting the input anchors as exact roots. This is a conventional exact-arithmetic certificate argument. It does not provide a Lean check of these records.

## Fixed-width bounds

The checker uses 32-bit or wider ordinary integers for indices, signed 64-bit coordinates and matrix entries, and signed 128-bit arithmetic for the following accumulations.

* Products modulo $d$ are below $2^{26}$ before reduction. With $k\le 2^{13}$ and $m=3k/2$, the total number of matrix slots $k(m+k)$ is below $2^{28}$. The flat offsets and row strides fit signed 32-bit indices.
* Validated codes lie in $[-2D,2D+1]$. Component numerators in magnitude and denominators are at most $2^{101}$. Long division doubles a remainder smaller than the denominator, and the accumulated unsigned magnitude never exceeds $U$. This avoids forming the large scaled numerator.
* An integer complex product component has magnitude at most $2U^2$. Partial correlation sums are bounded by $4dU^2<2^{121}$, and partial derivative sums by $16dU^2<2^{123}$. The rounding adjustment $U^2/(2S)=2^{75}$ is safe. We have $\mathrm{up}<2^{69}$ and $1024dk\,\mathrm{up}<2^{105}$. The right sides $Uh^2$ and $T$ use nonnegative shifts $53+2r$ and $60+2r$ of a signed 128-bit one. In particular $2^{52}\le T\le2^{80}$.
* Before storing each entry check $|C_{ij}|<2^{47}$ and $|L_{ij}|<2^{51}$. Partial dot products of $C$ rows are then below $2^{108}$ and those of $L$ rows below $2^{115}$ in magnitude. Hence $|x|<2^{116}$. The square-root bisection uses a strict upper endpoint $2^{60}$ with all trial squares below $2^{120}$. Off-diagonal divisors are positive, and the rounding adjustment is at most $2^{50}$. Each absolute residual is below $2^{117}$. Running row sums are tested after each addition and may never exceed $T/32\le 2^{75}$ before the next addition. These bounds apply even on the path to rejection.

