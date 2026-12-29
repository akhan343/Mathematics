# Real orthogonal matrices with a constraint on opposite entries

This is a sufficient condition for FR-09. The [Lean file](../FR09/RealPair.lean) checks its equivalence with the **restricted** weight-one transposed-pair problem, and proves that solving this condition in every odd order at least three implies the full conjecture. No such unbounded existence theorem is claimed.

## Reduction

Seek a real matrix $W$ of order $d$ with
$$
 W_{ii}=0,\qquad W_{ij}^2+W_{ji}^2=2\quad(i\ne j),\qquad
 WW^\top=W^\top W=(d-1)I .
$$
The normalized matrix $W/\sqrt{d-1}$ is orthogonal for $d>1$. In the Lean file reality is expressed as $W^*=W^\top$ in complex matrices. With $\alpha=(1+i)/2$ and $\beta=(1-i)/2$ put $A=\alpha W+\beta W^\top$. Then $A$ and $A^\top$ are commuting Hermitian matrices with zero diagonal and unimodular off-diagonal entries. The identity $\alpha^2+\beta^2=0$, $2\alpha\beta=1$ gives $A^2+(A^\top)^2=2(d-1)I$. In the other direction $W=\alpha A^\top+\beta A$ has all the required properties. The two-block construction uses $A$ and $B=A^\top+iI$. In particular $A^2+BB^*=(2d-1)I$.

One can also see why there are few independent constraints on orthogonality. If the diagonal and pair conditions hold and the distinct rows are orthogonal, write $WW^\top=(d-1)I+D$ for a diagonal $D$. The diagonal of $W^\top W$ is then $(d-1)I-D$. The pair conditions give $\operatorname{tr}D=0$. Cyclicity of trace gives equal traces of the squares of both Gram matrices. Their diagonal contributions are already equal, so $W^\top W$ is diagonal as well. Comparing $(WW^\top)W$ and $W(W^\top W)$ gives $(D_{ii}+D_{jj})W_{ij}=0$. At least one of each opposite pair is nonzero, hence $D_{ii}+D_{jj}=0$ for every distinct pair. Three or more indices force $D=0$. This observation is supplementary and is not needed to check the inputs.

## Smaller cyclic equations

For $d=2h+1$ choose $h$ unit complex numbers $u_j+i v_j$, and put
$$
 r_0=0,\qquad r_j=u_j+v_j,\qquad r_{-j}=u_j-v_j,\qquad 1\le j\le h.
$$
The diagonal and opposite-pair conditions are automatic for $W_{ij}=r_{i-j}$. The zero-shift correlation is $d-1$ and there are $h$ independent output slots
$$
 F_s=\sum_{j\bmod d} r_j r_{j+s},\qquad 1\le s\le h .
$$
Remaining shifts follow by evenness. The implication from these identities is `RealPair.of_signal` followed by `RealPair.frame`. Equivalently the squared magnitude of each unnormalized Fourier coefficient must be $d-1$. It suffices to impose this on $1,\ldots,h$ because $r$ is real and Parseval determines the missing coefficient. For each of those frequencies the squared magnitude is
$$
 \left(2\sum_j u_j\cos(2\pi js/d)\right)^2+
 \left(2\sum_j v_j\sin(2\pi js/d)\right)^2.
$$
The [numerical search](search.py) uses these frequency equations, then takes two Newton steps with the actual autocorrelations. The program uses the [scientific dependencies](../computation/requirements.txt). The [numerical diagnostics](search.csv) are separate from acceptance.

## Exact certificates

All 100 odd orders from 3 through 201 passed the [standalone Python checker](check.py). This secondary result does not add any new dimensions to the formal list. The computations for this family are external to Lean. To reproduce from the project root, the first two commands need only Python 3.10+. The last two run optional independent discovery in a temporary directory.

```sh
python3 real/check.py > /tmp/real-bounds.csv
cmp /tmp/real-bounds.csv real/bounds.csv
dest=$(mktemp -d)
python3 real/search.py --output "$dest" > "$dest/search.csv"
python3 real/check.py "$dest"/*.txt
```

The first line of each record contains $d$ and $h$ signed coordinates $2p+e$ with $e=0,1$ and $|p|\le D=2^{50}$. The anchor is $(-1)^e Q(p/D)$ with $Q(t)=(1+it)/(1-it)$. The next $h$ lines give the rows of an integer matrix $Z$, with preconditioner $M=Z/V$ at $V=2^{42}$. Deform each anchor by $Q(t_j)$ and let $J=DF(0)$. At zero the derivatives of $r_j,r_{-j}$ in the corresponding variable are $2r_{-j},-2r_j$. The verifier differentiates both factors separately.

With $L=2^{70}$ truncate each $Lr_j$ toward zero to an integer. Call the resulting integer correlation and derivative arrays $f,P$. Then
$$
 \|F(0)-f/L^2\|_\infty\le4d/L,\qquad
 \max_{ij}|J_{ij}-P_{ij}/L^2|\le32/L.
$$
Indeed all exact and truncated coordinates after rescaling have magnitude at most two, so a product costs at most $4/L$. A fixed derivative uses at most four signed products with coefficient two, including coincident occurrences. For $k=\|Z\|_\infty$ and $H=VL^2$, the verified bounds are
$$
 a=\frac{\|Zf\|_\infty+4dLk}{H},\quad b=\frac{\|HI-ZP\|_\infty+32hLk}{H},
 \qquad K=k/V .
$$
Here matrix norms are maximum absolute row sums. As functions of one parameter the three bounds for $r,r',r''$ are $\sqrt2,2\sqrt2,4\sqrt2$ by the Cayley chart. The absolute sum of second derivatives of a product is at most 32. Each component has $d$ products. Segment integration therefore gives the same $16d$ and $32d$ remainder and derivative estimates as in the square criterion of the paper. The [exact bounds](bounds.csv) verify $a+b\rho+16dK\rho^2<\rho$ and $b+32dK\rho\le1/2$. The [abstract fixed point argument](../FR09/Square.lean) proves a zero under the corresponding secant bounds. The specialization, rational encoding and rounding analysis above are written arguments. The maximum of $a$ is below $1.34\cdot10^{-14}$, and the largest $b$ is below $2.54\cdot10^{-10}$.

This construction uses classical circulants, the complementary block method of [Iverson, Jasper and Mixon](https://arxiv.org/abs/2410.17379) and [Colbrook's signed rational chart](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11). It supplies no obstruction to solutions outside the real-matrix conditions.


## Additional exploratory test

Run `python3 real/index_test.py` with the pinned SymPy version for the
[small characteristic-two calculation](../logs/index-test.txt) discussed in
the [research log](../RESEARCH.md). The three output columns are order,
Gröbner basis size and whether the candidate reduces to zero. Its output has
no role in the integer certificate test or in Lean.

The ordinary zero-pattern problem studied by [Bailey and Craigen](https://arxiv.org/abs/1810.08961)
has different requirements. In particular, the opposite-entry equations above
need an argument of their own.
