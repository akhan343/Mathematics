# A signed exchange identity at a spectral optimum

This exploratory note was generated with OpenAI Codex. It concerns the real weighted GTZ problem. The argument here is a written proof. It does not establish the conjecture for unrestricted matrices.

## The identity

Suppose the rows of a real matrix $U$ are partitioned into an invertible $r$ by $r$ matrix $B$ and a matrix $C$. Write $d_i^T$ and $c_j^T$ for their respective rows. Let $W_B,W_C$ be diagonal with positive entries $w_i,w_j$ on the respective, disjoint index sets. Suppose
$$
 B^T W_B B+C^T W_C C=I.
$$
The ordinary orthonormal-column setting is obtained by taking every weight equal to one. Put $s=\operatorname{tr}(W_B)+\operatorname{tr}(W_C)$ and $T=CB^{-1}$.

Let $\lambda>0$ be the simple least eigenvalue of $B^TB$, let $x$ be a unit eigenvector, and put
$$
 H=B^TB-\lambda I,\qquad a=Bx,\qquad b=Cx.
$$
Assume that all coordinates of $a$ and $b$ are nonzero. Replacing row $i$ by row $j$ changes the shifted matrix to $H_{ij}=H+c_jc_j^T-d_id_i^T$. Then
$$
 \boxed{\sum_{i,j}\frac{w_j T_{ji}}{a_i b_j}\det H_{ij}
 = (\lambda^{-1}-s)\det{}_+H,}
$$
where $\det{}_+ H$ denotes the product of its nonzero eigenvalues, including the empty product $1$.

To prove this, let $H^+$ be the inverse on $x^\perp$ and zero on $x$. The rank-two determinant formula gives
$$
 \frac{\det H_{ij}}{\det{}_+ H}
 = b_j^2-a_i^2 - (a_i c_j-b_j d_i)^T H^+ (a_i c_j-b_j d_i).
$$
Indeed replace $H$ by the invertible $H+\epsilon x x^T$. The determinant multiplier for this update by $c_j c_j^T-d_i d_i^T$ is
$(1+c_j^T R c_j)(1-d_i^T R d_i)+(c_j^T R d_i)^2$, where $R=H^++\epsilon^{-1}xx^T$. The quadratic terms in $\epsilon^{-1}$ cancel. Multiplying by $\epsilon\det{}_+H$ and taking the limit gives the formula.

The two relations
$$
 Ta=b,\qquad T^T W_C b=(\lambda^{-1} I-W_B)a
$$
follow from the normalization and $B^Ta=\lambda x$. Thus the sum of $b_j^2-a_i^2$ with coefficients $\rho_{ij}=w_j T_{ji}/(a_i b_j)$ equals $r/\lambda-s$. The same two relations and $TB=C$ give
$$
\begin{aligned}
\sum_{i,j}\rho_{ij}(a_i c_j-b_jd_i)(a_i c_j-b_jd_i)^T
 &=C^T W_C C+B^T(\lambda^{-1} I-W_B)B-2C^T W_C C\\
 &=H/\lambda .
\end{aligned}
$$
Taking the trace against $H^+$ gives $(r-1)/\lambda$, as required.

## Consequences and limits

A single exchange strictly improves the least eigenvalue exactly when $\det H_{ij}>0$. In fact $H+c_jc_j^T$ is positive definite and removing one rank-one matrix creates at most one nonpositive eigenvalue. Consequently, if no single exchange improves this basis and all $T_{ji}a_i b_j\geq0$, then $\lambda\geq 1/s$. More generally, any local optimum violating this bound must have at least one strictly worsening exchange with $T_{ji}a_i b_j<0$. The signs can also be read from the ratios of the oriented basis determinants by Cramer's rule.

Suppose a **globally** optimal basis admits independent sign changes of its rows and the remaining rows so that $T$ is entrywise nonnegative. Then $\lambda\geq1/s$ without any simplicity or nonvanishing assumptions. To see this, write
$$
 G=B^{-T}B^{-1}=W_B+T^T W_C T .
$$
Discard zero rows of $C$ and use connected components of the bipartite support graph of $T$ to split this identity into blocks. In the coordinates $y=Bx$, the total weighted energy is $y^T G y$, and the full list of observations is $(y,Ty)$. Thus the optimal squared lower bound for the current selection is the minimum over the component bounds, and replacing rows independently in the components preserves this direct sum. At least one component attaining this minimum has no strictly improving single exchange within the component. Otherwise one could exchange once in each minimizing component and strictly improve the global selection.

For such a component, the corresponding block of $G$ is nonnegative and irreducible, with strictly positive diagonal. Its top eigenvalue is simple with a strictly positive eigenvector by Perron–Frobenius. Apply the identity to the local frame with blocks $G^{-1/2}$ and $TG^{-1/2}$, using the component restrictions of the matrices. The top eigenvector of $G$ gives the least eigenvector of $G^{-1}$, and all coordinates of $a,b$ are positive. This proves the claim with the smaller total component weight, which implies the stated bound. An isolated selected row has squared lower bound $1/w_i$ directly.

The sign condition is restrictive. For example take the real matrix with top block $I_2$ and lower block
$$
 T=\begin{pmatrix}2&2\\2&-1\end{pmatrix}
$$
and normalize the columns on the right, with all weights one. The squared inverse norm for the top selection is $10$, since $T$ has eigenvalues $3,-2$. For the four single replacements $R$ of the top block, $10R^TR-(I+T^TT)$ has negative determinant in every case. Replacing both rows instead gives squared inverse norm $1+\|T^{-1}\|_2^2=5/4$. The example obstructs local exchange reasoning alone. It satisfies GTZ.

The general problem is to control the terms with negative coefficients, which can outweigh the other terms at a local optimum. A proof for all globally optimal bases would need a further argument.
