# Independent audit of the order-four argument

**31 December 2026.** I am the separate Codex AI reviewer `fourcheck`. I reviewed the mathematical argument from the discovery discussion before final typesetting and formalization. This report concerns that argument only. It provides no certification of file hashes, Lean code, higher orders, priority, or external peer review.

**Verdict.** The order-four proof passes my mathematical review with the correction described below. I found a gap in the initial estimate for an edge used in the same direction. The correction uses the larger diagonal in each of two pairs and retains a term in the triangle inequality. The author accepted this change. I derive the corrected estimate explicitly. This argument relies on strict positivity throughout.

## Endpoint and sign checks

For an order-four real matrix $A$ let $p(x)=\det(xI+A)$ and $p_i(x)=\det(xI+A[\widehat i])$, where the hat deletes both row and column. These polynomials use the **plus** sign, so instability corresponds to a root of $p$ in the closed right half-plane. The determinant of $y^2 I+A^2$ is positive for real $y$ by the expansion in principal minors. It equals $|p(iy)|^2$, excluding imaginary roots. Scaling just row $i$ of $A$ by $t$ gives
$$
p_t(x)=t p(x)+(1-t)x p_i(x).
$$
For real $y\ne0$,
$$
\Re\frac{iy p_i(iy)}{p(iy)}
= y^2 ((y^2 I+A^2)^{-1})_{ii}>0.
$$
Indeed $iy(iyI+A)^{-1}=(y^2 I+iyA)(y^2 I+A^2)^{-1}$, and the inverse diagonal is a positive cofactor divided by a positive determinant. Thus no $p_t$ for $0\le t\le1$ vanishes at nonzero imaginary arguments. At zero, $p_t(0)=t\det A$. At $t=0$ the extra root $0$ is simple with derivative $-p(0)/p_i(0)<0$ as $t$ increases. Monicity and continuity of roots with multiplicities give the same open-right-half-plane count for $p_i$ and $p$. In particular an unstable $A$ forces every deleted triple to be unstable. This does not identify the square of a deletion with a deletion from the square.

The cubic of a deletion has coefficients $1,r,m,h$ with $r,m,h>0$. For an unstable deletion its roots are $-x,u\pm iv$ with $x,u>0$ and $v\ne0$, since no nonnegative real or imaginary root is possible. Direct multiplication gives $rm-h=-2u((x-u)^2+v^2)<0$.

## Triangle estimates and possible zero entries

Write $x_{ij}=A_{ij}$, let $a,b,c,d$ be its diagonal, and put $p_{ij}=x_{ij}x_{ji}$ and $m_{ij}=x_{ii}x_{jj}-p_{ij}>0$. Set $s=a+b$. In triangle $123$, let $U\ge V$ denote the products of entries around the two directed cycles, ranked by value. The strict cubic inequality just proved gives
$$
U+V>2abc+s m_{12}+(a+c)m_{13}+(b+c)m_{23},\qquad UV=p_{12}p_{13}p_{23}.
$$
In particular $U>abc$. If $V\le0$, the larger product is unique. If all $p_{ij}$ in the triple are positive then $UV<(abc)^2$ and again $U>V$.

Suppose $p_{13}=-u<0$. I obtain both
$$
U>\max(au,cu),\qquad U>2abc+s m_{12}+ac(a+c).
$$
They hold immediately if $V\le0$. Otherwise exactly one more edge product is negative. For $p_{23}=-w<0$ and $p_{12}>0$, we have $UV<abuw$ and $U+V>au+bw$. Thus $(U-au)(V-au)<0$, giving $V<au<U$. Subtracting $V$ from the displayed sum leaves more than $2abc+s m_{12}+ac(a+c)+cu$. For $p_{12}=-w<0$ and $p_{23}>0$, we have $UV<bcuw$ and $U+V>cu+bw$, so $V<cu<U$. The analogous subtraction leaves more than $2abc+s m_{12}+ac(a+c)+au$. This proves both estimates and uniqueness in every remaining sign case. A zero edge product gives $V=0$, already covered. No division by a possibly vanishing entry is needed to choose the dominant directed cycle.

## Two faces using edge 12 in opposite directions

Relabel so the dominant cycles have products $U=x_{12}x_{23}x_{31}$ and $W=x_{21}x_{14}x_{42}$. Then $p_{12}\ne0$. Suppose $p_{12}>0$. Put $X=\det A[12,34]\det A[34,12]$ using increasing index order. The Cauchy–Binet expansion gives
$$
\det((A^2)[12,12])=m_{12}^2+X+
\sum_{k=3,4}\left(m_{12}(m_{1k}+m_{2k})-s\det A[12k,12k]\right).
$$
The cubic inequality gives $s\det A[12k,12k]>s^2(m_{12}+m_{1k}+m_{2k})$, and $s^2>ab>m_{12}$. Each summand is therefore below $-m_{12}^2$, forcing $X>m_{12}^2$.

On the other hand, $Z=UW/p_{12}>0$ and
$$
ZX=-(Z-p_{13}p_{24})(Z-p_{14}p_{23}).
$$
Each subtracted product is less than $Z$. Nonpositive products are immediate. Two positive factors give a product below $abcd<Z$ since $U>abc$, $W>abd$ and $p_{12}<ab$. For two negative factors use $U>a|p_{13}|$, $W>b|p_{24}|$ in the first product, and $U>b|p_{23}|$, $W>a|p_{14}|$ in the second. Hence $X<0$, a contradiction. Every oppositely used edge must have negative edge product.

## Orientation enumeration

Compare the four dominant cycles with the oriented boundary cycles $123,134,142,243$. An edge is used oppositely exactly when its incident faces have equal comparison signs. Reversing the reference orientation exchanges signs and preserves this criterion.

* If all signs agree, the product of the four dominant products equals the product of the four reverse products. Both use each directed edge exactly once. This is impossible since $U>|V|$ on each face by strict dominance and $U+V>0$.
* In a three-to-one split, label so the dominant cycles are $123,134,142,234$. The products around the first three multiply to $p_{12}p_{13}p_{14}$ times the last. The three edge products are negative, contradicting positivity of the four dominant products.
* In a two-to-two split, the two oppositely used edges form a perfect matching. The other four edges are used in the same direction in their respective incident faces. These cases exhaust the patterns since all faces are triangles of a single tetrahedron.

## Correction for an edge used twice in the same direction

Select one vertex of **larger or equal diagonal from each matched pair**. Their joining edge is used twice in the same direction. Label its tail 1 and head 2, and their partners 3 and 4 respectively. Hence $a\ge c$, $b\ge d$, $p_{13}=-u<0$ and $p_{24}=-v<0$. The dominant products are $U=x_{12}x_{23}x_{31}>0$ and $W=x_{12}x_{24}x_{41}>0$.

A preliminary estimate using only $U>2abc$, $W>2abd$ and $s\ge c,d$ gives $X>s(z_1+z_2-1)$ with the notation below. This does not imply $X\ge s z_1z_2$, since $(1-z_1)(1-z_2)\ge0$. Instead use the full estimates
$$
U>2abc+s m_{12}+ac(a+c)>ac(s+d),\quad
W>2abd+s m_{12}+bd(b+d)>bd(s+c).
$$
The first follows from $b+c\ge d$, the second from $a+d\ge c$. Set $D_i=(A^2)_{ii}$, $z_1=D_1/[a(s+d)]$, $z_2=D_2/[b(s+c)]$. Then $0<D_1\le a(s+d)-u$, $0<D_2\le b(s+c)-v$, so $0<z_i<1$. Ordinary multiplication now yields
$$
X=\frac{(A^2)_{12}}{x_{12}}=s-\frac{u p_{23}}{U}-\frac{v p_{14}}{W}
>s-\frac{bu}{a(s+d)}-\frac{av}{b(s+c)}
\ge b z_1+a z_2\ge s z_1z_2.
$$
These bounds allow either sign for $p_{23}$ and $p_{14}$. Also
$$
Y=(A^2)_{21}x_{12}=s p_{12}+U+W>ab(s+2c+2d)>ab(s+c)(s+d)/s.
$$
The last inequality uses $s(c+d)>cd$. Thus $XY>D_1D_2$, violating strict positivity of the principal minor of $A^2$ on $12$. This completes the contradiction in order four.

## Checks performed

I separately expanded eight identities over 16 independent commuting symbols in SymPy 1.14.0. The cubic difference, order-two square minor expansion, identity $Zp_{12}=UW$, cross-minor factorization, both orientation product identities, and both shared-edge entry formulas (denominators cleared) all reduced to zero. The inequality, endpoint, and case analyses above were checked by hand as an AI reviewer. The symbolic calculation is supplementary and unnecessary for the proof.
