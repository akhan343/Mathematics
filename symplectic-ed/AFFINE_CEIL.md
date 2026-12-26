# Sharp upper bounds for the symmetric and mirror sectors of SP-03

The independent diagonal has exactly **eight connected sign orbits** fixed by transpose and by the standard mirror, hence $U=8$ in [Proposition 19.4](symplectic.tex). This accounts for exactly $512\cdot8=4096$ points of the regular diagonal census after symmetry transport. The proof below uses exact external rank checks. Two further arguments give $W=20$ and $V=27$. The resulting regular diagonal count is $20928+32Z$. The upper bound on the free orbit count $Z$, possible singular points outside these sectors, and the number of escaping branches remain open.

## Equations

Write the independent diagonal as $\operatorname{diag}(P,Q)$, with diagonal entries $p_j,q_j$ for $0\le j<4$. At the simultaneous fixed points the matrix is $\operatorname{diag}(A,B)$ with symmetric blocks. The symplectic and critical equations give
$$
 AB=I,\qquad A^2-B^2=PA-BQ.
$$
Indeed the first equality is the upper right block of the alternating equation, and the second follows by equating the two diagonal blocks in the normal equation with their transposes. The second equality also implies that $PA+QB$ is symmetric. Thus we use eight diagonal variables and the six entries $A_{jk}$ for $j<k$, with
$$
 B_{jk}=-\frac{p_j-p_k}{q_j-q_k}A_{jk}.
$$
Introduce a homogenizer $z$ and let $R$ be the quotient in these fifteen variables by
$$
 AB=z^2I,\qquad A^2-B^2=z(PA-BQ).
$$
Put $T=R/(z)$. Both rings are graded by ordinary degree and by the paired sign action $A\mapsto HAH, B\mapsto HBH$, with $H=\operatorname{diag}(1,h_1,h_2,h_3)$ and $h_j=\pm1$. The character of interest is $\chi=h_1h_2h_3$. An edge $A_{jk}$ has character $h_jh_k$, with $h_0=1$. In the program its weight is the four-bit mask with bits $j,k$ set. Thus $\chi$ has mask 15. Write $R_{n,\chi}$ and $T_{n,\chi}$ for the corresponding homogeneous spaces.

## Upper bound for the whole graded space

For $n=96$ the [exact multiplication calculation](code/affine_ceil.py) gives
$$
 \dim R_{n,\chi}\le 4n+8=392 .
$$
Use the residue prime $1009$ and $(p,q)=(1,5,12,70,23,68,83,37)$. All denominators in the six off-diagonal equations are units. The basis in the program scales $A_{jk}$ by $q_k-q_j$. The upper-right and lower-left blocks of the single matrix equation used in the code separate by taking skew and symmetric parts, so they give precisely the displayed quadrics. The degree-two row reduction leaves 94 columns in all characters. For the next degree take the products of each variable with each member of the current list. For each member $v$ of the preceding list impose all relations
$$
 x_j(x_kv)=x_k(x_jv)
$$
using the previous multiplication tables. When a member of the current list is already $zv$, substitution of $x_j(zv)=z(x_jv)$ is one of these relations. This is the unsaturated step of [joint_affine.cpp](code/joint_affine.cpp). It gives a spanning list by induction, since each relation used holds in the homogeneous algebra. No deletion of the kernel of $z$ is made. The all-odd list sizes in degrees $2,3,4$ are $3,13,24$, then $4j+8$ for $5\le j\le96$. The characteristic-zero upper bound follows by a nonzero minor of the full degree-$n$ Macaulay matrix after clearing denominators. Its rank cannot be smaller at independent complex parameters.

## Independent boundary classes

For every $n\ge4$ the following three sets of classes in $T_{n,\chi}$ are jointly independent. This lower bound uses the actual independent complex parameters. Reduction is used only to witness nonzero open conditions in explicit constructions. Use $i^2=-1$.

**Split lines.** For each pairing $(0,j),(k,l)$ with $k<l$, take
$$
 A_{0j} A_{kl} A_{00}^{a} A_{kk}^{n-2-a},\qquad 0\le a\le n-2 .
$$
On that pairing put the two blocks of $A$ equal to $s$ and $t$ times $\left(\begin{smallmatrix}1&i\\i&-1\end{smallmatrix}\right)$ respectively. On each block multiply by the corresponding off-diagonal ratio to obtain $B$. These give $A^2=B^2=AB=0$ and $PA+QB$ symmetric. Only the classes for that pairing survive among the three lists, and they evaluate to distinct monomials up to a nonzero factor. This gives $3(n-1)$ independent classes.

**Isotropic planes.** Add the $n-2$ classes
$$
 A_{01}A_{02}A_{03} A_{00}^{a} A_{11}^{n-3-a},\qquad 0\le a\le n-3 .
$$
These vanish on the split lines. For a scalar $v$ let
$$
 U=\begin{pmatrix}1&-v\\i&iv\\v&1\\iv&-i\end{pmatrix},\qquad
 PUK+QUL=US ,
$$
where $K,L,S$ are symmetric two-by-two matrices. The columns of $U$ are independent and $U^\top U=0$. The eight linear equations in nine unknowns have rank eight for general $v$. Choose their kernel vector by maximal minors. Then $A=UKU^\top$, $B=ULU^\top$ give a point of the boundary, since $PA+QB=USU^\top$ and all ordinary products of $A,B$ are zero. The ratio $A_{11}/A_{00}$ varies and the three factors of the star are generically nonzero, so the displayed classes are independent on these evaluations.

For these assertions it suffices to test $v=2,3$ modulo $1009$, at the separate diagonal
$$
 (p,q)=(944,40,569,362,233,168,480,318),\qquad i=469 .
$$
At both values the rank is eight, all three edge entries and $A_{00}$ are nonzero, and the ratios are $189,844$. Each test is the nonvanishing of a polynomial over the Gaussian integers, hence holds at the independent complex diagonal.

**Two tangent functionals.** Add
$$
 (A^2)_{01} A_{23} A_{00}^{n-3},\qquad
 (A^2)_{01} A_{23} A_{00}^{n-4} A_{11}.
$$
These vanish on every preceding evaluation. We exhibit two first derivatives on the boundary, under which the two new classes have independent images.

For each $\xi=\pm i$ take a zero $v$ of $\det(P_0+\xi Q_0)$, with $P_0=U^\top P U$, $Q_0=U^\top Q U$. Use a zero where $K,Q_0$ are invertible, the eight equations above have rank eight, and $W=LK^{-1}=-Q_0^{-1}P_0$ has a one-dimensional $\xi$-eigenspace spanned by $t$. We will require $(Ut)_0(Ut)_1 A_{23} A_{00}\ne0$ and distinct values of $A_{11}/A_{00}$ at the two selected zeros. All these choices can be made together. At the separate residue diagonal just given, the two determinant polynomials and test data are

| $\xi$ | polynomial modulo 1009 | $v$ | derivative | ratio |
|---:|---|---:|---:|---:|
| 469 | $605v^4+611v^2+605$ | 862 | 879 | 141 |
| 540 | $450v^4+631v^2+450$ | 916 | 439 | 163 |

The program checks all rank and nonvanishing conditions. To transfer, choose algebraically independent lifts of the eight entries in $\mathbb Z_{1009}$, possible successively since each residue class is uncountable. Lift $i$ and the two simple roots by Hensel's lemma. The rank-eight minors stay units, so kernel vectors can be normalized to primitive lifts. The eigenline exists by the determinant equation and has dimension one by a unit minor. Every displayed nonvanishing condition persists, including the distinct ratios. The field generated by these finitely many elements embeds in $\mathbb C$ carrying the independent entries to the prescribed ones and the chosen square root of $-1$ to $i$.

Choose any four-by-two $V$ with $U^\top V=I$. Put $a=t t^\top K^{-1}$ and initially take
$$
 A'=UaV^\top+Va^\top U^\top,\qquad B'=-\xi A'.
$$
Since $WK=K W^\top$ we have $aL=\xi tt^\top$ and $aK=tt^\top$. It follows that
$$
 A'B+AB'=0,\qquad A'A+AA'=B'B+BB'=2(Ut)(Ut)^\top .
$$
We can correct $A',B'$ by $U R U^\top,U N U^\top$ for symmetric $R,N$ to make $PA'+QB'$ symmetric, leaving these identities unchanged. Indeed, the map sending $(R,N)$ to the skew part of $PURU^\top+QUNU^\top$ has kernel of dimension one. To see this, symmetry is equivalent to $PUR+QUN=US'$ for symmetric $S'$, since $U^\top$ is surjective. Its image therefore equals the five-dimensional space of skew forms whose restriction to $U$ vanishes. The needed correction lies in this space because
$$
 U^\top(PA'+QB')U=(P_0-\xi Q_0)a=-2\xi Q_0t t^\top K^{-1}
$$
is symmetric. Both $Q_0t$ and $K^{-1}t$ belong to the same one-dimensional $\xi$-eigenspace of $W^\top$. This follows from $W^\top Q_0=Q_0W$ and $W^\top K^{-1}=K^{-1}W$.

Evaluating at $A+\epsilon A',B+\epsilon B'$ modulo $\epsilon^2$ now gives the desired functionals by taking the coefficient of $\epsilon$. Their first entries on the last pair of classes are nonzero and the ratios are distinct. The three lists yield
$$
 \dim T_{n,\chi}\ge 3(n-1)+(n-2)+2=4n-3 .
$$

## Interpolation and the census

At degree 96 the image of multiplication by $z$ in $R_{96,\chi}$ has dimension at most $392-381=11$. Every polynomial in the original matrix entries of degree at most 95, projected by the sign sum $f\mapsto\sum_h \chi(h)f(h\cdot X)$, restricts on the joint affine locus to the dehomogenization of such a class. Indeed the coordinate substitutions are linear and equivariant, and homogenization to degree 96 includes at least one factor $z$.

Each connected solution has trivial stabilizer. There are also three distinct disconnected sign orbits with stabilizer contained in $\ker\chi$, one for each pairing. Here is a direct construction. On a pair of indices $j,k$ set
$$
 t=\frac{q_j-q_k}{p_j-p_k},\quad c=\frac{p_j+q_k/t}{1+t^{-2}},\quad
 r+s=c,\quad (q_k-c/t)r+(q_j-c/t)s=t^2-1 .
$$
Use $A=\left(\begin{smallmatrix}r&h\\h&s\end{smallmatrix}\right)$ with $h^2=rs-t$ and $B=A^{-1}$. These satisfy the affine equations by substituting $A^2=cA-tI$, $B^2=(c/t)B-t^{-1}I$. The denominators and $h$ are nonzero at independent data, as witnessed for example by $p_j=2,p_k=1,q_j=3,q_k=2$ giving $t=1,c=2,r=2,s=0$. The disjoint products have two nonzero edges of the indicated matching, so signs fixing them are constant on each pair.

If there were nine connected orbits, choose a representative from each and add these three disconnected representatives. The resulting twelve orbits contain at most 96 points. For each representative a product of at most 95 affine linear forms can take value one there and zero at every other point of the twelve orbits. Its projected sum over signs is nonzero at that representative, since every stabilizing sign has character one. The sum is zero at the other eleven. This contradicts the bound of eleven dimensions. Hence there are at most eight connected orbits, including any singular ones. Together with [the kernel-checked eight regular orbits](lean/SP03/FlowOrbitLift.lean), this proves $U=8$. In particular no further connected points of this joint sector exist. Using the disconnected count of Proposition 19.4 gives $I=716+8\cdot8=780$.

## The remaining mirror orbits

A second character gives **$W=20$**. In this section keep only the mirror condition. The blocks $A,B$ need no longer be symmetric. They satisfy
$$
 A^\top B=AB^\top=I,\quad
 A^\top A-B^\top B=PA-B^\top Q,\quad
 AA^\top-BB^\top=PA^\top-BQ .
$$
The last equation is obtained by transposition of the critical matrix, with diagonal data unchanged. In particular both $PA+QB$ and $AP+BQ$ are symmetric. The linear coordinates are the eight diagonal entries and $A_{jk}+A_{kj}, A_{jk}-A_{kj}$ for $j<k$. Indeed the corresponding sums and differences of $B$ are determined by these two symmetry equations using the nonzero denominators $q_j-q_k$ and $q_j+q_k$.

Extend the sign group by transpose. Let $\psi$ be trivial on all paired signs and odd under transpose. Its mask in the [second calculation](code/affine_ceil_mirror.py) is 16. Use the same notation $R,T$ for the new rings formed from both orientations of the homogenized equations. Write $F_j$ for the space of functions on the complex affine mirror points given by polynomials of degree at most $j$ and character $\psi$.

### Four independent classes at infinity

Using the first residue diagonal $(1,5,12,70,23,68,83,37)$ modulo $1009$, the unsaturated multiplication procedure gives $\psi$ list sizes $1,7,17,23,24,24$ in degrees two through seven. Thus $\dim R_{7,\psi}\le24$. The four boundary classes we use are
$$
 (A_{01}^2-A_{10}^2) A_{00}^{5-j} A_{11}^j,\quad 0\le j\le3 .
$$
We verify their independence by lifting **four boundary points**, with no need to lift every direction.

Use column vectors $u,w,l,r,c$ of length four and a scalar $\rho$. With the ordinary bilinear dot product take
$$
 A=u l^\top+w c^\top,\qquad B=u r^\top+\rho w c^\top,
$$
where $u,w$ span a totally isotropic plane, $l,r$ are orthogonal with equal nonzero square, and $c$ is a nonzero isotropic vector perpendicular to both. This ensures all the quadratic equations at infinity. The linear conditions still needed are the twelve skew entries of $PA+QB$ and $AP+BQ$.

The [four integer rows](code/affine_ceil_mirror.py) give the following tests. Each row is expressed in the basis in [mirror_route_affine.py](code/mirror_route_affine.py). Transpose if needed to obtain the above orientation. The script factors both matrices, checks the Gram conditions and the twelve linear equations and checks $(A_{01}^2-A_{10}^2)A_{00}\ne0$. The last two columns are ranks explained below.

| $A_{11}/A_{00}$ | $\rho$ | $l^\top l$ | orbit | derivative |
|---:|---:|---:|---:|---:|
| 782 | 65 | 496 | 9 | 9 |
| 241 | 241 | 444 | 9 | 9 |
| 180 | 575 | 432 | 9 | 9 |
| 72 | 699 | 10 | 9 | 9 |

First lift the vectors to $\mathbb Z_{1009}$ preserving the Gram identities. This is an ordinary nonsingular lifting problem. For any independent column frame $Y$, the derivative of $Y^\top Y$ is onto the symmetric matrices, since $Y^\top$ is onto and two is invertible. Apply this to $(u,w)$ and $(l,r,c)$, keeping both Gram matrices fixed at suitable lifts, then apply Hensel's lemma to an invertible subsystem. The parameters in $P,Q$ may be any independent lifts of the residue datum.

Next vary the pair by common left and right orthogonal transformations and vary $\rho$. The twelve orbit tangent vectors are
$$
 (HA,HB),\qquad (AH,BH),
$$
for the six elementary skew matrices $H$. Their span has dimension at most nine throughout this family. To see this, take a skew matrix $G$ with $Gu=0$, a space of dimension three since $G\mapsto Gu$ has image $u^\perp$. Write $Gw=\alpha u+\beta w$, possible because $Gw$ is perpendicular to the isotropic plane, which equals its own perpendicular. Choose a skew matrix $K$ with
$$
 Kl=\alpha c,\quad Kr=\rho\alpha c,\quad Kc=\beta c .
$$
These prescriptions give a skew restriction on the span of $l,r,c$ by the dot products, and extend by completing an alternating form in a basis. Then $GA+AK=GB+BK=0$. Thus the kernel projects onto at least three dimensions of left skew matrices, proving the claimed bound.

The twelve linear conditions, up to signs, are the pairings of $(P,Q)$ with these twelve orbit vectors. At each listed point the derivative of these conditions on the twelve tangent variations and $(0,wc^\top)$ has rank nine. Choose nine orbit vectors with a unit minor. The constant rank bound expresses every other orbit vector as a regular linear combination of these nine on this open set. Consequently their nine corresponding conditions have independent derivatives at the residue point. Indeed, differentiating the remaining three conditions gives combinations of the nine derivatives, since the derivatives of the coefficients are multiplied by zero pairings. Choose nine parameters giving a unit derivative minor on those nine conditions. Use Cayley coordinates at the identity on the two orthogonal groups, whose tangent maps multiply skew matrices by a unit. Varying the parameters preserves the Gram equations. Hensel's lemma therefore solves the nine selected conditions. After lifting, the same unit orbit minor and rank bound imply the three remaining pairings vanish as well.

The displayed ratios are distinct, so evaluation gives a nonsingular Vandermonde matrix after row scaling. The four lifted directions may be embedded together into the complex field over the prescribed diagonal as before. We have proved $\dim T_{7,\psi}\ge4$ and therefore $\dim F_6\le24-4=20$.

### Exhaustion by the twenty known orbits

Use the same residue packets as the [twenty mirror witnesses](lean/SP03/FlowOrbitWLabels.lean). The script checks the equations and full Jacobian in the original coordinates. The selectors yield twenty distinct values of $A_{00}$, each represented by the two roots of $t^2=A_{00}+2$. Select one root for each value. All twelve off-diagonal sum and difference coordinates are nonzero on all twenty points.

Evaluate the $\psi$ monomials of degree at most five and divide by the nonvanishing $D=A_{01}^2-A_{10}^2$. After reduction modulo each selector $h(t^2)$ these quotients are even in $t$, as checked coefficientwise. Thus they depend only on the twenty selected values. The row ranks of the coefficient matrices are

| degree cutoff | words | rank |
|---:|---:|---:|
| 2 | 6 | 1 |
| 3 | 70 | 7 |
| 4 | 510 | 17 |
| 5 | 2814 | 20 |

The product of the three $h$ is separable and has degree twenty. Passing from coefficients to evaluations on its roots is invertible after scalar extension. Restoring $D$ rescales each evaluation by a unit. Consequently the twenty chosen residue points have evaluation rank twenty. Their nonsingular lifts to the independent diagonal remain mirror fixed by uniqueness, and all nonzero coordinates, the distinct separating entries and the evaluation minor persist. This proves $F_5=F_6$, and evaluation on these twenty points identifies $F_5$ with $\mathbb C^{20}$.

Multiplication by $A_{00}$ now preserves $F_5$ and has twenty distinct eigenvalues. Evaluation at any further point, if nonzero on $F_5$, is a left eigenvector. It is proportional to evaluation at one of the twenty points. In particular $D$ must be nonzero there. Multiplying any invariant of degree at most three by $D$ gives a function of $F_5$. Division by the value of $D$ shows that all such invariants agree with the selected point.

These invariants recover the orbit. Diagonal coordinates agree. The squares of all edge coordinates agree and are nonzero, so the ratios of the two sets of edge coordinates are signs $e_{ij}^{+},e_{ij}^{-}$. Triangle products with three plus edges are invariant, forcing $e_{ij}^{+}=h_i h_j$ for some vertex signs. Triangle products with two minus edges and one plus edge are also invariant. Hence $e_{ij}^{-}/e_{ij}^{+}$ is constant on adjacent edges, thus on all edges. The resulting matrix differs only by paired signs and possibly transpose.

Finally evaluation is nonzero on $F_5$ at every point fixed by no signed transpose. In fact the characters of the nonzero coordinates span a subspace of the four-dimensional character group over $\mathbb F_2$. If this subspace omitted $\psi$, its annihilator would contain an element with $\psi=-1$, giving a signed transpose that fixes the matrix. Otherwise a product of at most four nonzero coordinates has character $\psi$ by selecting a basis. This gives the required nonzero evaluation. Thus there are exactly twenty such orbits, all regular, proving $W=20$.

Combining the two results with the census of Proposition 19.4 now gives
$$
 M=1712+64\cdot8+16\cdot20=2544,\qquad
 R_{\mathrm{reg}}=14016+256V+32Z.
$$
This exhausts the regular mirror locus. The argument for $W$ is external to Lean.

## The remaining symmetric orbits

The corresponding count in the symmetric locus is **$V=27$**. Let $Y$ be symmetric and $J$ the original alternating matrix. Use the eight diagonal variables, and one variable each for the entries $Y_{jk}$ and $Y_{j,k+4}$ with $0\le j<k<4$. As in Proposition 19.5, the other entries are fixed by the linear orbit conditions. Equivalently, those conditions are
$$
 \langle D,[G,Y]\rangle=0\qquad (G^\top=-G,\ GJ=JG),
$$
where $D$ now denotes the entire diagonal datum. These are the infinitesimal orthogonal symplectic conjugations, with skew same-half block and symmetric cross block. The corresponding sixteen linear equations are independent for the data used here. They give precisely the basis in [joint_affine.py](code/joint_affine.py). The homogenized equations are the symmetric restriction of the original equations, including $YJY=z^2J$. At $z=0$ they reduce to
$$
 YJY=0,\qquad Y^2J=JY^2
$$
together with the linear orbit conditions.

Take $\psi$ trivial on paired signs and negative on the standard mirror. In the [symmetric calculation](code/affine_ceil_symmetric.py) it has mask 16. Use $R,T,F_j$ as in the preceding mirror argument, with the new character and the new locus. At the original residue datum the homogeneous spanning list sizes for $\psi$ in degrees two through six are $3,19,53,77,82$. We prove
$$
 \dim T_{6,\psi}\ge35+4=39,\qquad \dim F_5\le82-39=43.
$$

The [boundary inputs](code/affine_ceil_symmetric.json) are in the quadratic extension of $\mathbb F_{1009}$ with $r_0^2=11$. Each pair of rows means the first plus $r_0$ times the second in the basis of [joint_affine.py](code/joint_affine.py), excluding the homogenizer. They were found by taking hyperplane sections at infinity and computing coordinate multiplication on the part supported at finitely many points. The proof needs only the direct checks below. The checker represents multiplication by a matrix $A+r_0 B$ as the prime-field block matrix with rows of blocks $(A,11B)$ and $(B,A)$. Its rank is twice the extension-field rank.

### Lifting the ordinary points

Work on $m=4$ pairs or on $m=3$ pairs after deleting one pair, setting every omitted entry to zero. Use the chart where $Y^2=0$, $Y$ has rank $m$ and its image $E$ is stable under $J$. Such $E$ is totally isotropic for the ordinary form since $Y$ is symmetric. Write $E=E_+\oplus E_-$ for its intersections with the eigenspaces of $J$, of dimensions $a,b$ respectively. The two eigenspaces of $J$ pair perfectly, so $E_-$ is the annihilator of $E_+$. With $C$ a basis of $E$ in that ordering, write
$$
 Y=CHC^\top,\qquad
 H=\begin{pmatrix}K&M\\M^\top&L\end{pmatrix}.
$$
The symmetric $H$ is invertible. The tests verify $K,L$ invertible and $\{a,b\}=\{2,m-2\}$, using the two diagonal blocks in eigen-coordinates. The chart can be lifted before imposing the linear orbit conditions, by lifting a basis of $E_+$, choosing the annihilator basis by a unit minor and lifting $H$ symmetrically.

The group of orthogonal symplectic transformations acts as $\operatorname{GL}_m$ in the positive eigenspace and by inverse transpose on the other. This follows directly from preserving the perfect pairing. To vary the chart use these transformations and vary $H$. At a given point the resulting variations are spanned by
$$
 [G,Y],\qquad YSY
$$
for skew $G$ commuting with $J$ and arbitrary symmetric $S$. Indeed the first transformations vary the plane arbitrarily, while $HC^\top S C H$ ranges over all symmetric matrices. The chart dimension is $ab+m(m+1)/2$, using a Grassmannian graph and $H$.

The rank of the orbit vectors $[G,Y]$ is at most $m^2-ab$. To see this, choose a complementary isotropic basis $C'$ dual to $C$ for the ordinary form, with each column in the opposite $J$-eigenspace from its dual. Relative to $(C,C')$ the ordinary pairing has identity cross blocks and zero diagonal blocks. Every operator with only an upper-right block $P$, skew and off-diagonal relative to $a,b$, lies in the Lie algebra and kills $C$. These give $ab$ independent stabilizers. As in the mirror calculation the linear conditions are pairings with the orbit vectors. When their rank and the derivative rank on the chart both equal $m^2-ab$, a unit orbit minor selects a basis of conditions that has independent derivatives. Hensel's lemma in chart coordinates solves those conditions for any independent lifts of the datum. All others follow from the rank bound.

For the ordinary test use
$$
 (242,808,4,15,380,956,600,439) \pmod {1009}.
$$
The checker verifies both ranks are 12 on 23 four-pair points and 7 on four three-pair points. On the latter, independently append a diagonal singleton $(x,y)$ in the omitted pair, with values in
$$
 \mathbb C[x,y]/(xy,x^2-y^2).
$$
The singleton satisfies the boundary equations exactly and gives four linear functionals by its coefficients on $1,x,y,x^2$. In particular $x^3=y^3=0$. All off-diagonal entries of the square of the full matrix remain zero even on these rings.

For each edge take the product of its two linear coordinates, one of each mirror parity. Multiply by all diagonal words of the remaining degree. The evaluations on the listed points and singleton coefficients have ranks $3,14,25,30,35$ in degrees two through six at the residue prime. The checker multiplies a spanning list by each diagonal coordinate, then takes a spanning list again by elimination in the evaluation space. Multiplication on each singleton algebra uses the displayed relations. Thus the characteristic-zero evaluations have rank at least 35 by persistence of a minor.

### Four more functionals from the signed matrix

Here $m=4$ and $a=b=2$. Define
$$
 H_i=\begin{pmatrix}K&i M\\ i M^\top&L\end{pmatrix}.
$$
Its rank is also the rank of the ambient symmetric tensor in eigen-coordinates after multiplying both cross blocks by $i$. The scalar condition $\det H_i=0$ is independent of the chosen eigenbases. For this test the diagonal is
$$
 (805,903,654,921,380,84,41,492)\pmod {1009}.
$$
The four exceptional points have the same two ranks 12 as before, $\operatorname{rank} H_i=3$, and augmented derivative rank 13 with the determinant condition. To check the last rank the program restricts the derivative of the ambient signed tensor to its kernel. In fact that tensor has the form $C_0H_i C_0^\top$ with $C_0$ of full column rank. At rank three, the restriction kills the terms differentiating $C_0$ and is a multiple of a single rank-one form determined by $\ker H_i$. Its scalar is a nonzero multiple of the derivative of $\det H_i$ by the adjugate formula. Thus the four points lift with the determinant condition also imposed.

We justify the extra tangent at each lift. In the frame $(C,C')$, the alternating form has, up to scalar, upper and lower cross blocks $S,-S$ where $S=\operatorname{diag}(I_2,-I_2)$. Choose a nonzero kernel vector $(x,y)$ of $H_i$. Then
$$
 Kx=-iMy,\qquad Ly=-iM^\top x .
$$
Both $x,y$ are nonzero since $K,L$ are invertible. Write
$$
 T_0=\operatorname{diag}(xx^\top,-yy^\top),\qquad
 B_0=H T_0 S,\qquad
 \dot Y=C B_0 C'^\top + C' B_0^\top C^\top .
$$
This variation satisfies the derivative of $YJY=0$ since $H S B_0^\top=B_0 S H$. The derivative of $Y^2$ is
$$
 C(H B_0^\top+B_0 H) C^\top
 =2 C H\operatorname{diag}(xx^\top,yy^\top)H C^\top .
$$
It is nonzero because $H$ is invertible. Its two diagonal blocks in the eigenspace decomposition vanish by the kernel identities, so it commutes with $J$.

It remains to correct the linear conditions. Put $F=C^\top D C$. The orbit equations for operators acting by arbitrary block-diagonal matrices on $C$ and the opposite transpose on $C'$ show that $F H$ has zero diagonal blocks. Write
$$
 F H=\begin{pmatrix}0&N\\R&0\end{pmatrix}.
$$
Symmetry of $H F H$ gives $M R$ and $M^\top N$ symmetric and $K N=R^\top L$. Therefore
$$
 K N y=-i M R x,\qquad L R x=-i M^\top N y.
$$
Thus $(Ny,Rx)$ is a multiple of $(x,y)$, since the kernel of $H_i$ is one-dimensional.

All stabilizing operators are the four already described, by orbit rank 12. Write their upper-right blocks as $P=S Z$, where $Z$ is symmetric off-diagonal. On $\dot Y$ their action is the tensor on $C$ with matrix
$$
 P B_0^\top+B_0 P^\top=-Z T_0 H-H T_0 Z.
$$
Its pairing with the datum is $-2\operatorname{tr}(F H T_0 Z)=0$ by the proportionality of $(Ny,Rx)$ to $(x,y)$. The orbit derivative on $\dot Y$ therefore annihilates the stabilizer. Since the chart derivatives fill this twelve-dimensional annihilator, a chart tangent corrects all the linear conditions. Such a correction preserves the derivative of $Y^2$, as the entire chart has square zero.

The ordinary chart has dimension $4+10=14$. Its constrained tangent space has dimension two by the rank test. Together with this additional tangent the full constrained tangent dimension is at least three. The original quadratic derivative on the twenty linear coordinates has nullity exactly three over the residue field, checked separately at each exceptional point. A unit minor now proves equality after lifting. It also lifts every residue tangent by solving for the pivot coordinates over the valuation ring.

At each residue point the program finds a tangent on which some degree-three polynomial among
$$
 (Y^2)_{jk}Y_{j,k+4},\qquad (Y^2)_{j,k+4}Y_{jk},\qquad j<k
$$
has nonzero derivative. These polynomials have character $\psi$ and vanish on the ordinary evaluations including all four singleton rings. The same nonvanishing persists at each lifted exceptional point. Over the infinite field a single linear combination works simultaneously by avoiding four proper hyperplanes. Multiply it by $Y_{00}^{3-j}Y_{22}^j$ for $0\le j\le3$. The four derivative rows on these columns form a rescaled Vandermonde matrix because $Y_{22}/Y_{00}$ reduces to the four distinct values $460,542,697,610$. This gives four further dimensions in the kernel of the ordinary evaluations. The ordinary and exceptional tests can use different primes or residue data because each argument gives its conclusion at the same prescribed independent complex diagonal. In particular the two ranks can be added as claimed.

### Closing the symmetric count

Use the first packet of the [symmetric residue certificate](certificates/joint_affine.json) at the original diagonal. Retain exactly those factors on which the characters of the nonzero entries span $\psi$. The checker verifies the original equations and the full Jacobian on this square-free selector of degree 560. There are 432 entries of full support, meaning both edge coordinates are nonzero on every edge. For each isolated pair, 32 entries have both coordinates nonzero on the opposite triangle and zero on the other edges.

The linear combination of diagonal entries with coefficients
$$
 (735,23,749,266,479,431,40,87)
$$
takes 43 distinct values, of which 27 are on full support and four on each of the four triangle supports. To verify these counts the checker takes the ranks of the first 44 powers, starting at exponent zero. On a reduced separable algebra this is a Vandermonde calculation. The $\psi$ evaluation ranks through degrees two, three and four are $3,19,43$. Let $D_0$ be the sum of the products of the two actual matrix entries $Y_{jk}Y_{j,k+4}$ on each edge. This is a unit on the selector, checked by a gcd. Adjoining the first 43 powers of the separating linear form times $D_0$ to the degree-four rows leaves rank 43. Therefore evaluation on any one representative for each of the 43 values has rank 43.

Lift these 43 points by the full Jacobian. They remain symmetric by uniqueness. Zero cross edges on a disconnected support stay zero by the same uniqueness applied to the paired sign that isolates the missing vertex. The rank minor persists. We obtain $F_4=F_5$ and evaluation on the 43 lifted points identifies this space with $\mathbb C^{43}$. Multiplication by the specified linear form has simple spectrum. Exactly as for the mirror sector, any point fixed by no opposite sign has nonzero $\psi$ evaluation in degree at most four. It must agree with a known point on every invariant of degree at most three, by multiplication by $D_0$. The squares of all edge coordinates recover the support. On either a triangle or the complete graph the same triangle-product argument identifies the orbit under paired signs and the mirror. Thus there are precisely 27 connected orbits of this type and all are regular.

This proves $V=27$. In particular the regular symmetric count of Proposition 19.4 is $1840+64\cdot8+16\cdot27=2784$. Combining all three results gives the regular diagonal census
$$
 R_{\mathrm{reg}}=20928+32Z.
$$
The verified lower bound $Z\ge314$ reaches $30976$ in this formula. The missing upper bound on $Z$ is separate from both the singular-point and the escaping-branch questions.

## Reproduction and verification boundary

From the SP-03 directory, run

```sh
python3 -B code/affine_ceil.py
python3 -B code/affine_ceil_mirror.py
python3 -B code/affine_ceil_symmetric.py
```

The code imports the project's degree-two and multiplication routines. It uses exact finite-field arithmetic with deterministic inputs. The run on arm64 macOS 27.2 used Python 3.15.2, python-flint 0.9.0 and Apple Clang 21.0.0. The first calculation completed in 87.83 seconds with a peak child resident size of 125,468,672 bytes. The second completed in 29.33 seconds with a peak child resident size of 250,232,832 bytes. The third used NumPy 2.5.5 and completed in 25.40 seconds with a peak child resident size of 226,181,120 bytes.

From the workspace root, run `lake build +SP03.AffineCeil`. The [three split orbits](lean/SP03/AffineCeilPairs.lean) and [interpolation comparison](lean/SP03/AffineCeilRank.lean) are kernel-checked. The [final implications](lean/SP03/AffineCeil.lean) give $U=8$, regularity of every connected jointly fixed solution, and $R_{\mathrm{reg}}=11456+256V+128W+32Z$ assuming `Test d S`. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

For the intended $S$, send each polynomial of degree at most 96 in the 64 ambient matrix coordinates to $R_{96}$ by the joint linear coordinate substitution and homogenization to degree 96. Take $S$ to be the kernel of this linear map, viewed as a subspace of the entire polynomial ring. Its elements vanish on the joint affine locus by definition. Modulo $S$, the projected degree-at-most-96 polynomials span exactly $R_{96,\chi}$ since the retained coordinates are entries of the matrix and the sign sum multiplies a pure $\chi$-class by eight. The projected degree-at-most-95 polynomials correspond to the image of $zR_{95,\chi}$. The quotient of these two subspaces is precisely $T_{96,\chi}$. This identifies the preceding two rank bounds with the remaining fields of `Test d S`.

The construction of this concrete $S$, its rank calculations and the boundary argument are external to Lean. The separate mirror and symmetric calculations for $W,V$ are also external.

## Declaration of AI assistance

An OpenAI Codex agent generated this research note, the rank-checking program and its computational experiments.
