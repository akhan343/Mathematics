# A degree-five projective test for SP-03

The [Lean exclusion theorem](lean/SP03/ProjectiveCeilExclusion.lean) rules out any genuine Hahn pole whose leading matrix specializes to one of six explicit families under a 1009-adic place. [Exact arithmetic](code/projective_ceil.py) groups the 96 matrices in [the existing list](code/diagonal96.json) into six orbits of 16 projective classes. Lean verifies both polar chart tests for each entire family.

[The degree-five transfer theorem](lean/SP03/ProjectiveCeil.lean) reduces the remaining projective coverage argument to the inputs of `Graded`. The degree-five relation and jet dimensions and the interpolation data have external checks. Their formal witnesses remain open. This test concerns the possible leading directions. It does not bound the number of branches in each direction or the total generic degree.

## A small polar certificate

Write the matrix in block columns as $W=(L\ R)$, where $L=\binom A C$ and $R=\binom B D$. For each orientation the [certificate](lean/SP03/ProjectiveCeilScalar.lean) gives $4\times4$ matrices $P,U,V$ and a nonzero scalar $d$ with
$$
 PA=I,\qquad JL=LU,\qquad R=LV,\qquad UV+VU=dI.
$$
If $Z$ is in the [polar kernel](lean/SP03/PolarChart.lean), then $Z=\binom T 0$, $H=LT$ is symmetric and commutes with $J$, and $G=RT$ is symmetric. Since $L$ is injective, $TJ=UT$. Thus
$$
  JG+GJ=L(UV+VU)T=dH.
$$
The left side is skew and the right side is symmetric. Characteristic different from two and $d\ne0$ force $H=0$, hence $T=0$. This proves the required injectivity and $PA=I$ also proves the pivot minor is nonzero.

The identity is stable under conjugation by $\operatorname{diag}(S,eS)$ whenever $S^2=I$ and $e^2=1$. Transpose is checked separately. [The twelve certificates](lean/SP03/ProjectiveCeilData.lean) use the basis $1,\sqrt{-43}$ over $\mathbb F_{1009}$. The nonzero scalars are 188 and 863, each appearing six times. [Kernel arithmetic](lean/SP03/ProjectiveCeilCheck.lean) evaluates both coefficients of each matrix product modulo 1009. It works for either root in any extension field. By [separation at a place](lean/SP03/PolarPlace.lean) the two clean charts lift to characteristic zero. The [simple Gram obstruction](lean/SP03/PolarSpectrum.lean) then rules out a pole for independent diagonal data.

## Detecting all non-sector directions

For $e,f=\pm\mathrm i$ put
$$
 S_e(W)=JW-eW,\qquad A_{e,f}(W)=S_f(S_e(W)^\top).
$$
A zero row of the $2\times2$ array of blocks $A_{e,f}$ means a left eigenmatrix. A zero column means a transposed eigenmatrix. If neither occurs, two opposite blocks are nonzero. For each choice of $f$ use all products of two entries of $A_{\mathrm i,f}$ and two of $A_{-\mathrm i,-f}$, allowing repeated entries. Denote the resulting quartic vector by $b(W)$.

[Lean proves](lean/SP03/ProjectiveCeilMixed.lean) that $b(W)\ne0$ on a non-sector direction. For a sector direction both $b(W)$ and its first variation in every direction vanish. Each product has at least two vanishing factors there. At the residue prime the [checker](code/projective_ceil.py) uses $\mathrm i=469$. A subset of 1,728 quartics has rank 96 on the 96 listed classes, calculated by restriction of scalars to the prime field. Changing the sign of $\mathrm i$ permutes the full collection of quartics.

## Comparing nullities

Use the [direction equations and conic jets](CONE.md) with the diagonal reducing to $(1,5,12,70,23,68,83,37)$. Work with integral coefficients at this place. Let $L_5$ be the matrix of degree-five relations on monomials in the matrix entries. Include all monomial multiples of the linear and quadratic equations to degree five. The row vectors in the dual of the quotient are identified with columns in $\ker L_5$. Let $Q$ read the coefficients for all polynomials $x_i b_j$, where $x_i$ ranges over matrix coordinates.

* [The graded calculation](code/check_cone_ranks.py) gives residue nullity 360 for $L_5$. The 24 free linear coordinates used there are valid because the original linear rows have rank 40. The 96 listed evaluation columns belong to this kernel.
* Over characteristic zero the eight conics each contribute eleven value rows and two sets of eleven first derivatives at $[1:t]$, $0\le t\le10$. These $264$ columns belong to $\ker L_5\cap\ker Q$ by the jet identities and the quartic vanishing. They are independent since [their reductions](logs/cone-ranks.txt) have rank 264. The lift of the conic parameters is as in [the original place argument](CONE.md). This step needs neither interpolation of entire conic summands nor calculations with degree six.

Suppose $W$ is a non-sector direction. At the auxiliary place choose an integral representative $X$ with $X_h=1$. Append to $L_5$ the rows
$$
     Q_{i,j}-X_i Q_{h,j}.
$$
Over characteristic zero they annihilate the $264$ jets and the evaluation at $W$. The latter is independent of those jets because $Q$ evaluates there to $W\otimes b(W)\ne0$. The augmented nullity is therefore at least 265.

On reduction the nullity can only increase. On the 96 listed evaluation columns for $Y$, the appended rows have values
$$
       (Y_i-\bar X_i Y_h)b_j(Y).
$$
If no $Y$ is proportional to $\bar X$, every first factor vector is nonzero. Independence of the 96 quartic vectors then gives 96 independent image columns. The residue nullity of the augmented matrix is at most $360-96=264$, a contradiction. Thus the reduction represents a listed class, and its charts are clean.

[Lean verifies the nullity comparison and both dimension inequalities](lean/SP03/ProjectiveCeilRank.lean), and [the resulting implication](lean/SP03/ProjectiveCeil.lean) yields `PoleVariation.ChartTest d` and `PoleVariation.ConicPoles d` when supplied with `Graded`. The required witness consists of the matrix presentation and evaluation identities, the two nullity bounds, and independent quartic images of 96 residue evaluations. The comparison between the JSON list and the six families is external. No externally computed rank is asserted as a Lean theorem.

## Reproduction

Run from the workspace root with the pinned Lean toolchain and the Python dependencies of [SP-03](requirements.txt). The numerical checks used Python 3.15.2 and python-flint 0.9.0.

```sh
python3 symplectic-ed/code/projective_ceil.py
python3 symplectic-ed/code/check_cone_ranks.py
lake build +SP03.ProjectiveCeil
```

The first command recomputes the six representatives, their witnesses and the mixed quartic rank and compares the generated Lean file byte for byte. Pass `--write` to regenerate that file. The second command also checks the additional degrees used by the earlier argument.

## Declaration of AI assistance

An OpenAI Codex agent developed the scalar chart certificates and the one-degree transfer argument, wrote this note, and generated the associated Lean formalization and Python calculation.
