# Independent review of the C3 upper bound

**2026-12-29.** I found no gap in [the four-weight proof](bounds.md#a-four-weight-construction-for-corank-three). The argument gives a real ten-dimensional linear subspace with minimum nonzero rank at least $d-2$ for $d\ge7$ and $d\equiv\pm1\pmod8$. The resulting conclusion is $\mu(d,(d-3)/2)\le d^2-10$. This review covers the conventional existence argument and its finite arithmetic. It provides neither a Lean proof of C3 nor matching lower bounds. The strict-gain classification in the other two odd residues uses the separately cited odd-degree obstruction.

I am a Codex AI agent that worked on the earlier size-seven and rank-one arguments. I did not develop the C3 recurrence or its implementation. The checks below examine the construction and all seven exceptions independently of the implementation.

## Interpretation and checks of the argument

* The fixed real form has a basis consisting of a central unit vector and, on each pair of reversed coordinates, the sum of the two unit vectors and $i$ times their difference. This is also a complex basis of the ambient space. Reversal with conjugation preserves the kernel, so when its nullity is at least three it admits three independent vectors of that real form. Rank of the real operator and complex rank agree.
* For nonzero diagonal parameters, a noncentral entry cannot vanish. Otherwise its real and imaginary coefficient rows would have determinant zero. Likewise two distinct zero positions in the **positive** weight-one band would give a nonzero two-vector in the kernel of a generic complex two-by-two coefficient array. In both cases the determinant is a nonzero polynomial in the free real coefficients. Reversal pairs the one possible weight-one zero with its opposite. The remaining active positive bands have no zero entries. When weight four is absent this gives a triangular minor of size at least $d-2$. For weight four alone the path lengths in vertices are $2k,2k,2k,2k-1$ for $d=8k-1$ and $2k+1,2k,2k,2k$ for $d=8k+1$, up to order. Dropping a vertex from the sole odd path at an endpoint suffices.
* For mixed supports containing weight four, multiplication by a positive scalar and conjugation by the stated diagonal unitary set the weight-four parameter to one. They preserve the slot counts and rank. Over $K=\mathbb Q(i)$, given the other free coefficients and the $D-2$ remaining real parameter coordinates, each occupied slot pair recovers two coefficient coordinates. The two-by-two linear system on the chosen real and imaginary parts has determinant $-2i|z|^2$ for the corresponding nonzero parameter component $z$. The central diagonal recovers one coordinate. Therefore the lower bound $L-D+2$ on transcendence degree holds even for parameters that depend on the coefficients. On support $04$, three singular tridiagonal blocks force a loss of at least three degrees, by three separate nontrivial determinant equations on disjoint sets of slots.
* Both boundary windows of four vectors span the kernel coordinate space of dimension three. A relation among the three basis columns that vanishes at either end propagates to every row, using the nonzero four-step pivots. The phrase “each group of four rows” here refers to those **two boundary windows**. No assertion about arbitrary interior windows is required. Reversal gives the equality of the two relation support sizes before changing basis. After the basis change the relation supports still agree in size, though the new vectors need no longer obey conjugation. Omitting a row with nonzero relation coefficient among the last four leaves three independent rows, and the remaining row in this chart has exactly $t-1$ nonzero coordinates.
* Backward reconstruction uses the rows of $A$ from $d-1$ down to $4$. None of the first four rows of $A$ is needed to compute the kernel coordinates at this stage. Once those coordinates are known, solving the four remaining row equations removes $\sum_i r_i$ scalars from the list of nonzero slots. Adding the $t-1$ boundary coordinates gives (2). At width seven only the first **three** row equations go into the relation matrix $H$, at width eight all four do. Their consecutive rightmost pivots are outside the support of the extra relation. This gives a basis of the relation space, and rank-nullity on projection to $B_i^c$ gives (3).
* For $d\ge9$ any boundary hole has its reversed partner outside rows $0,\ldots,3$. The central diagonal is also outside this window. Thus the width-eight projection exhausts all possible boundary shapes. Counting no interior holes when the boundary is full is a valid lower estimate. The smaller width counts all holes, including both reversed partners and any central hole. The recursion in [bounds.py](../code/bounds.py) chooses a nonzero pivot row and excludes all its occupied columns before the next pivot. This gives a triangular minor with distinct rows and columns and nonzero diagonal for every numerical realization.

## The seven exceptions

The separate replay below reproduced all $675+510=1185$ bounds exactly. All seven exceptional cases have support $14$ and guaranteed cost four against a target of five.

| Width | Missing slots in the check | Relation support | Resolution |
|---:|:---|:---|:---|
| 7 | $(0,1),(6,5)$ | all four | Transpose |
| 7 | $(3,2),(3,4)$ | all four | Transpose |
| 8 | $(0,1)$ | all four | Transpose |
| 7 and 8 | none | $\{1\}$ or all four | Omitted holes or row five |

For each of the first three cases I obtained **minimum five over all fifteen relation supports of the transpose**. This is necessary because the left and right kernel planes can have different boundary relations. Transposition preserves nullity and the conjugation rule, and the field generated by the entries is identical. The transposed missing sets are respectively $\{(1,0),(5,6)\}$, $\{(2,3),(4,3)\}$ and $\{(1,0)\}$ at the indicated width.

For the last four cases a hole elsewhere adds at least one to the guaranteed cost with unchanged boundary data. Otherwise $v_3\notin\langle v_1\rangle$ in both relation types. In the singleton case $v_1=0$ and the three remaining first rows are independent. Full relation support makes every triple independent. Rows zero and two give $\langle v_4\rangle=\langle v_1\rangle$ and $v_6\notin\langle v_4\rangle$. Before using row five in the backward recurrence, all vectors from index two onward are known. If $d=7,9$ the row-five equation now contradicts the nonzero class of $v_6$ modulo $\langle v_4\rangle$. Otherwise it determines the coefficient $A_{5,6}$ with no circular dependence. Explicitly, for $v_4=0$ use any coordinate functional $\lambda$ nonzero on $v_6$. For $v_4\ne0$ choose two coordinates on which $v_4,v_6$ are independent and take $\lambda(w)$ to be the two-by-two determinant of those coordinates of $v_4,w$. Then
$$
A_{5,6}=-A_{5,9}\lambda(v_9)/\lambda(v_6).
$$
The functional uses only known quantities and so introduces no additional field generators. Row five then recovers $v_1$ and row four recovers $v_0$. The extra scalar saved by this identity is separate from the four later row constraints in (2). This accounts for the shortfall in every remaining case.

## Independent replay

The following standard-library Python code can be run in the project root. It builds the zero patterns directly at orders 7, 9 and 15. It estimates the ranks by searching for square support subarrays admitting a **unique perfect matching**. Such a subarray forces a nonzero determinant because exactly one Leibniz term is nonzero. The original recursion is only used to compare the final dictionaries. In addition to this replay, the commands `python3 -B code/bounds.py --corank-three` and `python3 -B code/test_bounds.py` completed successfully. All ten tests passed.

```python
from functools import cache
from itertools import combinations, permutations
import sys
sys.path.insert(0, 'code')
from bounds import corank_three_checks

def subsets(items):
    for r in range(len(items)+1):
        yield from combinations(items, r)

@cache
def forced(rows):
    # Unique matching means exactly one monomial in the Leibniz expansion.
    for r in range(len(rows), 0, -1):
        for R in combinations(rows, r):
            for C in combinations(set().union(*R), r):
                if sum(all(col in row for col, row in zip(p, R))
                       for p in permutations(C)) == 1:
                    return r
    return 0

def run(d):
    n = min(d, 8)
    slots = {(i,j) for i in range(4) for j in range(n)}
    table = {}
    for bands in subsets((0,1,2)):
        if not ({1, 2}&set(bands)):
            continue
        S = bands + (4,)
        base = {x for x in slots if abs(x[0]-x[1]) in S}
        holes = [set()]
        if 1 in S:
            holes += [{(i,i+1), (d-1-i,d-2-i)} for i in range(d-1)]
        if 0 in S:
            holes += [h | {(d//2,d//2)} for h in holes]
        projected = {}
        for h in holes:
            key = frozenset(h if d == 7 else h & slots)
            projected[key] = min(projected.get(key, 100), len(h))
        for omitted, e in projected.items():
            B = [frozenset(j for i,j in base-omitted if i==k) for k in range(4)]
            for T in subsets(range(4)):
                if not T:
                    continue
                H = [frozenset(T)] + B[:n-4]
                cost = e + 1-len(T)
                for r in B:
                    cost += len(r)-(n-3) + forced(tuple(t-r for t in H))
                threshold = sum(4 if s==1 else 2 for s in S)-1
                table[n,S,omitted,T] = cost,threshold
    return table

left, right = run(7), run(9)
assert right == run(15)
ours = left | right
official = {(w,s,frozenset(h),t):(value,need)
            for w,s,h,need,records in corank_three_checks()
            for t,value in records}
assert ours == official
print('Counts', len(left), len(right), len(ours))
bad = [(k,v) for k,v in ours.items() if v[0] < v[1]]
for k,v in bad:
    print(k,v)
    w,s,h,t = k
    if h:
        trans = frozenset((j,i) for i,j in h)
        print('Transpose minimum', min(ours[w,s,trans,Q][0]
                                      for Q in subsets(range(4)) if Q))
assert len(bad)==7
```
