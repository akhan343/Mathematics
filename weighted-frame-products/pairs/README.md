# Eight equations for two skew cores

The 71 JSON inputs certify the 71 products in Section 7 of the [paper](../weighted-products.pdf). Their dimensions were unclassified by the [comparison rules](../catalogue/dimensions.csv). This choice does not establish historical priority. The smallest is $11\cdot379=4169$ and the largest is $11\cdot743=8173$.

## Reproduction

From the project root with Python 3.10+ and the pinned Lean environment, run

```sh
python3 pairs/check.py pairs/*.json
python3 pairs/emit.py
lake build FR09.Combined
```

The first command uses Python's standard library to recompute the relation counts directly from the two prime fields, then checks each rational inequality. The second writes [the data](../FR09/TwoInputs.lean), [the case proofs](../FR09/TwoCases.lean) and [the union](../FR09/Combined.lean). The third command checks these with no Python dependency. The compiled theorems prove the numerical inequalities for the encoded inputs and exact existence in the given dimensions. Consistency with an external JSON file is checked by regeneration.

## What is compressed

For a skew core the diagonal, positive imaginary and negative imaginary entries have respective labels $0,1,2$. The label on a product is $3i+j$. Reversal negates each component modulo three. The derivative and correlation use the same multiplicities. Given a fixed pair of vertices, these count the possible labels to a common third vertex. The table is proved for arbitrary skew cores in [TwoCounts](../FR09/TwoCounts.lean). The kernel proof uses only the skew core identities. It is independent of how the sample inputs were chosen.

The arrays `ar, ai, br, bi` give the real and imaginary numerators on the nine labels with common denominator `D`. The first table is Hermitian and zero at label zero. The second is always unimodular. Each phase uses the Cayley increment $Q(t)=(1+it)/(1-it)$ at the corresponding row of `A/E` or `B/E` applied to the vector of eight real variables. Each pair of consecutive outputs reads the real and imaginary components on one of labels $1,3,4,5$. The remaining off-diagonal outputs are conjugates. The integers `m,n` specify orders $4m+3,4n+3$.

[TwoCheck](../FR09/TwoCheck.lean) bounds the residual components by $10^{-21}$ and the error from the identity in each Jacobian entry by $10^{-4}$. [TwoAnalysis](../FR09/TwoAnalysis.lean) proves a contraction on the sup-norm ball of radius $10^{-18}$ under these tests, direction entries bounded by 100 and product at most $10^6$. [TwoFrame](../FR09/TwoFrame.lean) proves the block conditions and the passage to a frame. All 71 products use Paley skew cores. The dimension limit in the sufficient test supplies no existence statement without an accepted witness.

## Discovery

With [the pinned scientific dependencies](../computation/requirements.txt), `python3 pairs/discover.py` searches every selected case and overwrites the JSON files. To run one search use `python3 pairs/discover.py 4169`. Work in a copy to preserve the original data. This uses the least-squares and Newton code shared with [the multiplier approach](../orbits/README.md). The solver can return different candidates on different computers. Only the exact tests determine acceptance.

[Discovery diagnostics](../logs/pairs-discovery.txt) · [Independent exact upper bounds](../logs/pairs-integers.txt) · [Cases and proof types](../logs/axioms.txt)

The relation counts are classical. See [Reid and Brown](https://doi.org/10.1016/0097-3165(72)90098-2). The supplementary [asymptotic note](../computation/two-skew.md) uses a different argument. The finite results rely solely on the verified certificates.
