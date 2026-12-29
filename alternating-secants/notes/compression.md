# Linear flattenings and the critical ranks

Research and audit date 2026-12-29, America/New_York. The written proof is in [compression.tex](../compression.tex). The direct proof and the comparison with the critical ranks are checked in Lean. These results concern a limitation of a proof method. They establish no new secant dimensions.

## Provenance and search

The initial attempt considered ordinary contractions to matrices between exterior powers. For a k-fold contraction, the rank on a nonzero decomposable tensor is binom(p,k). Comparing this with the smaller matrix dimension can rule out one type of obstruction. To cover arbitrary linear maps, I then considered restricting the map to the orbit of a Vandermonde frame under independent diagonal scalings. Its maximal minors are nonzero constants times square-free monomials. That family uses N parameters. Scaling by values of a common monic degree-(N−p) polynomial instead gives a spanning family with just N−p parameters. This is a coordinate realization of a classical construction.

* [Arrondo and Bernardi, Lemma 2.1](https://arxiv.org/pdf/0903.2757) recall the Veronese inclusion in the Grassmannian. Their n and d correspond to N−p and p. Their subspace of forms divisible by a fixed form becomes precisely the sampled space after dehomogenizing and changing basis by evaluation at N distinct nodes. The proof here directly isolates each exterior basis vector.
* [Efremenko, Garg, Oliveira and Wigderson](https://arxiv.org/pdf/1710.09502), especially §§3–4, use factorization to bound ranks on a coefficient space. [Garg, Makam, Oliveira and Wigderson, Theorem 8.4 and Corollary 8.5](https://arxiv.org/pdf/1904.04299) give the Waring bound with the optimized sum of two binomial coefficients. In the corollary set n=N−p and d=p. Combined with the Veronese inclusion this yields the numerical bound in this work. The common compression proof uses the same coefficient idea. We record an elementary polynomial argument, matrix amplification and the exact cutoff for the comparison with the lower critical rank. No claim of priority is made for the Waring barrier or the Veronese construction.
* [Buczyński, Theorem 1.3](https://arxiv.org/pdf/2602.11309) gives a general geometric obstruction in terms of cactus varieties. An earlier [cactus rank bound for Segre–Veronese varieties](https://arxiv.org/pdf/1707.06389) supplies additional context. There is no scheme-theoretic premise in the Lean argument.

Representative web queries of that date were as follows.

```text
rank methods barrier alternating tensors exterior powers flattenings Grassmannian skew rank EGOW
Young flattening rank ratio irreducible Schur module Grassmannian border rank lower bounds
"rank methods" barrier symmetric tensor rank binomial coefficient 2026 Makam limits flattening squarefree
"rank methods" "compression" tensor lower bounds common subspaces coefficient spaces determinants border cactus
"cactus rank" "Grassmannian" arbitrary skew symmetric tensors upper bound
Grassmannian Veronese subvariety n minus d planes rational normal curve Plucker coordinates Arrondo Bernardi
```

The search did not locate the comparison table for TR-31. That observation does not establish originality.

## Semantic checks

All names below have namespace `TR31.Compression`.

* `polynomial_compression` works over an infinite field for a matrix family in q parameters admitting degree-bounded polynomial representatives at every translated origin. `sample_polynomial` supplies these translated polynomials for the exterior problem, with total degree at most p. The implication to the full image uses `unitWedge_eq_smul` and `expand_wedge`. It needs only linear spanning of the samples.
* `common` quantifies over complex linear maps from Mathlib's exterior power to matrices with arbitrary finite index types. Its input rank bound is on every vector of `TR31.cone`. Its conclusion places the two subspace quantifiers before the universal quantifier on the exterior vector. For arbitrary k+b+1=p the codimension and dimension bounds use b and k, respectively. The choice in `rank_bound` is k=floor(p/2), b=floor((p−1)/2).
* `block_rank_bound` allows a different alternating tensor in every block. The common input subspace works independently in every block column and its image belongs to the common output subspace in each block row.
* `bound_le_critical_iff` proves both directions under 3≤p and 2p≤N. It compares the explicit numerical upper bound with the floor of the dimension ratio. This does not assert that some flattening attains the numerical bound. `critical_minor` covers all row and column selections of size rs+1 and every ambient alternating tensor for s at or above the floor and N at or above the cutoff.
* This rules out finding a defect there by the usual subadditivity estimate from decomposable rank r. Separate rank estimates on sums, nonlinear equations and other techniques remain possible.

Run the following from the project root to reproduce [the audit log](../logs/compression-lean.log).

```sh
(lake build TR31.Compression && lake env lean code/CompressionAudit.lean) >logs/compression-lean.log 2>&1
```

The seven principal theorem audits list only `propext`, `Classical.choice` and `Quot.sound`. This is a source and axiom audit in the same Lean toolchain.
