# TR-31 recent literature search, 2026-12-29 (America/New_York)

The scope was public, indexed English-language material available on that date. Counts are snapshots, with no guarantee that a service indexes all manuscripts. The search found no claim of a complete solution or of a fifth exception. This conclusion does not establish priority for any new result.

## Status sources and notation

* [OpenProblemsInNLA, TR-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-31/README.md) has a status check dated 2026-09-10 and reports a partial solution.
* [Clopen OP-00139](https://clopen.solutions/OP-00139/) was marked open, last literature check 2026-10-06. Its account cites the repository at commit e375a6f and reports computational coverage through vector dimension 15 and rank 12.
* [Oneto and Ventura (2025), §2.2.3](https://link.springer.com/content/pdf/10.1007/s40574-025-00472-9.pdf), p. 757, Conjecture 2.16 lists the four projective triples. The substitution is k=p−1, n=N−1 and r=s. Their statement n≤15 would correspond to N≤16, differing from Clopen. Use the primary sources for the largest checked formats. Their Theorem 2.15 uses the cone dimension. The exterior degree must be k+1 and the final subtraction in the application must use parentheses around the full cone dimension.
* [Bernardi et al. (2018), §4](https://www.mdpi.com/2227-7390/6/12/314) surveys the Grassmannian conjecture, codes and osculating projection results. For notation in the latter, compare [Massarenti and Rischter](https://arxiv.org/abs/1610.09332).

## Review of theorem scope

* [Blomenhofer and Casarotti, arXiv:2312.12335v2](https://arxiv.org/pdf/2312.12335v2), revised 2024-01-23, is listed as in press at Selecta Mathematica on [Blomenhofer's publications page](https://a44l.github.io/publications.html). This audit concerns v2. In Lemma 3.2 the generic intersections of a fixed general test space with successive sums have dimensions a_m. Their dimensions increase weakly by inclusion. A positive plateau allows one generic summand to be replaced without changing the intersection, by comparing both sums with their common extension by one point. Replacing all summands successively gives a fixed nonzero subspace in the intersection of all general sums. Membership extends to all tuples of maximal span dimension by the vanishing of augmented minors. The intersection is invariant, so irreducibility forces the sum to fill. For ordinary Grassmannians the ambient exterior representation is irreducible, as diagonal weights separate the coordinate wedges and permutations act transitively on them. Thus Corollary 3.5 applies with cone dimension d=p(N−p)+1 and ambient dimension M=binom(N,p). It gives independence for s≤M/d−d and filling for s≥M/d+d. Section 4, Conjecture 4.2 and Theorem 4.3, displays p(N−p) in place of d. Its larger displayed subcritical threshold does not follow by direct substitution into Corollary 3.5. The bounds above avoid this issue.
* [Blomenhofer and Casarotti, arXiv:2509.10443](https://arxiv.org/pdf/2509.10443), §3 extends stationarity to reducible settings. Corollary 3.4 retains the ±d bounds for a single cone. [Blomenhofer and Lovitz, arXiv:2608.21562](https://arxiv.org/pdf/2608.21562), §5 studies uniqueness and border skew rank under Kruskal hypotheses for exterior degree three. These results give no announced classification at all ranks.
* [Galgano, arXiv:2410.08158](https://arxiv.org/abs/2410.08158) studies secant lines and local geometry. [Bidleman and Oeding, arXiv:2211.01469](https://arxiv.org/abs/2211.01469) study restricted secants. The recent papers on [directional defects](https://arxiv.org/pdf/2609.27047) and [Schur apolarity for flags](https://arxiv.org/pdf/2609.09301) offer related techniques. None claimed a general TR-31 proof in the portions inspected.

## Reproducible catalog searches

The following are HTTP GET requests. The final query strings can be reproduced with percent encoding. For counts, inspect the Hexagon matching-works heading or the Zenodo JSON field `hits.total`. Counts do not refer to peer-reviewed papers.

* [Hexagon](https://hexagonmath.org/search?q=secant&per_page=100) with `per_page=100` and `q` equal to `nondefectivity`, `TR-31`, `secant`, `grassmannian` returned 0, 0, 26 and 66 results respectively. Screened the secant titles and filtered Grassmannian entries for terms including defectivity, secant, alternating tensors, Baur, Draisma and Plücker embedding. [Hexagon 2612.05112v1](https://hexagonmath.org/2612.05112v1) discusses Casarotti–Postinghel's projection argument for powers of forms, a distinct paper from Blomenhofer–Casarotti. [2612.00124v1](https://hexagonmath.org/2612.00124v1) concerns ordered positive flags. No match for TR-31 was found.
* [Zenodo records API](https://zenodo.org/api/records?q=grassmannian%20AND%20secant&size=10), `size=10`, with `q` equal to `grassmannian AND secant`, `Grassmannians AND secant`, `Draisma AND Grassmannians`, and `alternating AND tensor AND secant` returned 7, 4, 0 and 1 records respectively. Earlier requests using quoted phrases with `size=30` returned HTTP 400. The API abstracts by José Torregrosa Jiménez discuss [equations at (4,8,3)](https://doi.org/10.5281/zenodo.23916400), [equations at (4,8,4)](https://doi.org/10.5281/zenodo.23961932), [nonnormality at (3,9,4)](https://doi.org/10.5281/zenodo.24367903) and [occupation number polytopes](https://doi.org/10.5281/zenodo.24683945). These are relevant prior studies of the exceptional formats. No conclusions from those preprints are needed here.
* [arXiv export API](https://export.arxiv.org/api/query?search_query=all%3AGrassmannian%20AND%20all%3Asecant&max_results=30&sortBy=submittedDate&sortOrder=descending), parameters `max_results=30`, `sortBy=submittedDate`, `sortOrder=descending`, `search_query` equal to `all:Grassmannian AND all:secant` or `all:nondefectivity AND all:Grassmannian`. The first nine most recent titles were screened in each search where available. The second query surfaced only arXiv:2312.12335. A separate full-text arXiv search used the strings below.

```text
Grassmannian secant varieties Baur Draisma de Graaf defectivity
alternating tensor generic border rank tangent space nondefectivity Grassmannian
Nondefectivity of invariant secant varieties Blomenhofer Casarotti
```

Representative general web queries are included below. Site filters are limited to indexed pages. For example the site-specific Zenodo searches missed material found through the records API.

```text
"four-exception" "alternating tensor" conjecture
"TR-31" "four-exception" conjecture tensors site:github.com
"Grassmannian" "nondefectivity" site:github.com
"Baur-Draisma-de Graaf" 2026 Grassmannian conjecture
"Grassmannian secants" "2026"
"stationarity lemma" "nondefectivity" 2026
"Nondefectivity of invariant secant varieties" published 2026
"secant varieties of Grassmannians" 2026 site:arxiv.org
"Grassmannian" "secant" "conjecture" site:hexagonmath.org
"secants" "Grassmannians" site:zenodo.org
"Grassmannian" "secant" "Baur" site:zenodo.org
"secant varieties" "Grassmannians" defectivity 2026 site:mathoverflow.net
"Grassmannian" "secant" site:math.inc
"nondefectivity" "secant" site:openai.com
"secant" "Grassmannian" "conjecture" site:deepmind.google
"Grassmannian" "secant" site:harmonic.fun
```

## Follow-up on prior art for the finite reductions, 2026-12-29

### Finite ranges and numerical evidence

The [McGillivray preprint](https://arxiv.org/pdf/math/0511683), Theorem 2.1, uses projective indices. Its numerical evidence covers all admissible degrees at N≤14 and p≤6 at N=15. Section 4's implementation replaces a factor by coordinate vectors and computes a numerical rank. Its final tables omit the middle degree p=7 at N=15. The [Baur–Draisma–de Graaf author manuscript](https://math-unibe.ch/jdraisma/publications/secantdimsv4.pdf), §4.1, reports the complete range through vector dimension 15. [Draisma's software page](https://math-unibe.ch/jdraisma/index.php?location=programs) links [SeDiMO v.3](https://math-unibe.ch/jdraisma/programs/sedimov3.tar). Reading the archive's README and grassmannians.g as text showed a worked example looping through type A ranks 1 to 8, i.e. vector dimensions 2 to 9. Its included affine sequences for (3,7), (4,8) and (3,9) match the four exceptions.

The higher cutoffs in secondary sources are inconsistent. [Ottaviani's slides](https://people.dimai.unifi.it/ottaviani/SANDIEGO.PDF), slides 34–35, use the projective triples and report Monte Carlo computations with n≤16 attributed to Draisma in 2006. Literally translated this would mean N≤17. The 2025 Oneto–Ventura survey would give N≤16. This search did not locate a matching primary computational report, input set or certificate collection for either stronger all-degree assertion. Absence of such a source does not establish that no one had performed these computations.

### Prior induction techniques and identical counts

[Abo–Ottaviani–Peterson](https://arxiv.org/pdf/0901.2601), §4, applies codimension-six specialization to ordinary degree-three Grassmannians. Their bibliography lists a further computer-aided induction as in preparation. A search by that title did not locate a separate completed paper. Ottaviani's slides 36–44 describe a splitting argument for joins and a codimension-six approach to the asymptotic generic rank.

[Torrance and Vannieuwenhoven](https://doi.org/10.1090/tran/8340), *Trans. Amer. Math. Soc.* **374** (2021), 4815–4838, [preprint v2](https://arxiv.org/pdf/2005.12436v2), is an essential precedent. Section 4 develops Brambilla–Ottaviani lattices and finite differences. Lemma 4.4, Theorem 4.7 and Corollary 4.8 give an induction with finite tests and propagation from adjacent ranks. Section 6 implements the method for Chow varieties with period 27 and includes modular rank computations with BLAS. Example 4.11 treats a product of projective space with a Grassmannian of lines via work of Wan. The statement there concerns a product with a second exterior power.

In fact the arithmetic of their cubic Chow example coincides exactly with degree three here. For their variable t=N−3, the affine ambient and one-point dimensions are binom(t+3,3) and 3t+1. Their (6.1) and Table 3 give our lower count with this substitution. The identity can be checked over a single period using

```python
a = [27*((9*t*t + 51*t + 82)//162) - (3*t*t + 17*t)//2 for t in range(27)]
assert a == [0,-10,4,-12,-4,1,3,2,-2,-9,8,-5,6,-13,-8,-6,-7,-11,9,-1,13,-3,5,10,12,11,7]
```

Indeed a shift of 27 increases the quantity inside the floor by the integer 3t+49. Equal parameter counts do not identify the tangent matrices. [Arrondo and Bernardi](https://arxiv.org/pdf/0903.2757), Conjecture 0.1 and Example 1.9, discuss a failed equality of generic filling ranks between Grassmannians and split forms. In particular the cubic Chow variety in five variables fills at rank three whereas the Grassmannian of three-planes in seven dimensions needs rank four. Thus the Chow calculations alone cannot prove the Grassmannian result.

[Doležálek and Ken](https://arxiv.org/pdf/2503.21972), Remark 3.13, use mixed induction steps in the Segre–Veronese setting. [Vannieuwenhoven's 2026 algorithm paper](https://lirias.kuleuven.be/retrieve/a941d763-7991-41e5-9c05-ff482d7ac02f), proof of Theorem 4.7, uses nondefectivity for N=ps in its low-rank analysis. These provide related methods. No source in this follow-up established the Grassmannian base tests, the specific 27,27,6 mixed induction for ordinary exterior cubes, or the entire degree-three assertion. Attribution should distinguish the application and its verified inputs from the established counting techniques.

Representative additional searches, with the final three queries also used for full-text arXiv retrieval, were as follows.

```text
"A computer-aided induction for secant varieties of Grassmann varieties"
"Grassmannians of planes" "codimension" 27 conjecture
"Grassmannians of planes" nondefectivity conjecture proof 2026 Abo Ottaviani Peterson
"trivectors" "generic rank" alternating tensors 2026
"Brambilla-Ottaviani lattices" secant varieties nondefectivity alternating tensors
"Brambilla–Ottaviani" "Grassmann" induction conjecture secants Vannieuwenhoven
"secant" "Grassmann" "Abo" computation n≤16 non-defectivity experiments
"Grassmannians" "Baur" "McGillivray" 16 17 defectivity computations
"Grassmannians" "secant" "n ≤ 17" Grassmann varieties Baur
"Brambilla-Ottaviani" "2025" site:arxiv.org Secant varieties algorithm
"secant varieties of Grassmannians" computations rank numerical software site:github.com
site:math-unibe.ch/jdraisma Grassmannians "secant dimensions" computations data
Brambilla Ottaviani lattice mixed steps secants Grassmannians 27 quasiquadratic
computations nondefectivity secant Grassmannian conjecture through n=16
secants alternating tensors dimension four exceptions conjecture Grassmann 3 planes induction exact
```

## Six-coordinate cross-check, 2026-12-29

For N=6k the small-step endpoints in this project are 2k²−k+1 and 2k². Subtracting their respective nominal column counts from and comparing with M gives lower slack 8(k−1)(2k−1) and upper excess 2k(k−1). Their second backward differences are 32 and 4. Their first backward count differences are 4k−3 and 4k−2. Both sets agree with the two-cut and one-cut free counts in [Abo, Ottaviani and Peterson](https://arxiv.org/pdf/0901.2601), Propositions 4.3 and 4.4 at n=6k−1.

The one-cut *tagged* counts can be changed. Substitution into Theorem 1.5 of that preprint, keeping the separate roundings, gives lower floor(2k²−10k/9+217/162) and upper ceil(2k²+8k/9−161/162). The project bounds improve these at k≥4 and k≥2, respectively. Theorem 4.5 there instead prints floor(2k²−10k/9+361/162) and ceil(2k²+8k/9−179/162), with combined rounding. The project lower bound beats even that displayed lower threshold for k≥12. I did not locate the exact new thresholds in the additional searches below. Their close dependence on the AOP proof should be acknowledged.

```text
"Grassmannians" "2k²" "6k" nondefectivity Abo Ottaviani Peterson secants 3-planes
"secant varieties" "2k^2" "Grassmannians of planes" Abo 6k
"Abo" "6k" "Grassmannians of planes" secants n divisible by six generic rank alternating tensors
```
