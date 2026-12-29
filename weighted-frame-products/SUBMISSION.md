# Drafts for review · 29 December 2026

**No submission has been sent.** These materials describe partial results. Add a permanent public source revision, archive digest and contributor details before sending. The archive can be identified locally using the release checksums. The repository and journal have different review procedures.

## Proposed OpenProblemsInNLA issue

**Suggested title** — FR-09 partial progress on redundancy-two complex ETFs, weighted products and finite existence certificates

### Affected entry

[FR-09, Frames and matrix designs](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/frames-and-matrix-designs/FR-09/README.md). This concerns exactly $2d$ complex unit vectors with frame operator $2I_d$ and squared inner-product modulus $1/(2d-1)$ between distinct vectors.

### Correction or result

Please retain **Partially resolved** and consider adding the following results after review.

For $m\ge2$ with $2m-1$ a prime power, the weighted product gives dimension $mq$ whenever $q>2m$ is a prime power congruent to 3 modulo 4. An additional uniform theorem covers all sufficiently large prime powers $q\equiv5\pmod8$ for all such $m$ with $2m<q$. The threshold is not evaluated. An endpoint construction gives $m(2m+1)$ from dimension $m+1$ with the same seed hypothesis.

The finite theorem proved in Lean covers every dimension from 2 through 532 and a total of 7,624 distinct integers through 8,192. The stronger interval claim through 8,192 uses external, exact integer certificates for 437 further odd cases and a formally proved reduction. The unrestricted universal quantifier remains open. There is no proposed counterexample.

### Evidence

The proposed manuscript is [Weighted products and local certificates for redundancy-two complex equiangular tight frames](weighted-products.pdf), Sections 2–8. The key variation on [Glazyrin](https://arxiv.org/abs/2608.16116) is to use the complementary supports of $iXM$ and $M$ separately. For a reversing involution $M$ of a conference seed $X$ of order $N$, the matrix
$$
 X\otimes I+iXM\otimes A+M\otimes B
$$
has the required entries. Pairwise anticommutation and commutation of the weights reduce its square to $(N-1)A^2+B^2=N(q-1)I$ in the two weights. The manuscript gives the scalar solutions for skew cores, a Fourier argument with a uniform threshold, and separate finite certificate methods. The analytic and cyclic methods build on [Fallon and Iverson](https://doi.org/10.1093/imaiai/iaaf008), [Iverson, Jasper and Mixon](https://arxiv.org/abs/2410.17379) and [Colbrook's submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/51).

The target and semantic comparison are in [REPORT.md](REPORT.md). Reproduction uses Lean 4.37.0-rc1 with the [pinned manifest](lake-manifest.json). Main declarations in namespace `FR09` include `vectors_iff_conference`, `product_etf`, `endpoint_etf`, `uniform_product`, `Census.extended_vectors`, `Census.final_list` and `Census.extended_iff`. The last is an equivalence with a finite remaining premise. The [build](logs/build.txt), [transitive audit](logs/axioms.txt) and [kernel replays](logs/kernel.txt) document local reruns. The [standalone instructions](README.md) include both integer replays. These checks were conducted by AI agents. Independent human review and verification against a public revision are outstanding.

### Rating implications, if any

No rating change is requested. The unbounded remaining problem has not been eliminated. This issue does not request “Solved” or “Lean verified” status for the full conjecture.

---

## Proposed Hexagon deposit

**Title** — Weighted products and local certificates for redundancy-two complex equiangular tight frames

**Subject areas** — Frame theory and matrix design. MSC 2020 codes 42C15, 05B20, 15B57, 65G20.

**Abstract**

Let $E(d)$ denote existence of a complex equiangular tight frame of $2d$ unit vectors in dimension $d$. Assigning different Hermitian weights to two disjoint supports of a reversing conference seed gives $E(mq)$ whenever $2m-1$ and $q$ are prime powers, $m\ge2$, $q>2m$, and $q$ is 3 modulo 4. A Fourier construction and two limiting arguments give the same conclusion for all sufficiently large prime powers $q$ congruent to 5 modulo 8, uniformly in the permitted $m$. A rectangular derivative test gives a quantitative family of zeros of the cyclic equations. Lean 4 verifies the product theorems and existence in 7,624 dimensions, including every dimension from 2 to 532. Additional external integer certificates prove the interval through 8,192. The all-dimension conjecture remains open.

**AI disclosure** — GPT-6, used through OpenAI Codex, generated the manuscript, Lean proofs, programs, numerical searches and audit materials. The search and review included parallel AI agents. Previous mathematical contributions are acknowledged in the manuscript. The work awaits human mathematical review.

**Deposit checklist**

* The source archive `release/weighted-products-hexagon.zip` has one self-contained pdfLaTeX source at its root and ancillary proof and verification files. The paper has an inline bibliography. The separate working archive also has the PDF and four unmodified historical inputs for local comparison.
* A named human contributor must verify the work, provide their own ORCID and contributor list, confirm the rights to distribute the included files and select a license. No name, identity, public revision, consent or license is assigned by this draft. Review the source notes for the mathematical design data. Historical JSON is excluded from the deposit archive.
* Attach a permanent revision link and checksum to the public record. Identify the boundary between the formal and external results in the deposit description. The repository does not itself verify ancillary proofs.
* Recompile from the archive after adding author details. Keep the declaration immediately before the references. Recheck the [Hexagon instructions](https://hexagonmath.org/about) at submission time.

This draft follows the [OpenProblems issue template](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/.github/ISSUE_TEMPLATE/correction_or_resolution.md) and [Lean review guidance](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/docs/lean/REVIEW.md). It has no authority to change catalogue status.

