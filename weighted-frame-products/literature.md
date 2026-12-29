# Literature and originality log for FR-09

**Search date 2026-12-29.** The question is whether every integer $d\ge 2$
admits a complex $d\times 2d$ unit-norm equiangular tight frame (ETF).
Here $d$ counts dimensions and $N=2d$ counts lines. Several sources use
the reverse order in the notation for an ETF. The signature matrix is a
**Hermitian** complex conference matrix. Ordinary complex conference
matrices, real designs, fusion frames, symplectic ETFs and SICs each need
an additional argument to imply this statement.

I found no published, posted or formally checked full resolution in the
sources below. Searches are bounded by the search terms, dates, available
files and indexing. A gap in this list cannot prove novelty, nonexistence
or even the absence of a published proof.

## 2026-12-29 · Catalogue and prior attempts

* The [canonical entry at the checked revision](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/frames-and-matrix-designs/FR-09/README.md)
  records partial resolution, last checked 11 September 2026. Its
  [Lean statement inventory](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/docs/lean/statements/COVERAGE.md)
  marks FR-09 as missing a statement. This is a fact about that inventory.
* The repository issue query `repo:ajt60gaibb/OpenProblemsInNLA is:issue "FR-09"`
  returned [Colbrook's issue 51](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/51).
  The corresponding all-state pull request search returned
  [PR 54](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/54), recording
  four certificates, and [PR 404](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/404),
  a broader research update. Neither yielded a universal proof. The literal
  commit-message search for `"FR-09"` returned zero hits and plainly misses
  relevant contributions such as PR 54.
* The GitHub repository query `OpenProblemsInNLA in:name fork:only` with
  page size 100 returned 41 repositories. I fetched
  `frames-and-matrix-designs/FR-09/README.md` on each default branch and
  grouped the results by Git blob identity. The table records all distinct
  versions. Every version gives partial status. This search leaves renamed
  forks, side branches and files outside the canonical path unexamined.

| FR-09 README blob | Count | Where found |
|---|---:|---|
| `b806b425137b80d2dd149c01735318ede057f7c4` | 36 | Same as upstream |
| `eb3f4e6c5546f0f33cbc46a1d50f399e1d089862` | 4 | MColbrook, sgstepaniants, k1monfared, bonans |
| `b680c102a662578b6b66f327552bd2626ab7cfc1` | 1 | yuningyang19 |

* [Clopen OP-00199](https://clopen.solutions/OP-00199/) lists the same
  question and only the Colbrook partial submission, with its verification
  and fidelity flags still unset. Clopen's literature check is dated
  8 October 2026. The page identifies its upstream source and is not an
  independent certificate.

## 2026-12-29 · Primary results and scope

| Source and locator | Consequence or limitation |
|---|---|
| K. Fallon and J. W. Iverson, [On the optimal arrangement of $2d$ lines in $\mathbb C^d$](https://doi.org/10.1093/imaiai/iaaf008), *Information and Inference* 14(2), iaaf008 (2025), [preprint](https://arxiv.org/html/2312.09975v1), Conjecture 4, Proposition 5, Theorems 2 and 6, Corollary 10 | For an ETF signature $S$ of order $n$ satisfying $S^2=(n-1)I+cS$, the bound $\lvert c\rvert\le1$ allows a double in dimension $n$. This includes $d\mapsto 2d$ for a redundancy-two input. A skew Hadamard matrix of order $d+1$ also suffices via a near-redundancy-two input. Existence for all odd $d$ would therefore suffice. |
| J. W. Iverson, J. Jasper and D. G. Mixon, [More on the optimal arrangement of $2d$ lines in $\mathbb C^d$](https://arxiv.org/html/2410.17379v1) (22 October 2024), Theorem 8 and Corollaries 10–11 | A conference graph on $d$ vertices gives dimension $d$. Combining symmetric and skew constructions, a real symmetric or skew conference matrix of order $d+1$ yields dimension $d$. Thus every odd prime power works directly. A real ETF in dimension $e$ at redundancy two gives a complex one in dimension $2e-1$. |
| Same paper, Theorem 23, equation (5), Theorem 28 and Conjecture 20 | Fourier diagonalization of an abelian block Gram matrix produces small positive semidefinite matrices. The conditions $G^2=tG$ and $\sum_i G_{ii}=tI$ on the blocks give rank one in every frequency. For $t=2$ this allows two circulant synthesis blocks when the indexing group is cyclic. The listed two-circulant families include $d=(q+1)/2$ and $q+1$ for odd prime powers $q$, and $d=q$ for odd **primes**. General abelian indexing need not be cyclic. |
| Same paper, Conjectures 33–34, Theorems 35–36, §7 and Table 1 | Computer-assisted two-circulant existence for every $2\le d\le165$, numerical evidence through 1500. The local smooth family of generating pairs has stated dimension $\lceil3d/2\rceil$ for $d\ne4$ in this range. The exception is to the manifold claim. The table's four historical gaps in explicit constructions through 150 were 77, 93, 105 and 133. |
| A. Glazyrin, [New constructions of optimal arrangements of $2d$ lines in $\mathbb C^d$](https://arxiv.org/html/2608.16116v1) (17 August 2026), Conjecture 1, Theorems 1–4, Corollaries 2–4, Lemma 3.1 | For a signature $S$ of order $s$ with $S^2=(s-1)I+kS$, a Hermitian Hadamard $H$ and Hermitian conference $Y$ of order $n$ with $HY+YH=-knI$ give $S\otimes H+I\otimes Y$. At $k=0$ this multiplies the dimension by $n$. Known choices include powers of two, every $q+1$ for an odd prime power $q$, and the further amicable orders in Corollary 3. The order-six family allows $0\le k\le4/3$, hence $d=3(h-1)$ for skew Hadamard order $h$, including 93 and 105. |
| Same preprint, Proposition 2, Lemma 4.1, Theorem 5, §§5 and 7 | A normalized core of order $m=2d-1$ has square $mI-J$ and kills the all-ones vector. Extending Turyn's construction gives $d\mapsto (m^r+1)/2$ for every integer $r\ge2$. The paper retains the universal conjecture. It credits AI assistance for §§3.3–3.4 and Proposition 3. |
| B. Et-Taoui, [Complex conference matrices, complex Hadamard matrices and equiangular tight frames](https://arxiv.org/pdf/1409.5720) (2014), Theorems 2, 5–6 and the small-order examples, also [2021 survey slides](https://www.math.colostate.edu/~king/codex/slides/EtTaoui_2021_09_28.pdf) | Parametric conference and Hadamard families include the Hermitian specialization $C(1,b)$ for $2k=p^\alpha+1\equiv2\bmod4$, $k\ge3$. The iterated square-order ETF parameters approaching redundancy two must be distinguished from equality. The parametrizations of orders 6, 10 and 14 are relevant precedents for tensor multipliers. |

### Certificates and numerical evidence

Iverson–Jasper–Mixon use the two **synthesis** generators.
Their degree-four real system has $4d+1$ variables
and $2d+\lfloor d/2\rfloor+1$ equations, including an auxiliary scalar.
Their Theorem 36 bounds the error of a numerical right inverse for a
secant derivative. They report interval checks in Mathematica and provide
ancillary code. The approach draws on H. Cohn, A. Kumar and G. Minton,
[Optimal simplices and codes in projective spaces](https://arxiv.org/pdf/1308.3188)
(*Geometry & Topology* 20, 2016). This log records the published or posted
scope of those arguments. Inspection of the paper does not reproduce every
interval run.

M. J. Colbrook's [submission archive](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/README.md),
[reviewer-authored proof](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/conference-proof.md)
and [implementation audit](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/verification/reviews/FR-09-review.md)
give rational contraction certificates for $166,209,256,1505$. The
[second audit](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/maintainer-review-2026-09-11-wave2/audit-factor-frames/REPORT.md)
is additional evidence. These are finite computational claims reviewed by
agents. The archival exposition is not a manuscript attributed to Colbrook.
The reports for $167$–$208$ and $210$–$255$ lack the corresponding input
certificates in that submission. The absence of those inputs says nothing
about other constructions in these dimensions.

For comparison with any new verifier, the archive uses the **signature**
sequences and $d-1$ active coordinates. It fixes $b_0=1$ and $a_{d/2}=1$
when applicable, uses the Cayley phase $(1+it)/(1-it)$, and bounds the
component Hessian entrywise absolute sum by $32d$. Each product of two
phases contributes at most $4+2\cdot 2\cdot 2+4=16$, also when the two
variables coincide. Integrating along the segment from zero gives the
quadratic coefficient $16d$. For a square preconditioner $M$, the two
tests are $a+b\rho+16dK\rho^2<\rho$ and $b+32dK\rho<1$, with $a,b,K$
bounding the sup norm of $MF(0)$ and induced norms of $I-MDF(0)$ and $M$.
The second test implies $b<1$, so $MDF(0)$ and then $M$ are invertible.
The fixed point solves the original equations in the chosen box.

The archive uses denominator $2^{60}$ for the anchor parameters, $2^{32}$
for the approximate inverse, radius $10^{-8}$, enclosure grid $2^{-160}$
and optional coarser Jacobian grid $2^{-20}$. The coarse product needs both
the $K(d-1)\epsilon$ correction for maximum entry error $\epsilon$ and a
bound on every intermediate integer sum. These are properties of that
verifier. They do not certify a different program, a larger catalogue, a
candidate selected by a numerical optimizer, or an arbitrary dimension.

For the separate question of verifying a spectral gap by a shifted
factorization, see S. M. Rump, [Verification of positive definiteness](https://www.tuhh.de/ti3/paper/rump/Ru06c.pdf)
(*BIT* 46, 2006) and [Verified bounds for singular values](https://www.tuhh.de/ti3/paper/rump/Ru10a.pdf)
(*BIT* 51, 2011). Bounds from approximate factors, singular-value
perturbations and verified positive definiteness have a substantial
prior literature. This precedent is relevant even when a new verifier
uses exact integers for a particular residual and rounding bound.

## 2026-12-29 · Other terminology, constructions and obstructions

### Signature, Hadamard and unitary formulations

1. L. R. Welch, [Lower bounds on the maximum cross correlation of signals](https://doi.org/10.1109/TIT.1974.1055219)
   (1974), and R. B. Holmes and V. I. Paulsen,
   [Optimal frames for erasures](https://doi.org/10.1016/j.laa.2003.07.012)
   (2004), provide the bound and the signature-matrix background. A short
   route to equality uses the eigenvalues of $VV^*$ with trace $2d$.
   Cauchy–Schwarz yields $\mathrm{tr}((VV^*)^2)\ge4d$. Subtracting the
   $2d$ diagonal terms in the Gram expansion and averaging gives the
   squared coherence lower bound $1/(2d-1)$. Equality requires tightness
   and equal off-diagonal moduli.
2. O. Turek and T. Cheon, [Hermitian unitary matrices with modular permutation symmetry](https://arxiv.org/pdf/1104.0408v2)
   (*Linear Algebra Appl.* 469, 2015), Remark 2.2 and equation (16).
   Their parameter is a diagonal/off-diagonal modulus ratio. Setting
   it to zero in (16) recovers the conference-to-conference block double
   up to scaling and signs. This is an earlier precedent for the $c=0$
   case of doubling.
3. D. Goyeneche and O. Turek, [Equiangular tight frames and unistochastic matrices](https://arxiv.org/pdf/1607.04528v2)
   (2017), Proposition 1 and §VI. Their alternating projection method
   failed in a million trials for $(d,N)=(11,22)$. Fallon–Iverson later
   gave an explicit example, illustrating why failed searches cannot
   exclude a dimension.
4. G. Rajchel-Mieldzioć, A. Gąsiorowski and K. Życzkowski,
   [Robust Hadamard matrices, unistochastic rays in Birkhoff polytope and equi-entangled bases in composite spaces](https://doi.org/10.1007/s11786-018-0384-y)
   (2018), [preprint](https://arxiv.org/abs/1804.10715), Definition 2.2
   and Lemma 3.6. There is an equivalent search under the name **robust
   complex Hadamard**. Normalize the diagonal to one by column phases.
   Each two-by-two principal block being Hadamard forces
   $H_{ji}=-\overline{H_{ij}}$ for $i\ne j$. Thus $H=I+iC$ with $C$
   Hermitian, and $HH^*=NI$ becomes $C^2=(N-1)I$. Conversely $I+iC$
   is robust. A general complex Hadamard matrix need not have these
   principal blocks.

### Algebraic and combinatorial inputs

* R. E. A. C. Paley, [On orthogonal matrices](https://doi.org/10.1002/sapm1933121311)
  (1933). On an odd finite field, set $Q_{xy}=\chi(x-y)$ with
  $\chi(0)=0$. The sum of each row is zero. For nonzero $s$, substituting
  $z=x/(x+s)$ maps $x\ne-s$ bijectively onto $z\ne1$, and
  $\chi(x)\chi(x+s)=\chi(z)$ there. The sum is $-1$, giving
  $QQ^\mathsf{T}=qI-J$. Since $Q^\mathsf{T}=\chi(-1)Q$, adjoining a
  row of ones and a column with entries $\chi(-1)$ off the corner gives
  a real symmetric or skew conference matrix. In the skew case multiplying
  by $i$ makes it Hermitian. This proves the $d=(q+1)/2$ input for every
  odd prime power $q$.
* J. M. Renes, [Equiangular tight frames from Paley tournaments](https://arxiv.org/pdf/math/0408287)
  (2004), Theorems 1–2. For $n=2d-1$ with $n=2^k-1$ or a prime power
  congruent to 3 modulo 4, the two complementary dimensions $d$ and
  $d-1$ give near-redundancy-two input frames of size $n$. The paper
  relates a Paley construction to deletion and re-tightening. This is a
  special deletion argument and does not guarantee that arbitrary frame
  deletions preserve equiangularity.
* M. Fickus and D. G. Mixon, [Tables of the existence of equiangular tight frames](https://arxiv.org/pdf/1504.00253v2)
  (2016), Theorems 11–12 and the redundancy-two table. The real ETF
  restriction $2d-1=x^2+y^2$ applies to a symmetric real conference
  matrix. Further construction orders include $q^2(q+2)+1$ when
  $q\equiv3\bmod4$ and $q,q+2$ are prime powers, and
  $5\cdot9^{2t+1}+1$ for $t\ge0$. The table predates the more recent
  complex families. See also R. Mathon, [Symmetric conference matrices of order $pq^2+1$](https://doi.org/10.4153/CJM-1978-029-1)
  (1978).
* M. Fickus and C. A. Schmitt, [Harmonic equiangular tight frames comprised of regular simplices](https://arxiv.org/pdf/1903.09177v2)
  (2019), §§2–4, treat ordinary and relative difference sets, including
  Singer and twin-prime-power examples. A single harmonic orbit in the
  target parameters would require a difference set with
  $\lambda=d(d-1)/(2d-1)$. This is impossible for $d>1$ since
  $\gcd(d,2d-1)=1$ and $0<d-1<2d-1$. Difference sets remain useful in
  near-redundancy-two **inputs**, and two orbits evade this restriction.
* R. Ben Av, X. Chen, A. Goldberger and K. A. Okoudjou,
  [Abelian and Dihedral equiangular tight frames of redundancy 2](https://arxiv.org/html/2509.01753v3)
  (version 3, 9 November 2026), Theorems 3.2, 4.17, 4.22 and 4.25.
  The strictly abelian obstruction extends beyond the elementary
  difference-set count. The dihedral restrictions assume dihedral
  symmetry and in some results a spanning condition on the first orbit.
  Two independent cyclic generators are not subject to all those constraints.
  Compare D. Uzcátegui Contreras, D. Goyeneche, O. Turek and Z. Václavíková,
  [Circulant matrices with orthogonal rows and off-diagonal entries of absolute value 1](https://arxiv.org/pdf/1910.00586),
  Proposition 2. Applied to a single Hermitian circulant of order $2d$
  and zero diagonal, their necessary identity reads
  $\sqrt{2d-1}=d/k$ with $k$ a positive integer. This rational square
  root would be integral and divide $d$, hence equal one because
  $\gcd(2d-1,d)=1$. Again this obstruction requires just one circulant.
* H. Kharaghani, T. Pender and S. Suda, [Balancedly splittable orthogonal designs and equiangular tight frames](https://arxiv.org/pdf/2103.04571)
  (2023 revision), Proposition 5 and §§4–5. Their conference and
  complementary-sequence recursions involve extra conditions on the split
  of a design. The quaternionic or unfaithful specializations there do
  not imply a complex ETF with the target redundancy.
* D. Ž. Đoković, I. S. Kotsireas, K. Kumar, P. Ó Catháin and J. Seberry,
  [Skew and symmetric Hadamard matrices](https://arxiv.org/html/2612.12658v1)
  (8 December 2026), §§1–2 and Tables 1–3. The survey lists skew Hadamard
  existence for multiples of four below 404, so at least all even
  $d\le200$ and $d\equiv3\bmod4$ through 399 follow. More generally, a
  known skew order $h$ gives $h/2,h-1,3(h-1)$ here. The survey also
  distinguishes symmetric Hadamard from symmetric conference existence.
  Its cutoff is a dated record. The [general Hadamard census](https://arxiv.org/html/2610.27175v3)
  cannot be substituted for a skew census.
* J. Kline, [Real skew Hadamard matrices from conference matrices over roots of unity](https://doi.org/10.5281/zenodo.25022811)
  and [Odd powers of skew-symmetric quaternary conference matrices](https://doi.org/10.5281/zenodo.25020455),
  December 2026. In particular a skew-symmetric quaternary conference
  matrix of order $n$ can be used with $q\equiv3\bmod4$ a prime power
  to obtain skew Hadamard order $n(q+1)$. Compare Theorem 4 of the
  preceding survey. This is a related three-term tensor construction
  with a different input and output order.
* H. Verma, [Skew and symmetric Hadamard matrices with a prescribed odd part](https://arxiv.org/html/2612.27940v1)
  (17 December 2026), Theorem 1.1. For $v=2a+1$ and
  $t\ge8\operatorname{wt}(a)-4(a\bmod2)$, there is an amicable skew and
  symmetric pair of order $h=2^tv$. Here $\operatorname{wt}$ counts
  binary ones. The proof uses Golay sequences and anticommuting blocks.
  Consequently all sufficiently high powers of two times any fixed odd
  dimension occur. This implication only moves upward in the power of two.
  Section 5 describes ancillary Lean proofs covering Theorem 1.1 and
  other results. The author acknowledges Codex and Claude. I did not
  rebuild that external development.

### Updates to the historical small-dimensional table

The following cross-checks matter because the four historical gaps in
Iverson–Jasper–Mixon concern **explicit** examples. The computer-assisted
theorem already included all four.

| Dimension | Information located before the present investigation |
|---:|---|
| 77 | The [Brouwer row](https://aeb.win.tue.nl/drg/graphs/srg/srgtab151-200.html) for $(153,76,37,38)$ now records existence, attributing it to Chen Wang. The [reference list](https://aeb.win.tue.nl/drg/graphs/srg/srgtabrefs.html) cites October 2026 emails by Chen Wang and by Jose Yip Zheng Ho on order 153. The December Hadamard survey Table 3 also lists symmetric conference order 154. This is a recorded real construction, without an independent reconstruction here of the emailed data. |
| 93 and 105 | Glazyrin Theorem 3 applied to skew orders 32 and 36 supplies both. The more recent [Brouwer row](https://aeb.win.tue.nl/drg/graphs/srg/srgtab151-200.html) for $(185,92,45,46)$ also supplies a real construction for 93 via Yip's graph. |
| 133 | The [Brouwer row](https://aeb.win.tue.nl/drg/graphs/srg/srgtab251-300.html) for $(265,132,65,66)$ carries a question mark. This describes one real route. No earlier explicit complex $133\times266$ formula was located in this search. |
| 166, 209, 256 and 1505 | The four archived rational certificates all apply. Dimension 166 already follows from $331=2d-1$ prime, and 256 follows from doubling. At 209 the [417-vertex conference graph](https://aeb.win.tue.nl/drg/graphs/srg/srgtab401-450.html) is excluded by the real sum-of-two-squares condition. Nothing in that obstruction excludes the archived complex example. |

Other updates include [Gritsenko's graph of order 65](https://arxiv.org/pdf/2102.05432),
[Verma's symmetric conference matrix of order 86](https://arxiv.org/html/2610.08893v1),
[Yip's graph of order 117](https://aeb.win.tue.nl/drg/graphs/srg/srgtab101-150.html),
[Kovaľ's graph of order 833](https://doi.org/10.5281/zenodo.23811118) and
[Kovaľ's extension of a construction of Yip](https://doi.org/10.5281/zenodo.25087381).
The latter record claims order $q^2(3q+4)$ for prime powers $q\equiv7\bmod8$
with $3q+4$ prime, using computational certificates in a finite initial
range. For a conference graph of order $v$, record both $d=(v+1)/2$ and
$d=v$. Each follows by a different operation. The graph papers' other
applications, including [book Ramsey numbers](https://doi.org/10.5281/zenodo.25564757),
do not automatically add any cases to this list.

### The topological route and a missing symmetry

Y. Benoist, [Fourier transform in cyclic groups](https://arxiv.org/pdf/2406.11529v2)
(2024), Proposition 1.1 and Lemma 2.4, uses non-displaceability of a
Clifford torus in projective space to obtain odd functions on every
cyclic group of odd order. They vanish at the identity and are unimodular
elsewhere, with the same property after the unitary Fourier transform.
K. Fallon and J. W. Iverson, [Conference signals](https://arxiv.org/html/2610.09169v1)
(6 October 2026), Theorems 2.1, 4.1, 4.8 and 5.1, relate these signals to
conference matrices, extend existence to finite abelian groups of odd
order, obtain odd Fourier con-eigenvectors and construct examples for
orders $3p$ with $p>3$ prime. Section 8 identifies the results and code
for which they used AI.

The gap is specific. For an odd signal $f$, the translated core
$D_{st}=f(s-t)$ is skew-symmetric. The signal identity gives
$DD^*=nI-J$. Bordering provides complex skew-symmetric conference
matrices of every even order at least four. Yet $iD$ is Hermitian only
if $D$ is real. The con-eigenvector property controls the Fourier
transform, without requiring real values. In particular this route does
not supply the imaginary sign core used by the product here. Two-plane
packings and symplectic tight frames obtained in that paper have different
hypotheses and conclusions.

## 2026-12-29 · Comparison with the weighted product

The closest precedents I located are Glazyrin §3.4 and the related real
designs of Kline. Write $N=2m$ for the seed order in this section. Let
$X$ be its Hermitian conference matrix and $M$ a Hermitian monomial
involution with $MX=-XM$. The observation that $(I+iX)M$ is an
anticommuting Hadamard matrix is **Glazyrin's Remark 2**. The Paley
projective involution supplying such an $M$ is **Glazyrin's Lemma 3.1**
for field order $1\bmod4$, with the other residue class noted in
Remark 2. The character sum and the signed projective-line realization
also have classical precedents.

The family under comparison uses $T=iXM$ and the expression

$$
 X\otimes I_q + T\otimes(tE+yW)+M\otimes(uE+vW),\qquad E=J-I_q,
$$

where $W$ is $i$ times a real skew conference core of order $q>N$.
The two unit directions satisfy
$(N-1)t^2+u^2=N/(q-1)$ and $(N-1)ty+uv=0$.
This keeps the terms $M$ and $T$ separate with unequal weights.
For comparison, in Glazyrin's tensor formula a single Hadamard factor
multiplies one signature. Here the coefficient matrix

$$
  \begin{pmatrix}\sqrt{N-1}\,t&\sqrt{N-1}\,y\\u&v\end{pmatrix}
$$

has orthogonal columns of squared lengths $s=N/(q-1)$ and $N-s$,
both positive. Thus the displayed coefficients on $E$ and $W$ are
independent in the $T,M$ basis. This distinguishes the two formulas
in these coordinates. It does not establish inequivalence after arbitrary
switching or reindexing. Glazyrin's general Theorem 1 could give the same
dimension if one independently supplied an order-$N$ amicable pair for
the required nonzero signature parameter. The explicit order-six family
already accounts for the $m=3$ skew-input cases. Kline's related product
with output order $N(q+1)$ uses a skew-symmetric quaternary input and
real Hadamard factors.

For $m=7$ and $q=19$ the product gives $d=133$ from field orders 13 and
19. This comparison concerns an explicit construction in a dimension
already certified by Iverson–Jasper–Mixon. A different overlap check
uses the infinite subfamily $q=23^{6j+1}$, $j\ge0$, and $d=7q$.
The following arithmetic compares the sufficient criteria for this
subfamily.

* Since $23^6\equiv1\bmod36$, we have $q\equiv23\bmod36$.
  Hence $d\equiv1\bmod4$, $3\nmid d$, and $2d-1=14q-1\equiv6\bmod9$.
* The core size $2d-1>3$ contains exactly one factor 3. It is neither
  a prime power nor a proper perfect power. Thus the direct Paley order
  and the core-power criterion do not apply.
* Both $2d$ and $d+1$ are $2\bmod4$. A real conference matrix of either
  order would give a symmetric one, requiring $2d-1$ or $d$, respectively,
  to be a sum of two squares. The first has a single factor 3 and
  the second a single factor 7. A prime $3\bmod4$ dividing a sum of two
  squares divides both summands' square roots, so neither is possible.
  This rules out those real inputs, including their skew and conference
  graph specializations, while leaving the complex question intact.
* Odd $d$ escapes doubling and Glazyrin's even multipliers of a
  redundancy-two input. The explicit tripling family is excluded by
  $3\nmid d$. The prime example $q=59$ gives $d=413$ and the same
  congruences and exclusions. The same argument works whenever $q$ is
  a prime power $23\bmod36$ coprime to 7.

These checks separate the parameters from those **particular** published
families. They are not a classification of every available seed for a
general tensor identity. The case $q=23$ already falls within the
Iverson–Jasper–Mixon computer-assisted range. The fact that a specific
old test fails says nothing about all possible old constructions.

## 2026-12-29 · Search records and reproducibility

### Papers and web search

I checked the arXiv submission histories and located the conjecture and
construction statements in the versions linked above. The original
Fallon–Iverson DOI bibliographic record, the [Iverson publication list](https://www.jwiverson.com/research)
and [Fallon's list](https://www.keanfallon.com/research/publications)
provided cross-checks. Full-text arXiv queries included the following
strings, along with ordinary title and author searches.

~~~text
"Hermitian conference matrices" OR "2-circulant ETFs"
"Fallon" AND "Iverson" AND "equiangular tight frames"
"ETF-amicable"
"redundancy-two" AND "equiangular"
"optimal arrangement of 2d lines"
"conference signals" Hermitian equiangular
"modular permutation symmetry" Hermitian conference matrices construction
"complementary" "conference matrices" sequences Golay pairs two circulant
"complex conference matrices" multiplication anticommuting odd prime power orders
~~~

Web searches included `"FR-09" "Colbrook" ETF`, `"2-circulant" "165" ETF`,
`"2d conjecture" Iverson`, `"conference signals" Hermitian`, `"robust Hadamard"`,
`"Hermitian conference" Kronecker Paley`, `"complex conference" "product construction"`,
`"anticommuting" "conference matrices"`, `"equiangular" "Glazyrin" "prime powers"`,
the names Et-Taoui, Fallon, Iverson, Jasper, Mixon and Glazyrin, and
targeted combinations with dimensions 77, 133, 209 and orders 154, 266
and 418. Searches included arXiv, GitHub, Hexagon, Palomar, Zenodo and
the strongly regular graph tables. Related hits were checked against the
field, number of lines, order and symmetry required by FR-09.

### Registry searches

The links below repeat the live queries, whose results may change.
When the general search tool did not expose a catalogue page I queried
the service's public search interface. These searches cover metadata or
text indexed by the service. I did not download and inspect every file.

* **Palomar.** The [public registry API](https://palomar-registry.org/llms.txt)
  returned revision 4680 (4,677 results). The query
  [equiangular](https://data.palomar-registry.org/api/v1/results?q=equiangular)
  matched `PALOMAR-2026-10-16-000014` on finite quantum designs, the
  Welch and Gerzon bounds, mutually unbiased bases and SICs.
  [conference matrix](https://data.palomar-registry.org/api/v1/results?q=conference%20matrix)
  and its plural each matched `PALOMAR-2026-12-21-000111`, a
  [skew-symmetric quaternary example of order 98](https://github.com/skyho0526/skew-quaternary-conference-matrix-98).
  The queries `Iverson` and `Hermitian conference` returned no matches.
* **Hexagon.** [equiangular](https://hexagonmath.org/search?q=equiangular),
  [tight frames](https://hexagonmath.org/search?q=tight%20frames) and
  [conference matrices](https://hexagonmath.org/search?q=conference%20matrices)
  each returned four matches. The union of these records by identifier
  was `2612.09655`, `2612.03119`, `2612.03072`, `2610.00547`,
  `2612.04594`, `2612.05499`, `2610.00489`, `2612.07159`,
  `2612.06780`, `2612.00763` and `2611.00418`.
  `conference matrix` returned `2612.10589`. The terms `Fallon`, `Iverson`,
  `Glazyrin` and `FR-09` gave zero. For example the [MANOVA paper](https://hexagonmath.org/2612.09655v1)
  studies subframe spectra. No matching title or abstract claimed FR-09.
* **Zenodo.** The API returned 28 records for
  [“equiangular tight frames”](https://zenodo.org/api/records?q=%22equiangular%20tight%20frames%22),
  35 for [“conference matrices”](https://zenodo.org/api/records?q=%22conference%20matrices%22),
  33 for the singular, 13 for “conference graphs”, 12 for “2-circulant”,
  one for “Hermitian conference” and none for “conference signals”.
  “FR-09”, “2d lines” and “Fallon” AND “Iverson” returned unrelated hits.
  Records checked include T. Rudd's [balanced cuts](https://doi.org/10.5281/zenodo.25024553),
  E. Hendren's [FramesLean v1.9.0](https://doi.org/10.5281/zenodo.25668300),
  M. D. Stapleton's [AI-assisted design calculations](https://doi.org/10.5281/zenodo.24768119)
  and the Kline and Kovaľ works cited above. Rudd studies restrictions
  of existing conference matrices. The two formalization records concern
  separate frame parameters, minor bounds or real restrictions.
* **GitHub.** Besides the upstream and fork checks, queries included
  `"conference matrices" language:Lean in:readme`,
  `"equiangular tight frames" language:Lean in:readme`,
  `"Fallon" "equiangular" in:readme`, `"2-circulant" "equiangular" in:readme`,
  `"conference graph" "265" in:readme` and `"conference matrices" "Hermitian" in:readme`.
  The [FramesLean source](https://github.com/NERD-NEH007/FramesLean)
  includes results about $(6,3)$ and $(7,3)$ ETFs in its order-first
  convention. [Kobayashi's flatness project](https://github.com/yudaikobayashi/maximal-complex-etf-flat)
  concerns $d^2-d+1$ vectors. [Conference graph automorphism obstructions](https://github.com/jrobert1430-cyber/conference-graph-automorphism-obstructions)
  restrict special real symmetries. See [the separate Lean-library log](lean-library.md)
  for the declaration-level analysis of Mathlib and other dependencies.

## 2026-12-29 · Reporting boundaries

The [OpenProblemsInNLA contribution rules](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md),
[correction or resolution template](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/.github/ISSUE_TEMPLATE/correction_or_resolution.md)
and [resolution procedure](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/RESOLVED.md#recording-a-new-resolution)
ask for the original ID, the precise result and remaining scope, primary
evidence and any change in rating. For a proper subset of dimensions the
status remains **Partially resolved**. In particular, even accepted Lean
proofs of special cases do not promote the entire question. A complete
submission would need an immutable revision, dependency pins, theorem
statements and semantic comparison, dated build logs and transitive axiom
checks, following the [Lean workflow](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/docs/lean/README.md)
and [independent referee protocol](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/docs/lean/REVIEW.md).

[Hexagon's current instructions](https://hexagonmath.org/about) require
pdfLaTeX-compatible sources, named human contributors, ORCID-linked
submission and a license selected by the contributor. AI use can be
disclosed in the manuscript and supplements. Lean files can accompany a
submission, but Hexagon does not check their proofs. Its limits are
100 MiB for a ZIP and 250 MiB for that ZIP together with its extracted
contents. Catalogue review and platform moderation have distinct scopes
from mathematical peer review and proof checking. This search made no
submission.

## 2026-12-29 · Follow-up searches, Eastern time

* Around 12:07, the lead search combined “Hermitian conference”, “Glazyrin”, “quartic”, “Fallon”, “Iverson”, “2d lines”, “FR-09”, GitHub, “continuous arbitrary phase Golay pairs” and “unimodular lengths” with the year and terms for proofs and construction. General complementary pairs need additional constraints on the zero coordinate and Hermitian reflection.
* Around 12:33–12:44, the design comparison included Gritsenko, Đoković, Spence and Goethals–Seidel. Queries included “conference matrices” with “doubly regular tournaments” and “product”, “2d lines” with “4169” and “Glazyrin”, and “two-circulant” with “product” and “tournaments”. The support pattern and classical counts have antecedents in [Turyn](https://doi.org/10.4153/CJM-1971-056-0) and [Reid and Brown](https://doi.org/10.1016/0097-3165(72)90098-2). Source details for the particular designs are in [the design directory](designs/README.md).
* At approximately 13:06 and 13:22, the lead search repeated the status and overlap checks with the queries below. The relevant hits led back to the [official entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/frames-and-matrix-designs/FR-09/README.md), [Clopen](https://clopen.solutions/OP-00199/) and known papers, particularly [Glazyrin](https://arxiv.org/abs/2608.16116). No full proof, counterexample or identical weighted or quartic construction was located in this search. The [issue template](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/.github/ISSUE_TEMPLATE/correction_or_resolution.md) and [Hexagon guidance](https://hexagonmath.org/about) were revisited during preparation of the draft.

* `"Fallon" "Iverson" "2d lines" conjecture December 2026 "Hermitian conference" frames new results`
* `"FR-09" "Colbrook" equiangular 2026 resolution OpenProblemsInNLA 8192`
* `"conference" "equiangular" frames "Glazyrin" 2026 "weighted" product arxiv 2d complex`
* `"conference matrices" weighted "tensor" "Hermitian" "Glazyrin" equiangular 2d lines constructions 2026`
* `"complex equiangular tight frames" "products" 2026 "Paley" odd prime powers 2d weighted`
* `"2d lines" "quartic" "conference" frames 2026  complex equiangular proofs "Iverson"`
* `"equiangular tight frames" 2026 "two-circulant" "Paley schemes" 2d lines`

Negative searches are sensitive to indexing and the vocabulary chosen. The separate results table assesses coverage by a specified set of methods. It cannot prove a dimension was open to every researcher before this work.

### Last checks of the real criterion and problem status

On 29 December 2026 between 13:22 and 13:42 Eastern, the search included the
queries below and a further search for intersections of minimal products of
circles under arbitrary real orthogonal maps. The closest zero-pattern result
located was [Bailey and Craigen, *On orthogonal matrices with zero
diagonal*](https://arxiv.org/abs/1810.08961). Their existence theorem requires
every off-diagonal entry to be nonzero. It does not impose constant sums of
squares across opposite positions. Our [real criterion](real/README.md)
allows one entry in an opposite pair to vanish. In order three this distinction
already matters. A cyclic permutation matrix scaled by $\sqrt2$ satisfies our
constraints.

The [official record](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/frames-and-matrix-designs/FR-09/README.md)
and [Clopen record](https://clopen.solutions/OP-00199/) were both retrieved
again. Both still displayed partial resolution, crediting Colbrook. The search
found no proof that the real criterion holds at every odd order and no
independent confirmation of originality.

* `intersection Clifford tori sphere orthogonal transformations real decompositions 2 planes common flat vector real orthogonal biunimodular conjecture non symplectic`
* `biunimodular vectors orthogonal matrices torus S^{2n-1} orthogonal image Clifford tori Euclidean sphere real equal projection lengths basis pairs`
* `perfect sequences "real part" autocorrelation "conference" circulant supplementary complex zero almost perfect periodic real part`
* `"equivalent" "real part" almost perfect conference sequences zero periodic autocorrelation conjugate reverse cyclic Hermitian`
* `"Fallon" "Iverson" equiangular conjecture "2d" 2026 resolution 8192 site:github.com OR site:arxiv.org OR site:hexagonmath.org OR site:zenodo.org`
* `"FR-09" "frames" OpenProblemsInNLA resolution 2026 equiangular frames solved`
* `orthogonal matrices "zero diagonal" "tournaments" complex equiangular conference transpose squares fixed circulant`
* `"OP-00199" proofs Palomar Clopen solutions equiangular tight frames 2026`
