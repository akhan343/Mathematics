# A bounded index of redundancy-two complex ETFs

**Final coverage, 29 December 2026.** Start with [final.csv](final.csv).
It joins the comparison table below with all the formally verified results.
The 8,191 rows contain 7,372 construction entries, 819 further computer-assisted
cases and no remaining gaps inside this bound. The final Lean list has 7,624 distinct entries, including every dimension
from 2 to 532. The `lean` column distinguishes 6,674 algebraic cases, eight
cyclic multiplier certificates, 71 products of skew cores, 556 products on
odd finite fields, and 315 further doublings. See the [formal theorem](../FR09/Extended.lean). A case can have both a known construction and
a Lean-verified root proof. A blank Lean column means the case was omitted
from this finite list. It need not be beyond the reach of the theorems.

The column `external_record` gives the raw grid input where available. Follow
the [extension replay](../reduced/README.md) to check both versions of the interval argument. The intermediate
[coverage.csv](coverage.csv) uses 6,751 formal entries, comprising the
algebraic list, the first six multiplier certificates and the 71 products.
Its reduction needs 995 odd cases. The final reduction needs just 437.
The column `initial_lean` preserves the original selection. The comparison baseline left 433
dimensions unclassified. The two-core certificates cover 71, and the
extended integer checks supply the other 362. Some other checked inputs
duplicate constructions. The 7,372 count includes literature and sign
design inputs beyond the formal list.

### Check a particular dimension

From the project root, use the [lookup program](lookup.py). A case outside the
finite Lean list is traced to the relevant odd input, including any halving
steps needed to locate it. The optional Lean mode emits small proof scripts
using the checked mask and induction theorem. It rejects dimensions outside
the list. After a project build the last command checks the examples.

```sh
python3 catalogue/lookup.py 413 483 533 6425 8177
python3 catalogue/lookup.py --lean 413 483 532 4169 8192 > /tmp/fr09-lookup.lean
lake env lean /tmp/fr09-lookup.lean
```

### Cumulative counts

The first four counts use only the indexed earlier sources. The next two give the
expanded comparison. Each group partitions the integers from 2 to the stated
limit. The last column counts the overlapping set in the final Lean theorem.

| Limit | Prior construction | Prior computer proof | Prior numerical only | Prior unclassified | Construction | Further computer proof | Lean |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 165 | 162 | 2 | 0 | 0 | 164 | 0 | 164 |
| 532 | 506 | 3 | 22 | 0 | 516 | 15 | 531 |
| 1,500 | 1,360 | 3 | 136 | 0 | 1,411 | 88 | 1,470 |
| 4,096 | 3,514 | 4 | 136 | 441 | 3,744 | 351 | 3,903 |
| 8,192 | 6,828 | 4 | 136 | 1,223 | 7,372 | 819 | 7,624 |

Unclassified means that the indicated source list supplies no result. Its
completeness is limited by the literature search. These counts do not measure
historical priority.

**Comparison baseline.** [dimensions.csv](dimensions.csv) contains one row for
each integer $2\le d\le8192$. [counts.md](counts.md) gives cumulative counts before
the 71 additional two-core certificates. These were selected using the gaps
in that table. The old columns are kept fixed to reproduce the selection.
[designs.csv](designs.csv) lists real matrix orders used as inputs. In each
row the target has $2d$ columns in $\mathbb C^d$. The index concerns existence
without symmetry constraints. A two-circulant construction is stronger, and
the `grid_file` column specifically records that kind of witness.

An empty entry means the indicated test found no route. **Unclassified**
means none of the implemented rules supplies a proof or a recorded
approximation. Neither a gap nor a difference between columns establishes
a global open problem, nonexistence or priority. This is a selection of
sufficient criteria. It omits many individual design searches, archival
tables beyond those specified here, and results with unspecified
sufficiently-large thresholds. The [search log](../literature.md) gives
further background and source limitations.

## Reproduction

From this directory use Python 3.10 or later with the standard library.

```sh
python3 generate.py --check
python3 audit.py
python3 coverage.py --check
python3 final.py --check
```

Run `python3 generate.py` to rewrite the three generated files. The
generator uses a prime sieve, checks the grid input hashes against the
bundled inventory, checks the record sizes and recorded inequalities,
and recomputes Colbrook's two final rational comparisons. It performs
ascending induction on $d$ with separate sets of allowed steps. The
independent audit reads the CSV files, checks each selected route,
recomputes the Lean-rule coverage by trial division and tests the archive
partition. Both scripts are external arithmetic checks.

To recompute the actual matrix entries and the grid bounds, use the
[verification instructions](../computation/README.md). For example, from
this directory the following commands run the exact matrix checker and the
complete grid replay.

```sh
python3 ../exact/check.py ../exact/d*.json
c++ -std=c++17 -O3 ../computation/verify.cpp -o /tmp/fr09-check
python3 ../computation/replay.py /tmp/fr09-check
c++ -std=c++17 -O3 ../reduced/verify.cpp -o /tmp/fr09-reduced
python3 ../reduced/replay.py /tmp/fr09-check /tmp/fr09-reduced
```

The generation and audit commands alone do **not** verify the matrix
files, rederive the grid bounds from the anchors, or rebuild the proofs
in the literature.

### Lean data

The [emitter](emit.py) starts with the 5,836 selected `lean_rule`
derivations, adds checked sign designs, skew doubling and their consequences,
and writes [verified.csv](verified.csv) and a tree of 6,674 arithmetic witnesses.
To regenerate the lists from this directory with the archived JSON and sign inputs, run

```sh
python3 ../designs/index.py
python3 emit.py
python3 ../orbits/emit.py 77 209 253 259 185 267 377 483
python3 interval.py
python3 ../pairs/emit.py
python3 coverage.py
python3 partition.py
python3 ../cross/emit.py
python3 final.py
cd ..
lake build FR09.Extended
```

[Census.lean](../FR09/Census.lean) proves the soundness of the route
and tree tests. The generated `FR09.Census.verified` theorem establishes the list length, distinctness, dimension bounds and ETF
existence for each member. These checks concern the specific generated
list. The selection of candidates, maximality of the list under the
five initial rules, other catalogue columns and correspondence with a CSV file
remain external. [Interval.lean](../FR09/Interval.lean) checks each case from 2
to 290. [Combined.lean](../FR09/Combined.lean) checks the union, length, bounds
and distinctness of the complete list. The separate index program
`coverage.py` joins these routes with the comparison table.

## Reading a row

The five route columns select one derivation each. For a recursive
step, read the first argument as the input dimension and follow the
same column in that earlier row. For example, `endpoint(8,7)` uses
$e=8=m+1$ to produce $7\cdot15=105$. Input designs are indexed
separately by order $h$.

| Column | Allowed ingredients |
|---|---|
| `prior_explicit` | Selected published or reported matrix constructions and classical composition rules. This includes real designs found by computer search when the source records a construction. |
| `prior_proof` | The preceding rules, also allowing IJM's computer-assisted theorem and the four archived Colbrook certificates as inputs. |
| `lean_rule` | Only `paley`, `odd`, `product`, `endpoint` and `double`. Python selects the candidates. The separate Lean path above rechecks the arithmetic hypotheses for the emitted list. |
| `explicit` | Prior constructions, the two-field weighted product, its variant from recorded skew orders, and the endpoint step. No root certificates are used as inputs. |
| `proof` | All of these, also allowing the previous computational existence proofs and bundled grid witnesses as inputs. |

A route may use a stronger result than the minimum required by a column.
The first applicable rule in each list is selected, preferring constructions
over root certificates. `eligible_steps` lists all applicable last steps
for the broadest column, separated by vertical bars. `product_routes`
and `endpoint_routes` list the direct field products and endpoint steps
with `lean_rule` inputs, irrespective of the selected route.

* `prior_status` and `status` give the strongest category indexed in
  the corresponding group, in order of precedence `construction`,
  `computer-assisted`, `numerical`, `unclassified`. A numerical entry
  means the index has evidence from a source but no proof in that group.
* `IJM` and `Colbrook` concern direct results from those authors. A
  Colbrook `report` lacks the archived input for that dimension and is
  never used to infer a proof.
* `grid_file` and `grid_line` locate a witness under
  [computation/data](../computation/data), counting lines from 1.
  The next two integers bound the residual on scale $2^{36}$ and the
  shifted Gram factorization error on scale $2^{32}$. `archive_case`
  reproduces the case split in the verification notes. A Paley or odd
  character construction can use a noncyclic finite field. No claim of
  two-circulant structure propagates along the arithmetic closure.
* `exact_matrix` records a separate file under [exact](../exact).
  `closed_theorem` names selected individual Lean declarations proving
  `ExistsETF d` with no arithmetic conditions left. The two grid
  declarations at 2 and 3 are distinct from the general conditional grid
  theorem. The other archived grid instances are outside the kernel.
  No full interval claim follows from this list.

## Routes and attribution

Here $q$ denotes an odd prime power unless stated otherwise.

| Step | Result and source |
|---|---|
| `paley(q)`, `odd(q)` | $d=(q+1)/2$ by Paley, or $d=q$ by the conference core constructions in [Iverson–Jasper–Mixon, §§2–3](https://arxiv.org/html/2410.17379v1). See [Family.lean](../FR09/Family.lean) and [Odd.lean](../FR09/Odd.lean). |
| `symmetric(h)`, `graph(v)` | A real symmetric conference matrix gives $h/2$ directly. With $v=h-1$ its normalized core gives $v$ by [Iverson–Jasper–Mixon, Theorem 8 and Corollary 11](https://arxiv.org/html/2410.17379v1). |
| `skew(h)`, `skewCore(h)`, `skewTriple(h)` | A real skew Hadamard $H$ gives $i(H-I)$ and dimension $h/2$. Its core supplies $h-1$ by [Fallon–Iverson](https://doi.org/10.1093/imaiai/iaaf008) and $3(h-1)$ by [Glazyrin, Theorem 3](https://arxiv.org/html/2608.16116v1). |
| `twin(q)`, `twinTriple(q)` | If $q+2$ is also a prime power, put $v=q(q+2)$. The [twin prime power difference set](https://arxiv.org/pdf/1903.09177v2#page=26) has size $(v-1)/2$. Its harmonic ETF has signature coefficient $2/\sqrt{v+1}$ as explained below. Fallon–Iverson and Glazyrin's Corollary 4 give $v$ and $3v$. |
| `double(e)` | $d=2e$ by [Fallon–Iverson](https://arxiv.org/html/2312.09975v1), formalized in [Circulant.lean](../FR09/Circulant.lean). |
| `tensor(e,b)`, `power(e,k)` | $d=eb$ for $b=q+1$ or a listed amicable order, and $d=((2e-1)^k+1)/2$ for $k\ge2$ by [Glazyrin, §§3–4](https://arxiv.org/html/2608.16116v1). |
| `product(m,q)`, `productSkew(m,h)` | $2m-1$ is a prime power, $m\ge2$ and $q>2m$. Take either $q\equiv3\pmod4$ a prime power or $q=h-1$ from a real skew Hadamard order $h$. Both give $d=mq$. See [Family.lean](../FR09/Family.lean) and [Product.lean](../FR09/Product.lean). The external skew-order input in the second route is excluded from `lean_rule`. |
| `endpoint(e,m)` | For $m\ge2$ with $2m-1$ a prime power and $e=m+1$ already treated, [Endpoint.lean](../FR09/Endpoint.lean) gives $m(2m+1)$. |
| `eighthRoots`, `grid` | The explicit $d=4$ pair and the archived compact certificates are in the [verification notes](../computation/README.md). |
| `IJM`, `Colbrook` | [Iverson–Jasper–Mixon, Theorem 35](https://arxiv.org/html/2410.17379v1) through 165, with numerical evidence through 1500. [Colbrook's four archived inputs](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/verification/certificates) cover 166, 209, 256 and 1505. |

For the twin case let $r=(v-1)/2$. Character orthogonality on the
difference set gives the Gram matrix $G$ of a unit norm tight frame
with $G^2=(v/r)G$ and off-diagonal modulus
$\mu=\sqrt{(v-r)/(r(v-1))}=\sqrt{v+1}/(v-1)$. Expanding this equation
for $G=I+\mu S$ gives $S^2=(v-1)I+(2/\sqrt{v+1})S$.
This coefficient is positive and at most one. The input dimension $r$
and number of vectors $v$ enter the near-redundancy-two results here,
so no harmonic orbit at exact redundancy two is assumed.

For the external skew product, normalize $H-I$ by a diagonal sign
conjugation to give first row equal to one off the diagonal. Its
skew-symmetric core $D$ has $D\mathbf 1=0$ and $DD^T=qI-J$ by block
multiplication. Thus $iD$ is Hermitian, has purely imaginary unit
off-diagonal entries, and squares to $qI-J$ as required in
[Data.lean](../FR09/Data.lean).

## Design inputs

The [December survey by Đoković, Kotsireas, Kumar, Ó Catháin and
Seberry](https://arxiv.org/html/2612.12658v1) supplies the following
selected tests from Theorems 1–4, 9–10, 16 and Tables 1–3. Each row
of `designs.csv` records one source per type. The `amicable_factor`
indicator selects a generating set of multipliers, with products
handled by repeated steps.

* `Paley(q)` uses $h=q+1$ with skew or symmetric type according as
  $q$ is 3 or 1 modulo 4. `survey` uses skew orders divisible by four
  from 4 to 400, and symmetric conference orders 66, 86, 118, 154,
  186 and 406. The symmetric order 834 comes from
  [Kovaľ's conference graph](https://doi.org/10.5281/zenodo.23811118).
* `Kumar(q)` gives $3(q+1)$ for $q\equiv3\pmod4$.
  `Szekeres(q)` uses the Szekeres–Whiteman–Momihara–Xiang family
  $2(q+1)$ for $q$ a power of a prime congruent to 5 modulo 8.
  `WallisWhiteman(q,r)` uses $4(r+1)$ with $r$ a positive power of
  $q\equiv9\pmod{16}$, including the extensions by Momihara and Xiang.
  `Kline(q,b)` gives $(q+1)b$ when $q\equiv5\pmod8$ and
  $b=2$ or $b-1$ is a prime power congruent to 3 modulo 4.
* `Spence(q)` allows even prime powers too. With $v=1+q+q^2$ it
  gives $4v$ if $v$ is prime congruent to 3, 5 or 7 modulo 8 or if
  $2v+1$ is a prime power.
* `Wallis(h,b)` uses skew order $h$ and amicable order $b$ to give
  skew order $hb$. Amicable factors include 2, Paley skew orders and
  52, 76, 100, 124. `Verma(v,t)` adds the minimal index
  $t=8\operatorname{wt}(a)-4(a\bmod 2)$ for $v=2a+1$, $a>0$,
  giving order $2^t v$ by [Verma, Theorem 1.1](https://arxiv.org/html/2612.27940v1).
* `Mathon(q)` gives symmetric conference order $q^2(q+2)+1$ for
  $q\equiv3\pmod4$ with $q+2$ a prime power.
  `SeberryWhiteman(v)` uses $v+1$ for $v=5\cdot9^{2t+1}$, $t\ge0$.
  See also [Fickus–Mixon, Theorems 11–12](https://arxiv.org/pdf/1504.00253v2).
* `Turyn(h,k)` uses real conference order $h$ to produce order
  $(h-1)^k+1$. For the type assignment, apply the core formulas in
  [Glazyrin, Lemma 4.1 and Theorem 5](https://arxiv.org/html/2608.16116v1).
  Start with a real symmetric core or $i$ times a real skew core.
  For odd $k$ every tensor word has an odd number of core factors since
  the remaining letters occur in pairs. The resulting core stays real
  or purely imaginary respectively. The square operation
  $W\otimes W+I\otimes J-J\otimes I$ is real in both cases. A real
  core borders to symmetric conference type. For a purely imaginary
  core, remove the factor $i$ and border with opposite signs
  across the diagonal to obtain a skew conference matrix. Adding $I$
  gives a skew Hadamard matrix.

The count differences compare these particular rules. In particular
the previously computer-assisted cases 133 and 161 also have direct
field products here. No claim of original existence in those dimensions
follows from that comparison.
