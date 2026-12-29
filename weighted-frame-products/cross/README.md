# Two odd finite fields, including mixed symmetry

This extension of the eight-equation method works with **either** Paley symmetry type. For two odd prime powers $p,q$ the labels on each factor are 0 at zero, 1 on nonzero squares and 2 on nonsquares. Negation fixes the last two labels for field order 1 modulo 4, and interchanges them for order 3 modulo 4. Use label $3i+j$ on the product. In particular this is a construction on a finite abelian group which need not be cyclic.

The [556 archived records](records) have dimensions absent from the [initial Lean list](../catalogue/coverage.csv). Their existence statements are additional proofs of some of the cases also checked by external grid arithmetic. They use no external grid result. They include 56 cases with both orders 3 modulo 4, 378 mixed cases and 122 with both orders 1 modulo 4. These counts do not establish novelty for individual dimensions.

## Checks

Run from the project root with standard Python 3.10+ and Lean as pinned.

```sh
python3 cross/check.py cross/records/*.json
python3 cross/emit.py
lake build FR09.CrossCases
python3 catalogue/final.py --check
lake build FR09.Extended
```

The [Python verifier](check.py) enumerates finite fields and computes actual multiplicities, checks all real residuals and Jacobian entries by integer arithmetic, and bounds the contraction directly. The [emitter](emit.py) regenerates 18 batches and [their union](../FR09/CrossCases.lean). Each Lean theorem `FR09.Cross.etfD` states `ExistsETF D` for one concrete dimension D. The associated `acceptedD` theorem is an integer calculation by `decide +kernel`. Its hypotheses are decoded by [CrossCheck](../FR09/CrossCheck.lean). A successful kernel proof is independent of all input-generating software. See the [independent integer results](../logs/cross-integers.txt).

The rational format matches [the skew certificates](../pairs/README.md) except that `m` and `n` denote actual field orders. In the mixed case put the order 3 modulo 4 first. Values at label zero are fixed to zero for $a$ and unimodular for $b$. At each other label $a$ has modulus one, with conjugate values at opposite labels. Its direction rows must negate under reversal, so fixed labels have zero direction. Entries of $b$ are unimodular with free direction rows. Use the same thresholds as for two skew cores, including $pq\le10^6$, eight variables, direction entries bounded by 100 and a sup-norm ball of radius $10^{-18}$.

For a single factor of order $s$ and nonzero shift class $t$, take $z$ ranging over the field and record the labels $i,j$ of $x-z,y-z$ for $x-y$ in class $t$. At $z=x$ the pair is $(0,\operatorname{rev}(t))$, at $z=y$ it is $(t,0)$. The other four cells have common baseline $\lfloor s/4\rfloor$. Add one at $(\operatorname{rev}(t),t)$ for skew type, or subtract one there for symmetric type. At shift zero the table is diagonal with entries $1,(s-1)/2,(s-1)/2$. The proof in [CrossCounts](../FR09/CrossCounts.lean) interpolates arbitrary cell weights against the two quadratic characters, using their row sums and inner product. [CrossFrame](../FR09/CrossFrame.lean) multiplies the two tables and invokes the abelian correlation theorem. [CrossAnalysis](../FR09/CrossAnalysis.lean) proves the readout coverage and the contraction.

The eight real outputs are read in the following order. A paired label contributes real then imaginary parts, a fixed label only its real part.

| Types | Fixed labels | Paired representatives |
|---|---|---|
| Skew and skew | none | 1, 3, 4, 5 |
| Skew and symmetric | 1, 2 | 3, 4, 5 |
| Symmetric and symmetric | 1 through 8 | none |

## Discovery

Use the [scientific dependencies](../computation/requirements.txt). The search considers the 762 odd integers in the initial list of 995 that factor into two odd prime powers. It uses the tensor product of the two three-by-three Fourier tables for initialization. The outcome of the final check is independent of these Fourier conventions. A pivoted square Jacobian is refined at 68 decimal digits in the *correlation* equations. Signed Cayley anchors and direction rows encode the rounded solution and the rounded inverse.

```sh
dest=$(mktemp -d)
python3 cross/discover.py --output "$dest" > "$dest/first.txt"
python3 cross/discover.py --output "$dest" --trials 128 $(awk '$4=="no_candidate" && $2%4==3 {print $1}' "$dest/first.txt") > "$dest/retries.txt"
python3 cross/check.py "$dest"/*.json
```

[First search](../logs/cross-search.txt) · [Extended searches](../logs/cross-resume.txt)

The first pass saved 508 inputs and the second saved 48 more. Search tolerances and diagnostic singular values have no evidentiary role. A search failure supplies no obstruction, even for this subclass. Quadratic characters, Paley designs, the finite abelian Fourier approach of [Iverson, Jasper and Mixon](https://arxiv.org/abs/2410.17379) and the Cayley chart of [Colbrook](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/colbrook-frames-2026-09-11) are prior ingredients.

