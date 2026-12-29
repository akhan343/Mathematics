# Multiplier orbits and exact root certificates

Run the commands below from the project root. The eight JSON files
encode approximate phase anchors and rational directions for a contraction
proof. They certify existence near the anchors. The anchors themselves
need not have zero autocorrelation.

| Dimension $d$ | 77 | 209 | 253 | 259 | 185 | 267 | 377 | 483 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Real equations $k$ | 8 | 8 | 8 | 14 | 24 | 26 | 24 | 26 |

## Replay

[check.py](check.py) uses Python 3.10+ and standard-library integer
arithmetic. With no arguments it checks every JSON file in this directory.
The second command checks just one. See the [recorded integer bounds](../logs/orbit-integers.txt).

```sh
python3 orbits/check.py
python3 orbits/check.py orbits/253.json
```

To regenerate the Lean sources from the archived JSON and check them in
the project's pinned environment, run

```sh
python3 orbits/emit.py 77 209 253 259 185 267 377 483
lake build FR09.Witness483
```

The emitter overwrites the eight `FR09/Witness*.lean` files in this chain.
Each imports its predecessor. The generated declarations
`FR09.Orbit.etf77` through `FR09.Orbit.etf483` refer only to the eight
listed dimensions. A successful Lean build checks the encoded data and
the proof of existence, independently of the Python search and replay.
Equality of the generated data to an external JSON file is outside the
theorem statement. See the project logs for actual build status.

## What the tests establish

On $\mathbb Z/d$ the label at each index selects two Gaussian integer
anchors divided by $D$ and two real row vectors $A_j,B_j$ with common
denominator $E$. Each anchor is multiplied by
$q(t)=(1+it)/(1-it)$ with $t=A_jx$ or $B_jx$ for $x\in\mathbb R^k$.
The tests enforce unit moduli except at $a_0=0$, conjugate symmetry
of $a$, and $A_{-j}=-A_j$. The arrays `s` and `im` select the real or
imaginary component of each combined periodic correlation. For every
nonzero shift, `reIdx`, `imIdx` and `unit` exhibit a pair of readouts
at a common shift and a label-preserving unit taking it to the desired
shift up to sign. Unit substitution preserves correlations and negating
the shift conjugates them. This [coverage proof](../FR09/OrbitCover.lean)
holds throughout the deformation.

Write $F$ for the selected real outputs. The [integer tests](../FR09/OrbitCheck.lean)
use denominators $D^2$ and $D^2E$ for $F(0)$ and its linear term.
They require the largest absolute residual to be at most $10^{-21}$,
each entry of $DF(0)-I$ to have absolute value at most $10^{-4}$, and
each direction entry to have absolute value at most 100. For $d\le512$
and $k\le64$ the row sums of absolute directions are at most 6400.
[OrbitAnalysis.lean](../FR09/OrbitAnalysis.lean) bounds the nonlinear
secant error using both sequences together. On the sup-norm ball of
radius $10^{-18}$, the map $x\mapsto x-F(x)$ maps the ball into itself
and has Lipschitz constant at most $1/2$. A fixed point gives all
the required vanishing correlations. This approach uses the
[two-circulant framework](https://arxiv.org/abs/2410.17379) and the
[Cayley and contraction strategy documented for Colbrook's certificates](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/788392e1ca128c6338a771b5e53baec57a241d46/references/colbrook-frames-2026-09-11/conference-proof.md).

## Optional discovery

[search.py](search.py) uses NumPy, SciPy and mpmath from
[the project requirements](../computation/requirements.txt). It pairs
orbits of an odd-order subgroup of the unit group under negation, runs
randomized least squares seeded by $d$, selects columns by pivoted QR,
and refines a square subsystem at 75 decimal digits. It rounds rational
anchors and a scaled inverse to generate candidates. Floating-point
choices can change the files. To protect the archived inputs, run the
search in a temporary directory and check its output separately.

```sh
work=$(mktemp -d)
cp orbits/search.py "$work/"
python3 "$work/search.py" 77 209 253 259 185 267 377 483
python3 orbits/check.py "$work"/*.json
```

The [search diagnostics](../logs/orbits.txt) concern the numerical stage
only. A failed search has no nonexistence implication.
