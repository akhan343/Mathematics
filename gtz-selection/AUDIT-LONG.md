# Review of the bound for rank and corank at least eight

On 2026-12-26 a separate GPT-6 agent using OpenAI Codex checked the
additional argument for $k=\min(r,n-r)\ge8$. This agent also wrote
`LongSupport.lean`, so the review of support propagation is a second
derivation by the same contributor. No human verification is implied.

**Scope.** I found no gap in the argument giving
$t(r,n)^2\le 19k(n-k+3)/54$. This is an upper bound on the squared
inverse spectral norm. It leaves the conjectured bound $n$ unresolved.
The [earlier review](AUDIT-VOLUME.md) covers the underlying volume
polynomial, real-rootedness, deletion and fourth-moment identities.

## Mathematical checks

* **Quadratic modification.** On a cubic, the symmetric difference
  $(f(s)+f(-s)-2f(0))/10$ adds one fifth of the quadratic term.
  The coefficient discarded in the lower bound is a nonnegative
  quadratic form for $K$. I checked the shifted operator identity,
  the separate zero-variance case and the transfer under both
  rescalings in [Quadratic](lean/RA18/Quadratic.lean). The resulting
  test through $18/19$ pertains to the modified cubic only.
* **Support.** Marking a member of an $(r+1-j)$-set gives multiplicity
  $r+1-j$. Dividing by $r+1$ at each contraction yields
  $\binom{h}{j}/\binom{r}{j}$ at degree $h=1,3$. Zero rows have
  zero marked weight. Every nonzero marked row vanishes after projection.
  The mass condition therefore passes to degree three, and the total
  remaining mass can only decrease from there to degree one. Isotropy
  and Cauchy–Schwarz give $M_1\ge1/b$ at degree one.
* **Root exclusion.** A root $a$ in the forbidden interval yields
  $t=ra/3$ with $bt\le18/19$. Multiplicities are allowed. After removing
  one factor, the remaining scaled reciprocal roots can be padded by
  zeros. The two centered moments in [the proof](derivativeLong.tex)
  are then nonnegative. The test at $12t/13$ has normalized slack at
  least $1/1976$. It gives $S<3r/(4(r-1))\le6/7$, and the
  cubic tested at $1/(1+vS)$ gives $S\le Z=1/(12v)$. At $x=1$ the
  corrected cubic divided by $M_r$ is at most $S G(S)$.
  With $v=5/8+h$, $G'(Z)=23/15+12h/5$ and
  $-720vG(Z)=17/4+468h+720h^2$. Even $S=0$ contradicts strict positivity.
* **Application.** [Long](lean/RA18/Long.lean) supplies all hypotheses
  of the scalar transfer. Strict selection uses positive weights, full
  column rank and the budget after every $r-3$ deletions. Uniform
  weights $54/(19k(n-k+3))$ are strictly between zero and one, as
  needed for the complementary argument. The selected square matrix
  is injective by the positive lower bound on all vectors.

## Reproduction

I ran these checks from the repository root with Python 3.15.2 and
Lean 4.37.0-rc1. The build and kernel replay succeeded. The reported
axioms of `RA18.t_long` are `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build RA18.Long RA18.RadialBands
LEAN_NUM_THREADS=1 lake env leanchecker --verbose RA18.RadialBands RA18.RadialUpper RA18.LongSupport RA18.LongMoments RA18.LongScalar RA18.DerivativeLong RA18.Quadratic RA18.QuadraticScalars RA18.QuadraticBernstein RA18.Long
python3 -IB gtz-selection/experiments/fourth.py --quadratic
python3 -IB gtz-selection/experiments/interval_check.py
python3 -IB gtz-selection/experiments/long_audit.py
```

The primary Bernstein calculation gives 12,691 positive coefficients.
[The second calculation](experiments/interval_check.py) uses
$m=3p$, $L=m+(3-m)l$ and an independent interpolation grid of
multidegree $(6,6,6,2)$. Midpoint subdivision gives lower bounds
$45938187/219488000$ on $h_2$ and
$333174894302673/30831988572160000$ on $h_2^2-\widetilde q$,
using 3 and 18 boxes respectively. [The identity checker](experiments/long_audit.py)
reconstructs the contraction, Newton and cubic identities at 19, 64 and
320 rational grid points respectively. The grids determine the polynomials
after clearing denominators. These scripts are cross-checks of the formal proof.
