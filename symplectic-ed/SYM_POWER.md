# Excluding the two projective systems at the marked prime

Only one point can solve either homogeneous system over a field extending
$\mathbb F_{1009}$. It is the origin. The proof first forces eleven
coordinates to vanish, then uses the cubic reductions to eliminate every
coordinate. The two systems share a chart and monomial ordering.
They use different coefficients. [`SymPower.exclusion`](lean/SP03/SymPowerResult.lean)
combines the two conclusions for the [transfer](lean/SP03/SymInputResult.lean).

| Coordinates | Calculation at a common zero | Lean proof |
|---|---|---|
| $x_1$ | $x_1^{13}=0$ | [Front](lean/SP03/SymPowerFront.lean) |
| $x_2$ | $x_2^7=0$ once $x_1=0$ | [Front](lean/SP03/SymPowerFront.lean) |
| $x_3,x_4$ | $x_i^5=0$ once $x_1=x_2=0$ | [Fifth powers](lean/SP03/SymFourthResult.lean) |
| $x_5,\ldots,x_{11}$ | $x_i^4=0$ once $x_1,\ldots,x_4$ vanish | [Fourth powers](lean/SP03/SymFourthPowers.lean) |
| All 32, including $x_0$ | Each $x_i^3$ reduces to a sum of triples with a zero first factor | [Cubic reductions](lean/SP03/SymCubicResult.lean) and [vanishing](lean/SP03/SymFlagZero.lean) |

The [marked chart](lean/SP03/SymBoundaryFrame.lean) numbers coordinates from
zero. The trace pivot is $x_0$. A relation of degree $d\le12$ is *valid*
when every complementary monomial multiple lies in the specified degree-12
row span. At a nonzero solution, multiply by the $(12-d)$th power of any
nonzero coordinate and cancel. Thus valid relations vanish there. This
is how [the argument](lean/SP03/SymFlagZero.lean) uses the earlier row
proofs. The thirteenth power follows directly at the point. No statement
of membership in a degree-12 row space is needed for that power.

## A system of simultaneous quartic identities

Let $m_i$ be the 528 quadratic monomials and $P_r$ the 128 verified
quadratic pivots. Let $T$ be the [quartic trace](SYM_FOURTH.md),
$\operatorname{tr}(B^4)$ for the ordinary system and
$2\operatorname{tr}(CB^3)$ for the mixed system. The invariant cubic
list contains 430 monomials $z_k$, including $z_{429}=x_1^3$ and
$z_{350}=x_2^3$. Write $A=\{1,2,3,4,5,6,7,8,16,24\}$.

For each of 1,192 columns $w$, the stored coefficients satisfy

$$
 \sum_{i,r} c_{irw}m_iP_r + b_w T +
 \sum_{a\in A}\sum_{k=0}^{429} h_{akw}x_a z_k=0.
$$

Only pairs $(i,r)$ with equal character appear. There are 9,072 such
pairs. The seven nontrivial characters each have 60 quadratic monomials
and the trivial one has 108. Expanding the first two terms gives 36,864
ordered monomial products with matching characters. Add 4,300 products
$x_a z_k$ and group the terms by 7,280 distinct quartics.
[SymPowerRoute](lean/SP03/SymPowerRoute.lean) proves that the checked
assignment is a bijection. Within each group the addresses increase,
the group signatures increase and the source and target sizes agree.
[SymPowerBasis](lean/SP03/SymPowerBasis.lean) and
[SymPowerExpand](lean/SP03/SymPowerExpand.lean) reinsert the zero terms
from other characters.

The [arithmetic](lean/SP03/SymPowerWord.lean) checks the 1,192 columns
in parallel, using the digits of a natural number in base $2^{28}$.
For a product $m_i m_j$ there are at most 29 ten-bit products from the
pivots and one from the trace. A term $x_a z_k$ needs only one digit.
[The carry bound](lean/SP03/SymPowerCost.lean) assigns costs 30 and 1
respectively and verifies a total cost strictly below 256 in every
group. Thus every sum is below $256\cdot1024^2=2^{28}$. A bound on
the digits of the quotient together with exact multiplication by 1009
certifies divisibility in each digit. All checks use kernel reduction.

At a common zero, the first two terms vanish. Denote the remaining
sum by $H_w$. The [specialization proof](lean/SP03/SymPowerQuartic.lean)
gives $H_w=0$ for all $w$ over any target field.

## Contraction to two powers

Use an auxiliary variable $s$ in the multiplier labels. The 1,146
columns for the first power have degree-nine multipliers $M_w$ in the
letters indexed by $A$. The other 46 columns have multipliers $s M_w$
with $M_w$ of degree three. Denote both kinds by $W_w$. The labels
use four bits for each exponent. Slot zero stands for $s$ in these
multipliers alone. The original quartics and triples always use the
actual coordinates.

For each $k$, [the checked sums](lean/SP03/SymPowerSum.lean) give

$$
 \sum_{a,w} h_{akw} W_w x_a
   + [k=429]x_1^{10} + [k=350]s x_2^4 = 0
   \pmod{(s x_1)} .
$$

The 5,058 possible multiplier labels after adjoining one factor
are sorted. For a fixed $a$, the map $W_w\mapsto W_w x_a$ preserves
order. [SymPowerMove](lean/SP03/SymPowerMove.lean) verifies the map
by moving disjoint intervals of digits. The mask may omit a label
only if it contains both $s$ and $x_1$.
[SymPowerMonomial](lean/SP03/SymPowerMonomial.lean) verifies the
interpretation of the labels and multiplication without exponent carries.

Multiply by $z_k$ and sum over $k$. Every $W_w H_w$ vanishes, so
$x_1^{13}+s x_2^7=0$ whenever $s x_1=0$. First set $s=0$, giving
$x_1=0$. Now set $s=1$, giving $x_2=0$. The remaining steps are in
the table above. [SymFlagResult](lean/SP03/SymFlagResult.lean) recovers
the residue matrix from its coordinates using the orbit equations.

## Reproduction

The Lean checks consume the submitted sources directly. From the
workspace root run

```sh
LEAN_NUM_THREADS=2 lake build +SP03.SymPowerResult
lake env lean symplectic-ed/code/CheckSymPower.lean
```

The [negative controls](code/CheckSymPower.lean) check that changing a
single quartic coefficient, moving the final unit or corrupting a
monomial label causes rejection. The [generation log](logs/sym-power.txt)
records the separate reconstruction of the tables. All 80 modules in the
[power and transfer replay](logs/sym-power-replay.txt) passed the standalone
kernel check. The earlier [cubic replay](logs/sym-cubic-replay.txt) covers
the two within-block coefficient calculations.

To regenerate the witnesses independently, use Python with NumPy and
python-flint, a C++17 compiler and CBLAS. The recorded run used Python
3.15.2, NumPy 2.5.5, python-flint 0.9.0, Apple clang 21.0.0 and Accelerate.
From the project directory run

```sh
python3 code/sym_trace.py --alternate --save-four build/sym-flag
python3 code/sym_flag_power.py build/sym-flag
python3 code/sym_flag_rows.py build/sym-flag
python3 code/sym_power.py build/sym-flag
```

The first command constructs the invariant quartic layer. The second
computes commutations, then works backwards from the two pure powers
to obtain the quartic targets. The third solves the 7,280 equations
with 9,073 possible generators for every target and checks all residuals.
The last compares the generated Lean data with the stored source byte
for byte. Its `--write` option updates those files. Intermediate ranks
and the choice of pivots in the search play no role in the Lean proof.
See [the cubic step](SYM_BOUNDARY.md) and [the separate power and trace
checks](SYM_FOURTH.md) for the other generation commands.

## Declaration of AI assistance

GPT-6, used through OpenAI Codex, developed the power certificates,
formalization, computations and this note.
