# Fourth and fifth powers in the SP-03 projective calculation

Work in $R=\mathbb F_{1009}[X_0,\ldots,X_{31}]$ on the
[marked chart](lean/SP03/SymBoundaryFrame.lean). The two projective
systems are indexed by a Boolean $p$. Write $B=YD^\top$ and $C=JYJD^\top$.
Both systems contain the two orientations of the leading quadrics and
$\operatorname{tr} B$. The remaining traces are
$\operatorname{tr}(B^2),\operatorname{tr}(B^4)$ for $p=\mathrm{false}$
and $\operatorname{tr}(CB),\operatorname{tr}(CB^3)$ for $p=\mathrm{true}$.

## What the Lean statements mean

Let $V_{p,d}$ be the [subspace](lean/SP03/SymTracePlaceSteps.lean) of
polynomials whose products by every monomial of degree $12-d$ lie in
the degree-twelve Macaulay row span of system $p$. Write
$I_m=(X_1,\ldots,X_m)$. The Lean definition
[`SymFlag.cut p d m`](lean/SP03/SymFlag.lean) is $V_{p,d}+I_m$ as a
vector space. The subscript starts at one because $X_0$ has a separate
role in the projective elimination.

| Theorem | Membership for the indicated system |
|---|---|
| [`pow0`, `pow1`](lean/SP03/SymFourthPowers.lean) | $X_i^4\in V_{p,4}+I_4$ for $5\le i\le11$ |
| [`quintic0`, `quintic1`](lean/SP03/SymFourthResult.lean) | $X_i^5\in V_{p,5}+I_2$ for $3\le i\le4$ |
| [`Trace.relation`](lean/SP03/SymPowerTrace.lean) | The explicit quartic trace row lies in $V_{p,4}$ for each $p$ |

Both Lean targets built successfully. All five theorems depend only
on propositional extensionality, classical choice and quotient soundness.
The suffixes 0 and 1 designate the ordinary and mixed systems,
respectively. At a nonzero common zero, a polynomial in $V_{p,d}$
vanishes by multiplying it by a suitable power of a nonzero coordinate.
Consequently the two power steps take vanishing of $X_1,X_2$ to
vanishing through $X_{11}$. The other coordinates and the initial
vanishing of $X_1,X_2$ require the [remaining projective steps](SYM_POWER.md).

## Pure-power certificates

[SymFourthBasis](lean/SP03/SymFourthBasis.lean) restricts the
[checked quadratic pivots](lean/SP03/SymBoundaryTable.lean) to the
coordinates above the indicated cutoff. Every discarded term either
has zero coefficient or belongs to $I_m$. The remaining columns split
into eight character groups. Each group has at most 18 pivot rows.
For each target $i$ the certificate expresses $X_i^d$ as a sum of
these restricted quadratic rows times monomials of degree $d-2$,
with coefficients in $\mathbb F_{1009}$.

| Degree | Targets per system | Multipliers used in either system | Products regrouped | Distinct output monomials |
|---|---:|---:|---:|---:|
| 4 | 7 | 297 | 14,247 | 3,423 |
| 5 | 2 | 2,195 | 121,881 | 20,463 |

[SymFourthRoute](lean/SP03/SymFourthRoute.lean) verifies a permutation
of the products by injection and equal cardinalities. It uses strictly
increasing monomial signatures and strictly increasing source indices
within each output row. The signature of $X^e$ is $\sum_i e_i 8^i$.
The [decoder](lean/SP03/SymFourthMonomial.lean) proves agreement with
the polynomial product because each exponent is at most seven.

All targets of one system are checked together. With $u$ targets, put
$A=2^{28u}$. The coefficient vector of each quadratic column is packed
in increasing powers of $A$, and the multiplier weights in decreasing
powers. The digit at $A^{17}$ is the required
[dot product](lean/SP03/SymFourthDot.lean). Its entries are packed in
base $2^{28}$. Even with ten factorizations of an output monomial the
per-entry bound $10\cdot18\cdot1024^2<2^{28}$ prevents carries.
[SymFourthWord](lean/SP03/SymFourthWord.lean) verifies the residues and
[SymFourthSolve](lean/SP03/SymFourthSolve.lean) converts the regrouped
sums into the stated polynomial memberships.

## Trace certificate

Use the 528 ordered columns $m_a=X_iX_j$ with $i\le j$ from
[SymBoundaryData](lean/SP03/SymBoundaryData.lean). Write
$B^2=\sum_a m_a T_a$ and $CB+BC=\sum_a m_a U_a$. For each system the
[coefficient check](lean/SP03/SymPowerTraceCoeff.lean) identifies every
entry of the stored array with
$$
q_{ak}=\operatorname{tr}(L_a T_k),\qquad
L_a=\begin{cases}T_a & p=\mathrm{false},\\ U_a & p=\mathrm{true}.\end{cases}
$$
In particular [the expansion](lean/SP03/SymPowerTraceExpand.lean)
identifies $\sum_{a,k}q_{ak}m_a m_k$ with $\operatorname{tr}(B^4)$ or
$2\operatorname{tr}(CB^3)$. The factor of two follows from cyclicity
of the trace. The proof uses the corresponding Macaulay generator
directly and has no coordinate cutoff.

## Reproduction

From the workspace root, build the two targets with the pinned
Lean toolchain (tested with Lean 4.37.0-rc1).

```sh
lake build +SP03.SymFourthResult
lake build +SP03.SymPowerTrace
```

The [independent kernel replay](logs/sym-fourth-replay.txt) passed for all
25 modules. The log records the single-threaded command, its output and exit status.

The Lean modules use literal data and kernel reduction. Python is only
needed to regenerate or compare those literals. From the workspace root
the following commands use the environment tested here, with Python
3.15.2, NumPy 2.5.5 and python-flint 0.9.0.

```sh
py=radau-disk/build/env/bin/python
cache=$(mktemp -d)
"$py" -B symplectic-ed/code/sym_fourth.py --basis 4 2 --save "$cache"
"$py" -B symplectic-ed/code/sym_flag_solve.py "$cache"
"$py" -B symplectic-ed/code/sym_fourth_witness.py "$cache"
"$py" -B symplectic-ed/code/sym_power_trace.py
```

The first, third and fourth commands compare the generated files with
the checked-in sources. Their `--write` flag regenerates the Lean data.
The second command constructs the quintic witnesses in the cache.

## Declaration of AI assistance

GPT-6, used through OpenAI Codex, generated this note, the Lean
formalization, and the computational experiments.
