# Integer measurements and exact certificates

Use CPython 3.10 or later, with the standard library only. Tested using Python 3.15.2.
Run from this directory.

```sh
python3 -B discover.py
python3 construct.py lift 4 1 four.json
python3 construct.py six 6 1 six.json
python3 construct.py clifford 8 3 eight.json
python3 construct.py lift 12 5 twelve.json
python3 construct.py clifford 16 7 sixteen.json
python3 construct.py diagonal 7 2 /tmp/ra17-diagonal.json
python3 verify.py four.json six.json eight.json twelve.json sixteen.json /tmp/ra17-diagonal.json
python3 -B test_examples.py -v
```

Each JSON array in `basis` or `measurements` represents one integer matrix.
An entry `[p,v]` puts the integer `v` in row `p // d`, column `p % d`, both
zero based. Other entries are zero. Take the componentwise dot product with
each measurement matrix. All examples are for unrestricted real square inputs.

| File | d | r | measurements | kernel dimension | proof of minimum rank |
| --- | ---: | ---: | ---: | ---: | --- |
| four.json | 4 | 1 | 11 | 5 | cubic SOS identity |
| six.json | 6 | 1 | 19 | 17 | complex plane argument |
| eight.json | 8 | 3 | 56 | 8 | orthogonal design |
| twelve.json | 12 | 5 | 139 | 5 | cubic SOS and orthogonal block |
| sixteen.json | 16 | 7 | 247 | 9 | orthogonal design |

These are certificates of **sufficiency**. Optimality requires a separate
lower bound. The finite verifier is independent of the generator and uses
only integer and rational arithmetic. It checks the exact ranks of the two
lists and all trace pairings, so their spans are complementary orthogonal
subspaces. The [written proof](explicit.tex) supplies the universal arguments
behind the finite tests. The Python checker does not purport to be Lean.
An incorrectly signed SOS term, a lost row or an inconsistent coefficient
causes an exception even in Python's optimized mode.

## Certificates and variants

* `diagonal d r` covers every admissible pair. On an anti-diagonal of length
  L use the first min(L,2r) power moments at distinct positive integer nodes.
  A nonzero kernel vector on this anti-diagonal must have at least 2r+1
  nonzero entries by Vandermonde independence. On the first occupied
  anti-diagonal these entries give a triangular minor, after ordering rows
  increasingly and columns decreasingly. The total dimension left is
  the sum of max(0,L−2r), namely (d−2r)². Consecutive differences give an
  integer basis. This is the classical interpolation argument in its dual
  form. See the [Holden manuscripts](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra17-continuation-2026-09-13).
* `clifford d r` works when 2r < d. The signed tensor words in dimensions
  1, 2, 4, 8 generate skew orthogonal matrices that anticommute. Each
  16-fold step tensors existing generators with ZIII and adjoins the eight
  generators X times a three-letter word from order eight, and YIII.
  In odd multiplicity take identical copies. The checker expands every
  coefficient of B(x)ᵀB(x)=‖x‖²I, which proves nonsingularity for every
  nonzero real parameter. This realizes the classical Hurwitz–Radon count.
* `lift d r` needs d congruent to 4 modulo 8 and 2r < d. In the initial
  four-dimensional block the verifier generates every polynomial minor
  of size three by cofactor expansion. The certificate list `sos4` encodes
  weighted squares as `[weight, terms]`, with `[c,i,j,k]` denoting the
  term c times xᵢxⱼxₖ of a cubic. Its coefficientwise sum equals twice
  the sum of the squared minors minus four times the cubed squared norm.
  Equivalently F ≥ 2‖x‖⁶. The verifier checks a separate norm identity on
  the entire trailing block. Adding the ranks gives at least d−1.
  The block propagation follows the
  [archived extension](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra17-continuation-2026-09-13/prior/RA17_extended_partial_resolution.zip)
  with a new choice of first block. The 11-measurement count goes back to
  [Xu](https://doi.org/10.1016/j.acha.2017.01.005).
* `six 6 1` implements the 17-dimensional pencil in [explicit.tex](explicit.tex).
  It uses the splitting in [Yang and Wang, Section 5](https://hexagonmath.org/pdf/2612.01101v1).
  Their construction in the general theorem uses a dimension argument.
  Here a simultaneous-kernel condition reduces the mixed case to seven
  nonempty binary supports. The verifier checks the linear constraints
  on all 17 generators, the quadratic identity by polarization on binary
  vectors, and the signs of all seven plane determinants. The three
  possible determinant values are −31, −30 and −33.
* `discover.py` explores four integer coefficients in the restricted ansatz.
  Its size-four fit tests a slice. Only the full coefficient replay in
  `verify.py` supplies the SOS certificate. The general-purpose generator
  `verify.minors` yields each row tuple, column tuple and a dictionary
  of integer coefficients indexed by sorted tuples of variable indices.

The two low-dimensional pencils were derived here. An earlier explicit
[system of nineteen matrices by Nazeeh Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/blob/bc3d93b0dacf2fa79e81b421196528bcef7e21e7/problems/38-rank-one-recovery/verification.tex)
shares the same complex-linear part of the size-six kernel. See the
[priority comparison](../../research/literature.md). No claim of priority
for the first explicit system or for any of the counts is intended.

## Checked size-six rows

From the RA-17 project root the following comparison uses the Python
emitter as an independent way to read the JSON into the formal formulas.

```sh
python3 code/examples/emit_six.py | diff - lean/RA17/Six/Rows.lean
lake build RA17.Six
```

Lean checks the explicit rows by proving the surjectivity and kernel of
their coordinate map and the minimum rank of every nonzero element of
that kernel. No JSON parser or external solver enters the Lean proof.
See [the proof map and semantic audit](../../research/six.md).
