# Cyclic interpolation checks

The direct replay requires Python 3.9 or higher and only the standard library.
Run the following in `tensor-condition-tails`.

```sh
python3 geometry/check_cyclic.py | diff -u geometry/cyclic.log -
```

Each internal line checks the polynomials of degree at most `2g-1` from the
cyclic interpolation argument by evaluating at `2g` distinct field elements.
The script finds the first prime congruent to 1 modulo `g` above `10000g`,
verifies primality by trial division, constructs a primitive root of order
`g`, and at even sizes takes the perturbation parameter equal to one.
It tests every size from 3 through 24.

The direct tests work independently of the polynomial reduction. They build
the matrix centres and tangent spaces over the prime field of order 1000003,
using distinct product nodes. In each size, the number of centres is
`r = p*q - (p+q-2) - ceil((p+q-2)/(g-1))`. For each of the ordinary and
distinguished groups the tested matrix acts by
`(v, (w_j)) ↦ (v + w_j)_j`, where each `w_j` is expanded in the proposed
basis of the sum of the centre span and the corresponding matrix tangent
space. The distinguished case uses the limiting list with one extra direction
on a new row. Nullity exactly `r` gives the required common intersection.
The log lists `g p q`, the number of centres, the group type and the rank.

These checks certify nonvanishing of finite minors. They do not establish
the general interpolation theorem, which is proved separately on paper.
