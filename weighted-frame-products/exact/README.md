# Explicit weighted products over finite fields

Run these commands from the project root. The four archived JSON
files contain complete Hermitian conference matrices of order $2d$.

| File | $m$ | $2m-1$ | $q$ | $d=mq$ |
|---|---:|---:|---:|---:|
| `d44.json` | 4 | 7 | 11 | 44 |
| `d133.json` | 7 | 13 | 19 | 133 |
| `d135.json` | 5 | 9 | 27 | 135 |
| `d413.json` | 7 | 13 | 59 | 413 |

## Replay and regeneration

Both programs use only the Python 3.10+ standard library. The first
command verifies the archived entries. The remaining commands reconstruct
the matrices in a fresh directory and compare the files byte for byte.
See the [archived verification output](../logs/entries.txt).

```sh
python3 exact/check.py exact/d*.json
work=$(mktemp -d)
python3 exact/product.py 4 11 "$work/d44.json"
python3 exact/product.py 7 19 "$work/d133.json"
python3 exact/product.py 5 27 "$work/d135.json"
python3 exact/product.py 7 59 "$work/d413.json"
for d in 44 133 135 413; do
  cmp "exact/d$d.json" "$work/d$d.json" || exit 1
done
```

[product.py](product.py) takes $m,q$ and an output filename. It requires
$m\ge2$, both $2m-1$ and $q$ prime powers, $q\equiv3\pmod4$ and $q>2m$.
It constructs the Paley seed and a reversing monomial involution, then
uses the skew Paley core of order $q$ in the weighted product. For
extension fields, `polynomials` records monic defining polynomials in
ascending coefficient order. The $d=135$ example exercises both extension
fields. See [Family.lean](../FR09/Family.lean) for the general theorem
`FR09.product_etf` and [the source comparison](../literature.md) for
the Paley and Glazyrin inputs.

## Entry check

Each character of a row names an alphabet entry. Its keys are masks
for square-free monomials in three real square roots and $i$, with
bits 1, 2, 4 and 8 respectively. The list `squares` gives their rational
squares and the alphabet values give rational coefficients. A period
represents zero.

[check.py](check.py) checks the size, diagonal, unit off-diagonal entries
and conjugate symmetry. For every pair of distinct rows, bit-set
intersections count the occurrences of each pair of letters. Products
with the second letter conjugated are accumulated exactly after clearing
denominators. Vanishing in all 16 coordinates suffices even when the
radicals satisfy further relations. Each row already has squared norm
$2d-1$, so these checks imply $C^2=(2d-1)I$. The verifier does not need
the finite-field metadata. This external check concerns the stored
entries. The Lean theorem establishes existence from the field hypotheses
without parsing the JSON.

## Separate numerical probe

[orbit_search.py](orbit_search.py) searches for pairs of weighted
commuting Hermitian circulants on prime-order multiplicative orbits.
It uses NumPy and SciPy from [the project requirements](../computation/requirements.txt).

```sh
python3 exact/orbit_search.py
```

The [logged residuals](../logs/orbit.txt) are exploratory. This program
generates neither the four matrices nor the [root certificates](../orbits/README.md).
