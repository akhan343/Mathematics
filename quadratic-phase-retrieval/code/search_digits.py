"""Print dyadic approximations to the explicit coefficients of FR11.HopfExplicit.

For bit precision p, the result for coordinate j is the sum of all terms
2^(-e) for e <= p. The remaining positive tail is at most 2^(-p).
Use an arbitrary integer offset by adding it to a coefficient. Many dyadic
approximations coincide at modest precision. The retrieval guarantee concerns
the infinite series, without any rounding.
"""
import argparse
import json
import math


def truncated(size, precision):
    """Return integer numerators over the common denominator 2^precision."""
    count = 0
    exponent = 2
    numerators = [0]*size
    included = []
    while exponent <= precision:
        j = math.isqrt(count) % size
        included.append((j, exponent))
        numerators[j] += 1 << (precision - exponent)
        count += 1
        exponent *= count+2
    return numerators, included


def rows(n, precision):
    k = 2*n
    r = k-4
    values, terms = truncated((k+r)*n*4, precision)
    quaternions = [[hex(y) for y in values[j:j+4]] for j in range(0, len(values), 4)]
    all_rows = [quaternions[j:j+n] for j in range(0, len(quaternions), n)]
    assert len(all_rows) == k+r
    for j, e in terms:
        assert values[j] & (1 << (precision-e))
    return {'real_dimension': 4*n, 'outputs': 3*k+r, 'denominator_exponent': precision,
            'retained_index_exponent_pairs': terms,
            'hopf_row_numerators': all_rows[:k], 'scalar_row_numerators': all_rows[k:]}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--n', type=int, default=3)
    p.add_argument('--bits', type=int, default=128)
    args = p.parse_args()
    if args.n < 2 or args.bits < 1:
        p.error('n must be at least two and precision at least one bit')
    print(json.dumps(rows(args.n, args.bits), indent=2))
