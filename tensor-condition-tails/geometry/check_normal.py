"""Exact 7 by 7 base case for the normal-space induction, standard Python."""
from fractions import Fraction
from itertools import permutations


def determinant(rows):
    """Leibniz expansion using exact rational arithmetic."""
    n = len(rows)
    result = 0
    for perm in permutations(range(n)):
        term = 1
        for i in range(n):
            term *= rows[i][perm[i]]
            for j in range(i):
                if perm[j] > perm[i]:
                    term = -term
        result += term
    return result


def base_case():
    a = (0,1,2,3)
    b = (0,1,3,2)
    d = (0,1,2,3)
    z = (0,0,1,1)
    normal = []
    variation = []
    for i in range(4):
        ratios = [
            Fraction(d[i]-d[j], a[i]-a[j]+d[i]*(b[i]-b[j]))
            if i != j else Fraction(0) for j in range(4)
        ]
        normal.append([1, -a[i], -b[i]] +
                      [1-ratios[j]*(b[i]-b[j]) for j in range(4)])
        variation.append([0, -d[i]*z[i], z[i]] +
                         [ratios[j]*(z[i]-z[j]) for j in range(4)])
    return normal + [[x-y for x, y in zip(v, variation[0])] for v in variation[1:]]


if __name__ == '__main__':
    matrix = base_case()
    value = determinant(matrix)
    cofactor = -determinant([row[:3]+row[4:] for row in matrix[1:]])
    if (value, cofactor) != (Fraction(1,9), Fraction(5,6)):
        raise ValueError((value, cofactor))
    print('degree 4 determinant', value)
    print('signed cofactor (1,4)', cofactor)
